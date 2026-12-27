import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s31761 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 57349) (lf 57349)) (node (lf 10625756967207516225564) (lf 12214255656) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 864796144299327646) (lf 720650715424620552) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029942616135) (lf 8781541985277836836906) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 79791760605864921497911300) (lf 3375485) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 9150449846254446313516) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821732469624815622) (lf 7305703361494888349704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315742797)) (node (node (lf 3288604689) (lf 102260353220615) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 8412553067204515938358) (lf 1433647) (lf 1433647)) (node (lf 112713499443340) (lf 7305586274501646270484) (lf 112713499443340) (lf 112713499443340)) (lf 141303956185305)) (node (node (lf 14564139145) (lf 1116978477548339228) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091751) (lf 123158187999296) (lf 105015777091751) (lf 105015777091751)) (node (lf 1818826) (lf 7231916398394055458848) (lf 1818826) (lf 1818826)) (lf 3244315))) (node (node (node (lf 1335429) (lf 3178841) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624773776) (lf 1026930672914726952) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115557171377) (lf 882802292242808880) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805324288167) (lf 8781541988576371720240) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 42334217805837) (lf 10470088732) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112224777) (lf 8486511174787770613804) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028807) (lf 7969876220142187741192) (lf 7047028807) (lf 7047028807)) (lf 13503516619794991923246)) (node (node (lf 10134659219) (lf 1117004867103031372) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 918834386655871030) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 7305793440084505690132) (lf 14966972619) (lf 14966972619)) (lf 17249018081)) (node (node (lf 12550660251) (lf 8412580074508629049372) (lf 12550660251) (lf 12550660251)) (node (lf 9076626847213796245654) (lf 8486511190180933402696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321375) (lf 828753601907441700) (lf 15101321375) (lf 15101321375)) (lf 3211559))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 15033172008) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 7231790284410349322248) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 1044953873154637912) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385041) (lf 1105960) (lf 385041) (lf 385041)) (node (lf 837765199679471754) (lf 1008906378532012084) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 128107668906183) (lf 7010429357724455305228) (lf 128107668906183) (lf 128107668906183)) (lf 974947)) (node (node (lf 10537312389) (lf 15301927012) (lf 10537312389) (lf 10537312389)) (node (lf 91880723694654925561987088) (lf 7527172404258653405242) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1769620) (lf 7010555464011580047382) (lf 1769620) (lf 1769620)) (lf 3547567)) (node (node (lf 88521223397517) (lf 1026906484061798428) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276715) (lf 123158993305676) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214564909216) (lf 1071957877390688292) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 94569074278532) (lf 1035922479140732972) (lf 94569074278532) (lf 94569074278532)) (node (lf 125907840311491) (lf 7969714090555602108424) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835899593) (lf 8560262136579375169606) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695883) (lf 125351036878859) (lf 1695883) (lf 1695883)) (node (lf 130304007577771) (lf 1117004865827602484) (lf 130304007577771) (lf 130304007577771)) (node (lf 12175328513094792527882) (lf 7010555458514021908492) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8121147495)) (node (node (lf 14563860629) (lf 918820090991149084) (lf 14563860629) (lf 14563860629)) (node (lf 12282388627) (lf 125356808634426) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 8781532967083465801750) (lf 66526426882121) (lf 66526426882121)) (lf 3260687)) (node (node (lf 6375596055) (lf 100059182432296) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 16643981398) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139018789) (lf 1044936279760633894) (lf 57731139018789) (lf 57731139018789)) (lf 3309887)))) (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 10805829789) (lf 1008908577555300392) (lf 10805829789) (lf 10805829789)) (node (lf 1581121) (lf 972852294557827080) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 909828291610361904) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 13490004101) (lf 3473789) (lf 13490004101) (lf 13490004101)) (node (lf 1035923583015338118) (lf 8486403088396713525292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520195) (lf 8781442887394336833544) (lf 127007083520195) (lf 127007083520195)) (lf 892973)) (node (node (lf 10805715085) (lf 900825483422728203) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 8265006136212335362102) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 6493992585651732906004) (lf 1695823) (lf 1695823)) (lf 1153058410315055288)) (node (node (lf 972878684649324680) (lf 7527091322972686172188) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 135802102669479) (lf 12885770304) (lf 135802102669479) (lf 135802102669479)) (node (lf 14899822746) (lf 891813892027105312) (lf 14899822746) (lf 14899822746)) (lf 3375389))) (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 13422362664) (lf 2886000675) (lf 2886000675)) (node (lf 141300197630113) (lf 1071953476190060592) (lf 141300197630113) (lf 141300197630113)) (node (lf 127008828350631) (lf 1044939579503476798) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81000834017453136398098442) (lf 100059182333963) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10920940892388331913224) (lf 8486529189186280128556) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 57729259986953) (lf 8560181037701221892104) (lf 57729259986953) (lf 57729259986953)) (lf 16040706222)) (node (node (lf 12013723795) (lf 126452897726550) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 1035927976699150390) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 8560181044298291658772) (lf 16040845519) (lf 16040845519)) (lf 3162371)) (node (node (lf 18143888236565) (lf 8486403079600620503068) (lf 18143888236565) (lf 18143888236565)) (node (lf 136902151184567) (lf 1026930673317609544) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510338137) (lf 828755800930730020) (lf 6510338137) (lf 6510338137)) (lf 3326247))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (node (lf 24741763391493) (lf 15301640232) (lf 24741763391493) (lf 24741763391493)) (node (lf 15235375299) (lf 5903633718300100444168) (lf 15235375299) (lf 15235375299)) (node (lf 66527500754985) (lf 7969885257028256448574) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 385031) (lf 819749693805658123) (lf 385031) (lf 385031)) (node (lf 24741897609229) (lf 918839882200645684) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 7969660049559096819724) (lf 119310502109321) (lf 119310502109321)) (lf 811091)) (node (node (lf 10256632915856606773254) (lf 15435874315) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105564995961004) (lf 918836584336949306) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232775721031) (lf 7969786155846221561878) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 846764701413228684) (lf 136349911810076) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 855787295844221098) (lf 126457528238156) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6913040483) (lf 828759099599880230) (lf 6913040483) (lf 6913040483)) (lf 3391797))) (node (node (node (lf 73735) (lf 3473779) (lf 73735) (lf 73735)) (node (lf 1026915284114751620) (lf 7527091331768779194412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369576645) (lf 828752500516749320) (lf 15369576645) (lf 15369576645)) (node (lf 136355080093896) (lf 8781695123058330501190) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433759) (lf 425995) (lf 1433759) (lf 1433759)) (node (lf 103915460059277) (lf 704564) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 855785093665898508) (lf 1679437) (lf 1679437)) (lf 7986798647)) (node (node (lf 12416376969) (lf 10469310492) (lf 12416376969) (lf 12416376969)) (node (lf 1387172460461703204) (lf 7527172407557188288576) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1549304248956297288) (lf 8560262110191096102934) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3195157)) (node (node (lf 12819112095) (lf 5771788328) (lf 12819112095) (lf 12819112095)) (node (lf 96111964126363120197550110) (lf 126458870415456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 107598678076771388835266596) (lf 8560145025396877279270) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440961)))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 123708011454623) (lf 12482723880) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926222913568) (lf 101165808132128) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798886) (lf 1071957878195994672) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 221195) (lf 9060024331) (lf 221195) (lf 221195)) (node (lf 26940786663461) (lf 8412634126500250615852) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035937878814244998) (lf 972878683709308936) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906676941)) (node (node (lf 11879587985) (lf 12886007872) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 900819986804178998) (lf 4228243495) (lf 4228243495)) (node (lf 909391) (lf 7010555462912068419604) (lf 909391) (lf 909391)) (lf 1007675)) (node (node (lf 85231410240267290920763402) (lf 100066027552796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 100617327796375) (lf 8486421118188385828936) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567305453124812828) (lf 7231979448788838760480) (lf 1567305453124812828) (lf 1567305453124812828)) (lf 3178785))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 13690830888) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933327044768) (lf 5460866824533992112136) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 135805189808295) (lf 1044942878038360132) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479093893) (lf 9060401192) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 126455380754476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 5534689831825006821388) (lf 57729259970569) (lf 57729259970569)) (lf 909417)) (node (node (lf 29139004465171) (lf 1035951068658057312) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719401) (lf 1008906379203444790) (lf 3288719401) (lf 3288719401)) (node (lf 794701) (lf 7305631311597431685142) (lf 794701) (lf 794701)) (lf 3252619)) (node (node (lf 18143888187405) (lf 918820093004709916) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 13422641224) (lf 1531963) (lf 1531963)) (node (lf 6510321697) (lf 7305703376888051138596) (lf 6510321697) (lf 6510321697)) (lf 3162411))) (node (node (node (lf 9463472261) (lf 3457387) (lf 9463472261) (lf 9463472261)) (node (lf 55528088969221) (lf 136347495776296) (lf 55528088969221) (lf 55528088969221)) (node (lf 55530505150531) (lf 7305586267904576503816) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500738633) (lf 8191327250706466537534) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723245044590002182) (lf 11543830572) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068262641749675245580) (lf 918844280247222324) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 972888033719779464) (lf 6493929530858903093260) (lf 972888033719779464) (lf 972888033719779464)) (lf 2023651)) (node (node (lf 84023517546408279781031942) (lf 16644104312) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105564995944592) (lf 112162668904506) (lf 105564995944592) (lf 105564995944592)) (node (lf 65427317907527) (lf 972878684648833046) (lf 65427317907527) (lf 65427317907527)) (lf 3178765)) (node (node (lf 2214846491) (lf 864785690750451752) (lf 2214846491) (lf 2214846491)) (node (lf 855786745484361882) (lf 1026943867054456918) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181492323) (lf 8560081975002093977638) (lf 7181492323) (lf 7181492323)) (lf 3359031))) (node (node (node (lf 1122439) (lf 3408249) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 8486322023603420708908) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758931077) (lf 6494001586253917896712) (lf 13758931077) (lf 13758931077)) (lf 58830516477995)) (node (node (lf 1187857) (lf 918834384642424839) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 125351439925300) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1044936278015803404) (lf 42336231399437) (lf 42336231399437)) (lf 136356019617974)) (node (node (lf 12416458901) (lf 8412490002516081475612) (lf 12416458901) (lf 12416458901)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 7969885237237047148570) (lf 16711885001) (lf 16711885001)) (lf 3162391)) (node (node (lf 14966579355) (lf 136347495333928) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405495) (lf 9150621013826612281444) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108474179749) (lf 8191327237512327004198) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 1116998268757737512) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389089) (lf 792724802137096230) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805726957799) (lf 7305793455477668479024) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1269899) (lf 123154362793995) (lf 1269899) (lf 1269899)) (node (lf 57727649128487) (lf 1026915279752052780) (lf 57727649128487) (lf 57727649128487)) (node (lf 4899528773) (lf 7305766411889671651336) (lf 4899528773) (lf 4899528773)) (lf 7449960551)) (node (node (lf 1812111379) (lf 1026930675263766600) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 109963377180726) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 882806691967041556) (lf 6375989319) (lf 6375989319)) (lf 2105581)) (node (node (lf 10671595675) (lf 102265050841116) (lf 10671595675) (lf 10671595675)) (node (lf 135801968320663) (lf 1008916274136924232) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913153249393488019486) (lf 7969885240535582031904) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326241))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 704552) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 7969624018563054534664) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 1044943977549987910) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7526974222789667537028) (lf 126453166161960) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 837769590141796404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745161) (lf 6124985642184786214924) (lf 57730333745161) (lf 57730333745161)) (lf 892977)) (node (node (lf 1220755) (lf 15033524320) (lf 1220755) (lf 1220755)) (node (lf 4362477613) (lf 125356540198966) (lf 4362477613) (lf 4362477613)) (node (lf 5839151123) (lf 828753600967917590) (lf 5839151123) (lf 5839151123)) (lf 3326211)) (node (node (lf 10478164982626875817996) (lf 8412724189696705167388) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11585104751532957909034) (lf 13690912844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025179297) (lf 891813892295540772) (lf 123710025179297) (lf 123710025179297)) (lf 3309867))) (node (node (node (lf 10000375941) (lf 3375473) (lf 10000375941) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 864785690750517292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940559313576148996) (lf 7969687068957837836296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047028777) (lf 8560199085085080240196) (lf 7047028777) (lf 7047028777))) (node (node (lf 1433745) (lf 109960223064116) (lf 1433745) (lf 1433745)) (node (lf 11068532859376786243596) (lf 13422362676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1044953874296242312) (lf 6493992581253686394892) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 991349)) (node (node (lf 819742003734659206) (lf 85765396955164) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187603) (lf 8412724206189379584058) (lf 3557187603) (lf 3557187603)) (node (lf 103367511405016791359471638) (lf 7305766419586253045782) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326221)) (node (node (lf 2080595991) (lf 1035922479140667432) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 15301640278) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 891813892429758502) (lf 15504007363) (lf 15504007363)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 837764095804915756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 8560036922513145774088) (lf 1630279) (lf 1630279)) (lf 109412288167125515646877738)) (node (node (lf 139277) (lf 1008906381149601846) (lf 139277) (lf 139277)) (node (lf 8707655931444491223180) (lf 868404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7315496973) (lf 8560181039900245147660) (lf 7315496973) (lf 7315496973)) (lf 1693419988264583256)) (node (node (lf 14564139157) (lf 918820090991247388) (lf 14564139157) (lf 14564139157)) (node (lf 11437512780695877238806) (lf 1008911876090413120) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272265) (lf 828753601639006240) (lf 15101272265) (lf 15101272265)) (lf 3293463)) (node (node (lf 1318945) (lf 100061329932328) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 136354743648356) (lf 105015911309487) (lf 105015911309487)) (node (lf 1044961022799544484) (lf 7305703380186586021930) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3293509))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820304) (lf 864793387331960872) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 864796144299262110) (lf 792708309060026376) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029942616103) (lf 855785096081817648) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9740205152082650513412) (lf 3391869) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 127005875298467) (lf 105564659515436) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 7453277314084833198088) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 7315742765)) (node (node (lf 270353) (lf 12483354682) (lf 270353) (lf 270353)) (node (lf 3288719403) (lf 837769593363054646) (lf 3288719403) (lf 3288719403)) (node (lf 129756131049612) (lf 7231844334202947633172) (lf 129756131049612) (lf 129756131049612)) (lf 136904835801273)) (node (node (lf 828750302433935496) (lf 10469408796) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091735) (lf 1026926275271098432) (lf 105015777091735) (lf 105015777091735)) (node (lf 1818778) (lf 7969786161343779700768) (lf 1818778) (lf 1818778)) (lf 3277083))) (node (node (node (lf 1597573) (lf 3227993) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 1035937872303685672) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 891809491497566256) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608413863) (lf 8560262124484747264048) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 80999653353768227677749252) (lf 10469212171) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727649128457) (lf 1008900881645305900) (lf 57727649128457) (lf 57727649128457)) (node (lf 4899528713) (lf 8560172030501967134728) (lf 4899528713) (lf 4899528713)) (lf 16040902862)) (node (node (lf 10403094675) (lf 13690830859) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 112162400469046) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 7969876226739257507860) (lf 16040714443) (lf 16040714443)) (lf 17249018049)) (node (node (lf 12550627475) (lf 105563585773596) (lf 12550627475) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 1008916274808094792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269275294) (lf 7305658340891777351716) (lf 123160269275294) (lf 123160269275294)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (node (lf 29139809902627) (lf 1035953265466703912) (lf 29139809902627) (lf 29139809902627)) (node (lf 15235326147) (lf 7305577260705321746440) (lf 15235326147) (lf 15235326147)) (node (lf 8121032807) (lf 1071975470918910040) (lf 8121032807) (lf 8121032807))) (node (node (lf 647185) (lf 327691) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 1026920777309929524) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 7231790286609372577804) (lf 119310502125705) (lf 119310502125705)) (lf 974899)) (node (node (lf 1237015) (lf 15301640203) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 8265042167208377647162) (lf 106114751783085) (lf 106114751783085)) (node (lf 14497120404) (lf 7231916392896497319958) (lf 14497120404) (lf 14497120404)) (lf 3383707)) (node (node (lf 88521223348365) (lf 125354795368476) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276699) (lf 8486529206778466173004) (lf 105015911276699) (lf 105015911276699)) (node (lf 140752589668512) (lf 7969885242734605287460) (lf 140752589668512) (lf 140752589668512)) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (node (lf 125355869642914) (lf 1116987273641361452) (lf 125355869642914) (lf 125355869642914)) (node (lf 15369543875) (lf 8560009900915381501960) (lf 15369543875) (lf 15369543875)) (node (lf 1117020816129425608) (lf 8781623065464292442182) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302663) (lf 126452897726516) (lf 1302663) (lf 1302663)) (node (lf 103915460059301) (lf 13690830900) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 7231916387398939181068) (lf 13893214411) (lf 13893214411)) (lf 8121147479)) (node (node (lf 10805764233) (lf 1008892084880736284) (lf 10805764233) (lf 10805764233)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 7969885235038023893014) (lf 66526963769417) (lf 66526963769417)) (lf 3293455)) (node (node (lf 6375858207) (lf 105557411659816) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244527) (lf 8486529217773582450784) (lf 35738356244527) (lf 35738356244527)) (node (lf 107598678076773038304280644) (lf 1071957877524906022) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3350935)))) (node (node (node (node (lf 155655) (lf 3195211) (lf 155655) (lf 155655)) (node (lf 106113677910173) (lf 1035930175722176552) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738356162593) (lf 666609718516678668) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 972878686393663536) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 13490069641) (lf 3539325) (lf 13490069641) (lf 13490069641)) (node (lf 1035927981061849222) (lf 900814490588217388) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007486189767) (lf 882806691161735176) (lf 127007486189767) (lf 127007486189767)) (lf 7315693645)) (node (node (lf 11879456909) (lf 105562176667712) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 8412580088802280210486) (lf 3154468903) (lf 3154468903)) (node (lf 647243) (lf 7305649324896429572116) (lf 647243) (lf 647243)) (lf 1121531562716496056)) (node (node (lf 972878685320429704) (lf 8264961085922410414108) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 135802102669463) (lf 136352327729216) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 972878685319921696) (lf 6510321741) (lf 6510321741)) (lf 3391773))) (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 3422871587) (lf 1008918473160097832) (lf 3422871587) (lf 3422871587)) (node (lf 7121298999747529801888) (lf 118759604789336) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 135805726941383) (lf 1071961177267748926) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 102263909990440) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 1026915280154820652) (lf 1400875) (lf 1400875)) (node (lf 5973286981) (lf 8191327221019652587528) (lf 5973286981) (lf 5973286981)) (lf 131407076245678)) (node (node (lf 12013756563) (lf 1106006) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 12214517814) (lf 1450033) (lf 1450033)) (node (lf 1071978770998051014) (lf 8781541973183208931348) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3187075)) (node (node (lf 18143888236557) (lf 109961632350236) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622839) (lf 9150611991234194735176) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 828759099465662500) (lf 53332690018337) (lf 53332690018337)) (lf 3408169))) (node (node (node (lf 2483200005) (lf 3359083) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 126450951569448) (lf 55528357437477) (lf 55528357437477)) (node (lf 1017924579749298371) (lf 6124994647185017716744) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 8121032805) (lf 8191246185913173721150) (lf 8121032805) (lf 8121032805))) (node (node (lf 385055) (lf 1026915279751708679) (lf 385055) (lf 385055)) (node (lf 59926403964965) (lf 1008911876090232884) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 8191020978444014092300) (lf 128106595131529) (lf 128106595131529)) (lf 811059)) (node (node (lf 10256777031044682629126) (lf 136348770959466) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 97318457409680) (lf 8265060181606887161914) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775720983) (lf 8560081966206000955414) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)) (node (node (lf 846763051944411276) (lf 94561490010152) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855787295844221082) (lf 1117004865827848268) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181475939) (lf 7231916401692590342182) (lf 7181475939) (lf 7181475939)) (lf 3424565))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (node (lf 125355869642884) (lf 819749695953223724) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490495621) (lf 7305649318299359805448) (lf 13490495621) (lf 13490495621)) (node (lf 136355080077512) (lf 8560289168072744091736) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695903) (lf 1138740) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 1026943867054456884) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167996997) (lf 882806691430170636) (lf 5167996997) (lf 5167996997)) (lf 16712130791)) (node (node (lf 14563860617) (lf 774704901304713244) (lf 14563860617) (lf 14563860617)) (node (lf 1387172460461703188) (lf 900825484362317888) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101272265) (lf 8781623039076013375510) (lf 15101272265) (lf 15101272265)) (lf 3227925)) (node (node (lf 14966595743) (lf 123151745187880) (lf 14966595743) (lf 14966595743)) (node (lf 11732417495893935505438) (lf 15033253984) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 107598678076773038304034852) (lf 8781505954281794551846) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3473729)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 1008911876090232872) (lf 10805813393) (lf 10805813393)) (node (lf 106115691421873) (lf 792723702625468452) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777123) (lf 7305766433879904206896) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 352267) (lf 102263641554955) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 918828889097732140) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035941177416278150) (lf 999900281473581064) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15906676909)) (node (node (lf 792721505079361672) (lf 12885426187) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449468967) (lf 8265042165009354391606) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 7231916391796985692180) (lf 5302214727) (lf 5302214727)) (lf 1007725)) (node (node (lf 10404098780955983101962) (lf 7527109337371195686940) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015642742935) (lf 918844282260521032) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 7305766425083811184672) (lf 1826911) (lf 1826911)) (lf 3211553))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 123151745466408) (lf 15235063971) (lf 15235063971)) (node (lf 9445602263833815416992) (lf 5534653800828964536328) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9076870068535266394310) (lf 1071964475802632260) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552835717) (lf 123154362794024) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 1116987273641803820) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7047159881) (lf 5682263784414951669772) (lf 7047159881) (lf 7047159881)) (lf 7449944113)) (node (node (lf 29139004465157) (lf 1117015861950873696) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362477615) (lf 123157516910646) (lf 4362477615) (lf 4362477615)) (node (lf 794697) (lf 6125057705276382412822) (lf 794697) (lf 794697)) (lf 3260675)) (node (node (lf 51129505521685) (lf 112160655638556) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576115755) (lf 136352864600136) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288929) (lf 7969786163542802956324) (lf 6510288929) (lf 6510288929)) (lf 3195179))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 868392) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530505183301) (lf 7969669054559328321544) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738601) (lf 8781695118660283990078) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187979) (lf 11543085067) (lf 1187979) (lf 1187979)) (node (lf 11068532859376786292772) (lf 109956934729780) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1044945627757707400) (lf 8781325796003048243212) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023603)) (node (node (lf 12282159251) (lf 16643981323) (lf 12282159251) (lf 12282159251)) (node (lf 1466419) (lf 1008908577555529786) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 999900282413105174) (lf 52232641372183) (lf 52232641372183)) (lf 3195149)) (node (node (lf 2214846487) (lf 900814488306286632) (lf 2214846487) (lf 2214846487)) (node (lf 12953559227) (lf 123152416637014) (lf 12953559227) (lf 12953559227)) (node (lf 15504023779) (lf 8781442903887011250214) (lf 15504023779) (lf 15504023779)) (lf 3522871))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 819749697295401004) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907840311429) (lf 828753600028393480) (lf 125907840311429) (lf 125907840311429)) (lf 109412288176133265261609034)) (node (node (lf 1140957193) (lf 918834388602028086) (lf 1140957193) (lf 1140957193)) (node (lf 130303739076749) (lf 1117018059967332404) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241755205) (lf 7969876222341210996748) (lf 6241755205) (lf 6241755205)) (lf 2039929)) (node (node (lf 14563942549) (lf 819740897712701468) (lf 14563942549) (lf 14563942549)) (node (lf 34638307581975) (lf 8265060184905422045248) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777865) (lf 6493992592248802672672) (lf 1777865) (lf 1777865)) (lf 3211543)) (node (node (lf 12819095703) (lf 426024) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405487) (lf 126459138850916) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307497435301) (lf 8560289140584953397286) (lf 130307497435301) (lf 130307497435301)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 1106053) (lf 1106053)) (node (lf 12953329809) (lf 12885426216) (lf 12953329809) (lf 12953329809)) (node (lf 106115691323553) (lf 101166210785318) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777095) (lf 7969876242132420296752) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1400971) (lf 1105931) (lf 1400971) (lf 1400971)) (node (lf 57727112241161) (lf 1035922479141011500) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 7969849198544423469064) (lf 48933166964805) (lf 48933166964805)) (lf 7449960527)) (node (node (lf 3422724115) (lf 1035937874518523976) (lf 3422724115) (lf 3422724115)) (node (lf 12819243183) (lf 918834385313693750) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 891813891221798932) (lf 7449731143) (lf 7449731143)) (lf 2105533)) (node (node (lf 102814874558611) (lf 7379562406379015110684) (lf 102814874558611) (lf 102814874558611)) (node (lf 7010591510958326464662) (lf 1026930672914841672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1576312652513787934) (lf 8781541979780278698016) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 1026943867054456872) (lf 12013887651) (lf 12013887651)) (node (lf 5570601027) (lf 5534689829625983565832) (lf 5570601027) (lf 5570601027)) (node (lf 1908841) (lf 1071965575314260038) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 7113867275) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 783720904639398026) (lf 864791188308672564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119310502125765) (lf 6272559594774731063308) (lf 119310502125765) (lf 119310502125765)) (lf 860209)) (node (node (lf 10537312403) (lf 1035953267681312868) (lf 10537312403) (lf 10537312403)) (node (lf 35737416572945) (lf 126456051843126) (lf 35737416572945) (lf 35737416572945)) (node (lf 1522263958621798418) (lf 7305658333195195957270) (lf 1522263958621798418) (lf 1522263958621798418)) (lf 3350935)) (node (node (lf 10478164980977407000588) (lf 8486511165991677591580) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104751532957909018) (lf 8412724216084984234060) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490593) (lf 909828290805055524) (lf 141302345490593) (lf 141302345490593)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3408241) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 918828887084269612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512800755716) (lf 6125039683181291503624) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136904835916005) (lf 8560262135479863541828) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695889) (lf 9060401204) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 112155958018100) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 828753600296828940) (lf 1663051) (lf 1663051)) (lf 958565)) (node (node (lf 10805764245) (lf 819740897712603164) (lf 10805764245) (lf 10805764245)) (node (lf 3959873587) (lf 1008908578226700346) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 7969849206241004863510) (lf 1777753) (lf 1777753)) (lf 3162383)) (node (node (lf 4228112411) (lf 94565113888808) (lf 4228112411) (lf 4228112411)) (node (lf 12953559197) (lf 126450951569494) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 909828290939273254) (lf 15504007331) (lf 15504007331)) (lf 3162431))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811120682653817520134) (lf 8265006130714777223212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687899719) (lf 828755799051681800) (lf 56630687899719) (lf 56630687899719)) (lf 1941613)) (node (node (lf 2214731785) (lf 1026920779659116598) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488486540) (lf 16643981364) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 8781541968785162420236) (lf 112713566560397) (lf 112713566560397)) (lf 1693419988130267224)) (node (node (lf 12416458889) (lf 85767678754844) (lf 12416458889) (lf 12416458889)) (node (lf 105015777091763) (lf 12885606464) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711950553) (lf 7305658338692754096160) (lf 16711950553) (lf 16711950553)) (lf 3326231)) (node (node (lf 53330676293661) (lf 1008906378532012072) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911309471) (lf 15435907174) (lf 105015911309471) (lf 105015911309471)) (node (lf 1062975421309026468) (lf 8560081977201117233194) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 10625756967207516225552) (lf 900822184887795752) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 864796144030826654) (lf 792708309462679560) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 57731273252903) (lf 882806693846089776) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9740205152083120300038) (lf 3416479) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 127005875364007) (lf 7527172396562072010796) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 7969786148149640167432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 893029)) (node (node (lf 401425) (lf 12482723851) (lf 401425) (lf 401425)) (node (lf 3288719399) (lf 102266795671606) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 7305631310497920057364) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1153058410315186392)) (node (node (lf 972865490509791368) (lf 7084369465202851627036) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 135802505339063) (lf 125357211287616) (lf 135802505339063) (lf 135802505339063)) (node (lf 14899822746) (lf 8560081971703559094304) (lf 14899822746) (lf 14899822746)) (lf 3293467))) (node (node (node (lf 1138823) (lf 3277145) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 109958276907048) (lf 2617548835) (lf 2617548835)) (node (lf 106115288670369) (lf 972874284790382640) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 8781623053369664536624) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 81000833945388945089052676) (lf 9060122664) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10920940892388331929636) (lf 9150593961442522431532) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57730333745223) (lf 7969885227341442498568) (lf 57730333745223) (lf 57730333745223)) (lf 16040902830)) (node (node (lf 12013707411) (lf 123154362794070) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 1008906378532274230) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 8781532965983954173972) (lf 14966972615) (lf 14966972615)) (lf 17248821441)) (node (node (lf 6862900449933387776138) (lf 7527172387765978988572) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653868811560468630) (lf 9150593976835685220424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 7969741127546529169444) (lf 1843297) (lf 1843297)) (lf 3260711))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (node (lf 55528894275619) (lf 125351439925288) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624729795) (lf 7969660047360073564168) (lf 13624729795) (lf 13624729795)) (node (lf 7047274569) (lf 1044957171689521246) (lf 7047274569) (lf 7047274569))) (node (node (lf 253963) (lf 1138728) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 12214255668) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 7305577262904345001996) (lf 128106595147913) (lf 128106595147913)) (lf 1007715)) (node (node (lf 47830836371475) (lf 15301959780) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751766673) (lf 8486403096093294919738) (lf 106114751766673) (lf 106114751766673)) (node (lf 1605780) (lf 7305703369191469744150) (lf 1605780) (lf 1605780)) (lf 3178761)) (node (node (lf 720662262378037388) (lf 126454307012636) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911211163) (lf 1026932872340865100) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752589619360) (lf 8191327236412815376420) (lf 140752589619360) (lf 140752589619360)) (lf 3309873))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 11543150636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758963909) (lf 6125057697579801018376) (lf 13758963909) (lf 13758963909)) (node (lf 136355080093924) (lf 8560289158177139441734) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433735) (lf 136348502523956) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 123151745466420) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 7969786150348663422988) (lf 13758980291) (lf 13758980291)) (lf 8121147447)) (node (node (lf 12416458903) (lf 1026906483658653724) (lf 12416458903) (lf 12416458903)) (node (lf 12550824083) (lf 12483117114) (lf 12550824083) (lf 12550824083)) (node (lf 1549291054346977352) (lf 8560181045397803286550) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3326223)) (node (node (lf 10805829787) (lf 109955995041832) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244511) (lf 1026943867457142880) (lf 35738356244511) (lf 35738356244511)) (node (lf 107598678076773038304280612) (lf 7305766428382346068006) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375425)))) (node (node (node (node (lf 155659) (lf 3244363) (lf 155659) (lf 155659)) (node (lf 12953329823) (lf 102261695397928) (lf 12953329823) (lf 12953329823)) (node (lf 175926223028272) (lf 666609718919331852) (lf 175926223028272) (lf 175926223028272)) (node (lf 65427854647335) (lf 999900284157935664) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 900799099506311300) (lf 3383707) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 109962706092076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 927851487757353094) (lf 891813890416492552) (lf 927851487757353094) (lf 927851487757353094)) (lf 7315693613)) (node (node (lf 10805715081) (lf 1008911876090232843) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 105565330604086) (lf 4228243499) (lf 4228243499)) (node (lf 647239) (lf 828753600833699860) (lf 647239) (lf 647239)) (lf 1153058409375531192)) (node (node (lf 972878685320413320) (lf 8412535038512355262492) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015642841255) (lf 8265060189303468556360) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321693) (lf 999900283084193824) (lf 6510321693) (lf 6510321693)) (lf 3490077))) (node (node (node (lf 1204363) (lf 3211615) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 112157300195368) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 118759604838488) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941351) (lf 891820490707484740) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112711552868493) (lf 109960223064104) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 9150611975841031946284) (lf 58827831877675) (lf 58827831877675)) (node (lf 7047028805) (lf 8560262102494514708488) (lf 7047028805) (lf 7047028805)) (lf 131407076245678)) (node (node (lf 801725406134829203) (lf 704523) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 26941189365801) (lf 8412724203990356328502) (lf 26941189365801) (lf 26941189365801)) (node (lf 6510190665) (lf 6125039690877872898070) (lf 6510190665) (lf 6510190665)) (lf 3195139)) (node (node (lf 51129505521691) (lf 8412634117704157593628) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 125357748158536) (lf 16711688377) (lf 16711688377)) (node (lf 6510338081) (lf 7010555471708161441828) (lf 6510338081) (lf 6510338081)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3391851) (lf 4630683653) (lf 4630683653)) (node (lf 29139809902597) (lf 1117019159478976552) (lf 29139809902597) (lf 29139809902597)) (node (lf 1613893) (lf 6493929528659879837704) (lf 1613893) (lf 1613893)) (node (lf 7047258185) (lf 8560181067388035842110) (lf 7047258185) (lf 7047258185))) (node (node (lf 647199) (lf 1026915279751708683) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 1026926274868150324) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 8559955859918876213260) (lf 128107668906121) (lf 128107668906121)) (lf 679987)) (node (node (lf 10256777044238822162438) (lf 1106026) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864788446912544912) (lf 8412634134196832010298) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106488855) (lf 8781442895090918227990) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 846764701413179532) (lf 819749693805658152) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 855787295844155546) (lf 13691076684) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6778806339) (lf 7305703377987562766374) (lf 6778806339) (lf 6778806339)) (lf 3473717))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 7969732104954111623176) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930564976683) (lf 8781695136252470034526) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695919) (lf 864791193073483830) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 15033172020) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241755211) (lf 891813890684928012) (lf 6241755211) (lf 6241755211)) (lf 16712130743)) (node (node (lf 14564139159) (lf 6715389547731715719196) (lf 14564139159) (lf 14564139159)) (node (lf 11363716796102272647188) (lf 8265042170506912530496) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711950553) (lf 828753601236353050) (lf 16711950553) (lf 16711950553)) (lf 3277077)) (node (node (lf 10671579287) (lf 125351036878888) (lf 10671579287) (lf 10671579287)) (node (lf 11732417495893667069982) (lf 136354475212896) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 125909316706469) (lf 7969885243834116915238) (lf 125909316706469) (lf 125909316706469)) (lf 3506497)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 12953329821) (lf 1026926274868150312) (lf 12953329821) (lf 12953329821)) (node (lf 106115691421857) (lf 101166076616740) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608643271) (lf 7969849220534656024624) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 614411) (lf 105562176487435) (lf 614411) (lf 614411)) (node (lf 57727112241189) (lf 9150503889449974857772) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035941177349128326) (lf 1044936277747367944) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906480301)) (node (node (lf 1204243) (lf 109960223178824) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8486403093894271664182) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 7305703368091958116372) (lf 6375989323) (lf 6375989323)) (lf 893021)) (node (node (lf 10404224882845128286218) (lf 8264979100320919928860) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 135802505322663) (lf 9150503904843137646664) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690001999) (lf 7969876233336327274528) (lf 53332690001999) (lf 53332690001999)) (lf 3244321))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 125351037157416) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 6493884492663606050824) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 972886383511928902) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552966797) (lf 125351036780551) (lf 112711552966797) (lf 112711552966797)) (node (lf 96218878664867) (lf 11543593004) (lf 96218878664867) (lf 96218878664867)) (node (lf 5973286921) (lf 5903624713299868942348) (lf 5973286921) (lf 5973286921)) (lf 909361)) (node (node (lf 10182836931262867980292) (lf 15033491552) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737416605737) (lf 8486529194683838267446) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644405983100600336) (lf 6493992586751244533782) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 3285391)) (node (node (lf 51129505521677) (lf 1026906483659030556) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638576050203) (lf 1026932871938097228) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944728738600517664) (lf 8560081973902582349860) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244331))) (node (node (node (lf 11074084997) (lf 3309935) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 16643981352) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953832472922519257092) (lf 6493947543058389352456) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8121032777) (lf 7969885260326791331908) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187975) (lf 100064618266676) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292748) (lf 1008916274136809524) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8560262138234951729288) (lf 6493974566855176880140) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1859763)) (node (node (lf 12282224791) (lf 16644137080) (lf 12282224791) (lf 12282224791)) (node (lf 3691421747) (lf 102261695627322) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1044936278686892054) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244301)) (node (node (lf 4228128799) (lf 1008900880973791272) (lf 4228128799) (lf 4228128799)) (node (lf 12685107373) (lf 15033172054) (lf 12685107373) (lf 12685107373)) (node (lf 15369789635) (lf 855785095410728998) (lf 15369789635) (lf 15369789635)) (lf 3359035))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 9150404810258172526636) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543813) (lf 7305658325498614562824) (lf 15369543813) (lf 15369543813)) (lf 109412288176133265261609002)) (node (node (lf 2214731789) (lf 918834384642424843) (lf 2214731789) (lf 2214731789)) (node (lf 6936768500368374268044) (lf 15301640244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167947789) (lf 8781532961585907662860) (lf 5167947789) (lf 5167947789)) (lf 13872496543863466164312)) (node (node (lf 12416360585) (lf 864776894657495068) (lf 12416360585) (lf 12416360585)) (node (lf 11437512784544503578662) (lf 918839884214009920) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040025) (lf 828752502127362080) (lf 2040025) (lf 2040025)) (lf 3227927)) (node (node (lf 14966579351) (lf 900819985864507432) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405471) (lf 1117018059967381604) (lf 106115691405471) (lf 106115691405471)) (node (lf 1062977070778040516) (lf 8781650069469870669862) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 109956934729768) (lf 15100813457) (lf 15100813457)) (node (lf 141300197744817) (lf 101166210834470) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 7969885249331675054128) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1663115) (lf 819740903148535836) (lf 1663115) (lf 1663115)) (node (lf 26940786647049) (lf 11543429164) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 8191210127429340741640) (lf 40136939708425) (lf 40136939708425)) (lf 7449927759)) (node (node (lf 5570207763) (lf 1117002667811340360) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 8265060179407863906358) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 1044936278552674324) (lf 7449862223) (lf 7449862223)) (lf 1941693)) (node (node (lf 10537361555) (lf 7527136358968959959068) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651925158) (lf 109958277021768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153249393488019486) (lf 8781623044573571514400) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260709))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 1035951066443415592) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 5903624711100845686792) (lf 5033746499) (lf 5033746499)) (node (lf 7047274597) (lf 1044946176573243466) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980775231620) (lf 9329000488) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 837765199746654346) (lf 918834384642424884) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 128106595147973) (lf 6493920523659648335884) (lf 128106595147973) (lf 128106595147973)) (lf 1657385143260479536)) (node (node (lf 1286293) (lf 125351439925259) (lf 1286293) (lf 1286293)) (node (lf 4362477609) (lf 12214681654) (lf 4362477609) (lf 4362477609)) (node (lf 14564237461) (lf 7969741119849947774998) (lf 14564237461) (lf 14564237461)) (lf 3449251)) (node (node (lf 10478164982626875768844) (lf 1008892085552283676) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11585104749883086422042) (lf 1008918473831350348) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 140752589668568) (lf 972878685588357156) (lf 140752589668568) (lf 140752589668568)) (lf 3440941))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 1008900880973856812) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495683) (lf 828750301493461000) (lf 13490495683) (lf 13490495683)) (node (lf 128108608659657) (lf 8781695121958818873412) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1302667) (lf 125351036878855) (lf 1302667) (lf 1302667)) (node (lf 103915728511147) (lf 1008918473160097844) (lf 103915728511147) (lf 103915728511147)) (node (lf 12175202411205714526218) (lf 8560036924712169029644) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 958517)) (node (node (lf 10134659209) (lf 837755296490520604) (lf 10134659209) (lf 10134659209)) (node (lf 12550856883) (lf 123157785346106) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 8191210135125922136086) (lf 53332287348809) (lf 53332287348809)) (lf 3211535)) (node (node (lf 6375596059) (lf 1116987273641295912) (lf 6375596059) (lf 6375596059)) (node (lf 12684992669) (lf 15435874390) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 972878685722574886) (lf 1876069) (lf 1876069)) (lf 3244351))) (node (node (node (lf 9740061023700435124228) (lf 3187075) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952419553286) (lf 8412580083304722071596) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98530627489893313900199942) (lf 828759097586614280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 893035)) (node (node (lf 3288473609) (lf 100062672109579) (lf 3288473609) (lf 3288473609)) (node (lf 8707709974640019669132) (lf 7527109351664846848054) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 8781695091172493295628) (lf 130305886822541) (lf 130305886822541)) (lf 141303956299961)) (node (node (lf 14563942537) (lf 1008892084880834588) (lf 14563942537) (lf 14563942537)) (node (lf 101717107957927) (lf 8412724209487914467392) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 828759099197227040) (lf 16711885001) (lf 16711885001)) (lf 3162395)) (node (node (lf 10625612834976808796176) (lf 1026920777309929512) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7084410014100092207262) (lf 136354877866086) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1062977070777794724) (lf 1044936280029069354) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 10625756967207516209168) (lf 102260353220648) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 860289795624386718) (lf 101164197568520) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808365639) (lf 891813893100847152) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 9731907717) (lf 3441021) (lf 9731907717) (lf 9731907717)) (node (lf 819750800901554310) (lf 8265042159511796252716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113812943986883) (lf 8560081958509419560968) (lf 113812943986883) (lf 113812943986883)) (lf 893005)) (node (node (lf 9731940489) (lf 900825487650652224) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 7527136373262611120182) (lf 4228259887) (lf 4228259887)) (node (lf 129756131000460) (lf 8781370836397368541204) (lf 129756131000460) (lf 129756131000460)) (lf 1153058410315186360)) (node (node (lf 972878685320429716) (lf 7379517370382741323804) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 101717107859607) (lf 126456722931776) (lf 101717107859607) (lf 101717107859607)) (node (lf 1654938) (lf 855785095008075808) (lf 1654938) (lf 1654938)) (lf 3326235))) (node (node (node (lf 1204359) (lf 3342681) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 1117002666804314152) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695665) (lf 1044931878828441648) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 972881985465417790) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017446539126980612) (lf 100064618266664) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10920940892388331929608) (lf 123156845821996) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 48933166964745) (lf 8191246156226359771144) (lf 48933166964745) (lf 48933166964745)) (lf 131407076245678)) (node (node (lf 10403111059) (lf 125353386082390) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1026920777310191670) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 7969885233938512265236) (lf 16040714439) (lf 16040714439)) (lf 141303889002688)) (node (node (lf 1286173) (lf 8265042150715703230492) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 123158724870216) (lf 12953526455) (lf 12953526455)) (node (lf 6510338141) (lf 8560036937906308562980) (lf 6510338141) (lf 6510338141)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3408231) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 1117018059967332392) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235342531) (lf 8191020976244990836744) (lf 15235342531) (lf 15235342531)) (node (lf 7047274537) (lf 1071984267011932264) (lf 7047274537) (lf 7047274537))) (node (node (lf 385035) (lf 94561490010123) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 12482723892) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 7453151215494289850380) (lf 128107668906181) (lf 128107668906181)) (lf 1007667)) (node (node (lf 47832447049751) (lf 15436144742) (lf 47832447049751) (lf 47832447049751)) (node (lf 864788446912544912) (lf 109963645616186) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14497120404) (lf 7453277321781414592534) (lf 14497120404) (lf 14497120404)) (lf 3211529)) (node (node (lf 846764701413228692) (lf 10469851164) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 102816351084699) (lf 125358016593996) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 828755801064947750) (lf 1859683) (lf 1859683)) (lf 3375413))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 6863008545114027376684) (lf 125355399856260) (lf 125355399856260)) (node (lf 125907840344261) (lf 6493992579054663139336) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108541542600) (lf 8781650087062056714310) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695879) (lf 1105972) (lf 1695879) (lf 1695879)) (node (lf 130303739125925) (lf 125351037157428) (lf 130303739125925) (lf 130303739125925)) (node (lf 927853687049044106) (lf 8560081960708442816524) (lf 927853687049044106) (lf 927853687049044106)) (lf 7986798679)) (node (node (lf 14563942551) (lf 85769020833820) (lf 14563942551) (lf 14563942551)) (node (lf 837769598262853778) (lf 136351925076026) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248486510664) (lf 8781541974282720559126) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3178773)) (node (node (lf 10805829783) (lf 112155286732840) (lf 10805829783) (lf 10805829783)) (node (lf 34638576148527) (lf 125359358771296) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678058756990325784612) (lf 8191210143922015158310) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3408193)))) (node (node (node (node (lf 286731) (lf 3342667) (lf 286731) (lf 286731)) (node (lf 15100813471) (lf 1116994970222805032) (lf 15100813471) (lf 15100813471)) (node (lf 175926223028256) (lf 972858891627593748) (lf 175926223028256) (lf 175926223028256)) (node (lf 108203214782563847118798918) (lf 1044936280431722544) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 106507) (lf 85770966892555) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 8265060173910305767468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 909828288926007304) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315497005)) (node (node (lf 11879456905) (lf 1035933476472012864) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 7527172402059630149686) (lf 7449468971) (lf 7449468971)) (node (lf 778319) (lf 7305658332095684329492) (lf 778319) (lf 778319)) (lf 1007723)) (node (node (lf 1269787) (lf 819740901202378780) (lf 1269787) (lf 1269787)) (node (lf 105015642841239) (lf 8412634141893413404744) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241755165) (lf 1044936279357980704) (lf 6241755165) (lf 6241755165)) (lf 3522845))) (node (node (node (lf 1335435) (lf 3244383) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 1117004865827602472) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545760) (lf 122058139721822) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143297191) (lf 972885284000301124) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293049477) (lf 112159246352424) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 125355869110316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899512329) (lf 8781695088973470040072) (lf 4899512329) (lf 4899512329)) (lf 909421)) (node (node (lf 1220629) (lf 1026943869403299936) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 8486511180285328752694) (lf 35737416622121) (lf 35737416622121)) (node (lf 630857) (lf 6493974572352735019030) (lf 630857) (lf 630857)) (lf 3227907)) (node (node (lf 15944730714125) (lf 8486421093999130017820) (lf 15944730714125) (lf 15944730714125)) (node (lf 136352328261814) (lf 126457259802696) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321753) (lf 7231916400593078714404) (lf 6510321753) (lf 6510321753)) (lf 3522857))) (node (node (node (lf 4630814725) (lf 3441003) (lf 4630814725) (lf 4630814725)) (node (lf 55528894308389) (lf 15435874344) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530236715075) (lf 828744803935240200) (lf 55530236715075) (lf 55530236715075)) (node (lf 7047258153) (lf 8781541996272953114686) (lf 7047258153) (lf 7047258153))) (node (node (lf 647215) (lf 94565113888779) (lf 647215) (lf 647215)) (node (lf 59926672416805) (lf 12885426228) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258756) (lf 8781316788803793485836) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 111830139851395718072385586)) (node (node (lf 10256777044239291965446) (lf 868363) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105564995960976) (lf 9150503897146556252218) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641470535) (lf 891813891356016662) (lf 52232641470535) (lf 52232641470535)) (lf 3326217)) (node (node (lf 1302559) (lf 837764092583575592) (lf 1302559) (lf 1302559)) (node (lf 846779546229620890) (lf 136353133035596) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6778806307) (lf 7969786164642314584102) (lf 6778806307) (lf 6778806307)) (lf 3522869))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 8412535047308448284716) (lf 30239321546787) (lf 30239321546787)) (node (lf 15369609413) (lf 8560027915313891016712) (lf 15369609413) (lf 15369609413)) (lf 61030076604459)) (node (node (lf 7600842271574581133446) (lf 900819990092513334) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 1035953265466703924) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996941) (lf 972878683977744396) (lf 5167996941) (lf 5167996941)) (lf 16577781943)) (node (node (lf 10805747849) (lf 7379472334386467536924) (lf 10805747849) (lf 10805747849)) (node (lf 1387172460461588500) (lf 900825485704495168) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1843417) (lf 855785094605422618) (lf 1843417) (lf 1843417)) (lf 3326229)) (node (node (lf 12819095707) (lf 126450682724392) (lf 12819095707) (lf 12819095707)) (node (lf 11732412989545260630046) (lf 1035953265735155812) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 130307766132933) (lf 8191246172719034187814) (lf 130307766132933) (lf 130307766132933)) (lf 3522881)))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 105560230330408) (lf 15100813469) (lf 15100813469)) (node (lf 106115691389105) (lf 1044925281758674980) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 8560145030894435418160) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1155211) (lf 9060401163) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 112161729380396) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1071957875511640072) (lf 1646665) (lf 1646665)) (lf 1957999)) (node (node (lf 1543675923) (lf 1008916276754251848) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 900819988146356278) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 8560081965106489327636) (lf 7449731147) (lf 7449731147)) (lf 1711434936395595868)) (node (node (lf 10404224882845061103626) (lf 8412553052910864777244) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 135802505322647) (lf 112163608428616) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001951) (lf 8781532972581023940640) (lf 53332690001951) (lf 53332690001951)) (lf 3277089))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 126450683002920) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 7305541231908302716936) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 999907981276201030) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6346382602072256233604) (lf 125353386082344) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 136350985551916) (lf 102815948431523) (lf 102815948431523)) (node (lf 7047028745) (lf 6051198665889813790732) (lf 7047028745) (lf 7047028745)) (lf 893033)) (node (node (lf 1243008891726479364) (lf 15033171979) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3288703017) (lf 1026920777712959542) (lf 3288703017) (lf 3288703017)) (node (lf 5839151171) (lf 6494001593950499291158) (lf 5839151171) (lf 5839151171)) (lf 3318163)) (node (node (lf 51129237020685) (lf 10469687324) (lf 51129237020685) (lf 51129237020685)) (node (lf 32439015923739) (lf 112157300277324) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345490649) (lf 8781442902787499622436) (lf 141302345490649) (lf 141302345490649)) (lf 3260715))) (node (node (node (lf 13221568645) (lf 3342703) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 819749693805723692) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681079912863791333380) (lf 7305604282303086018568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032745) (lf 8781541999571487998020) (lf 8121032745) (lf 8121032745))) (node (node (lf 1302673) (lf 105562176487476) (lf 1302673) (lf 1302673)) (node (lf 11068532857727317475340) (lf 1035937872303685684) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044953874296258696) (lf 8781370831999322030092) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16510632114)) (node (node (lf 100615985488019) (lf 774704900767809564) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959857203) (lf 12482953274) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1071957876451164182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260685)) (node (node (lf 6375612447) (lf 1026915279751708712) (lf 6375612447) (lf 6375612447)) (node (lf 12685107357) (lf 125351439925334) (lf 12685107357) (lf 12685107357)) (node (lf 15369789603) (lf 882806693175001126) (lf 15369789603) (lf 15369789603)) (lf 3391803))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 100067101294636) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 7969741112153366380552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 109412288176133265261412394)) (node (node (lf 3288473613) (lf 100064618528822) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 15435874356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6241755149) (lf 7969885229540465754124) (lf 6241755149) (lf 6241755149)) (lf 1693419988264583272)) (node (node (lf 14563844233) (lf 900805692213329948) (lf 14563844233) (lf 14563844233)) (node (lf 11437512784544503578646) (lf 112163071557696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 8191093047033168429088) (lf 136904298930377) (lf 136904298930377)) (lf 3277079)) (node (node (lf 14966841503) (lf 918834384642424872) (lf 14966841503) (lf 14966841503)) (node (lf 106115691372703) (lf 15301689444) (lf 106115691372703) (lf 106115691372703)) (node (lf 1062977070778040484) (lf 828759099868315690) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 1008916274136809512) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744801) (lf 101166881923120) (lf 141300197744801) (lf 141300197744801)) (node (lf 135805324288199) (lf 8560181059691454447664) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1155085) (lf 918820090991050763) (lf 1155085) (lf 1155085)) (node (lf 57727649128485) (lf 8412724198492798189612) (lf 57727649128485) (lf 57727649128485)) (node (lf 5973286983) (lf 7305793433487435923464) (lf 5973286983) (lf 5973286983)) (lf 7449927727)) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 8412634131997808754742) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 7305766418486741418004) (lf 13893198023) (lf 13893198023)) (lf 17181802684)) (node (node (lf 12550643867) (lf 8265006121918684200988) (lf 12550643867) (lf 12550643867)) (node (lf 9076653869361651925142) (lf 13422477384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321423) (lf 6494001601647080685604) (lf 15101321423) (lf 15101321423)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1117015860944044072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 828743704423596040) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 999917876880851032) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253969) (lf 136348502523944) (lf 253969) (lf 253969)) (node (lf 837764100167843978) (lf 100061329932340) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514274869385) (lf 828743704692031500) (lf 110514274869385) (lf 110514274869385)) (lf 1007735)) (node (node (lf 1220741) (lf 1117018060974129252) (lf 1220741) (lf 1220741)) (node (lf 4362477585) (lf 136351656640566) (lf 4362477585) (lf 4362477585)) (node (lf 1769668) (lf 828759098526138390) (lf 1769668) (lf 1769668)) (lf 3482023)) (node (node (lf 88521223397525) (lf 123155772080156) (lf 88521223397525) (lf 88521223397525)) (node (lf 105016045559979) (lf 9150593979034708475980) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709958062240) (lf 1044936279626416164) (lf 123709958062240) (lf 123709958062240)) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 1026915279751774252) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931139) (lf 7305631303900850290696) (lf 13758931139) (lf 13758931139)) (node (lf 136904835915977) (lf 8191327255104513048646) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1433739) (lf 125353386082356) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 1026932871938015284) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291179273090748661770) (lf 828759097855049740) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023543)) (node (node (lf 12416376981) (lf 900805692213231644) (lf 12416376981) (lf 12416376981)) (node (lf 12282388643) (lf 1026922976736215098) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 8781505945485701529622) (lf 66526963769431) (lf 66526963769431)) (lf 3244303)) (node (node (lf 4228112407) (lf 11543085096) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 868438) (lf 1564735) (lf 1564735)) (node (lf 55531981545509) (lf 999900283486847014) (lf 55531981545509) (lf 55531981545509)) (lf 3277119))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 864785693569187884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 7231916385199915925512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7315742821)) (node (node (lf 139273) (lf 12214919222) (lf 139273) (lf 139273)) (node (lf 8707709976289488437388) (lf 8264979114614571089974) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129756131049668) (lf 6493929535256949604372) (lf 129756131049668) (lf 129756131049668)) (lf 136905775456441)) (node (node (lf 14564139169) (lf 1026906483658752028) (lf 14564139169) (lf 14564139169)) (node (lf 101717107957911) (lf 1008911876761583680) (lf 101717107957911) (lf 101717107957911)) (node (lf 14966939803) (lf 7010555469509138186272) (lf 14966939803) (lf 14966939803)) (lf 3195163)) (node (node (lf 10625756950164884652048) (lf 1035927976698888232) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 864796144299327662) (lf 16643981418) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1892455) (lf 8560172049193664806954) (lf 1892455) (lf 1892455)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p31761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c01480211fab1314046473b8e76029a7cfc31d069d1db6429876c8eeb0854219475f80d20344034875f10da1dd47cf81489fa7102c0fe4fd181263cca7e7c7fd0e891cde03480950e6e3ec27b4cf6904093f3621e8fa29e2f3c5c0684ef786163bda742c58f1d09202e43f880a9f97026c18b80ee9f9301a4068875b10fa1d1404080071f2d3eae0348faa9f8f01a47e34f1981a23c640a5480181a21d6c3af887d10da1d144008fc780fe002423e4fc58726101a7e1c075063203ba7e0c4af0a693e2e1938f8a9f73076c0488fb89f7f036c076834a9f7b0c9c354499b8816266a7ddc3731e013ee608f83731e653ede01e80a69f6b036c1a74fb18a1601a421e8fb09f6701a47d8c4a308fd3eb67d680d09f5f0c8c3544fad8ebe1d240404fab801201fa3b2c76501a13ea6161834a9f4f01a40a54fa581ae03a41a54fa38cde13827d0c3e103f93e7e1b882869f3b1d2440a473180d21cc27cdc3370672286a7ccc75b01a13e5e135827890cf221443386ce9f2b01a4149804100f93e4e07580e90d513e4677a80849f1f03ec14b83051e013e362ff86ac9f1718bc3564f89839e035c07483ed1f0f10241a74f8581d603a430e86ac9e0301a478f88330f4e09dc00980071e013c7e034874d0ef23c7a78bcf1704f91f7e42987de9e0b034478282049f070b0c1a34f818a1e03423dcc8330f711fde43687f69eff08bc17d48078fc6201a7bec417069d3dee41987848e771cec0684f79845e09823aec75d01a13c2e1da80d11e160642747c0d10a6a3a3c3ad4f779e6a07f2788c22d1e213dd602f8f089ee701a407980a300fe3dc63a48754855f0ed41574eed80ea3bb27b2c0e91ec93dbe04982ae9edb0cd42084f6b85ee0bf40858f5c8faf22143eb4f699e361e527b3c8530f6d3d9606b834e9ec7042c7ab4f6182220d3a7afc8190fc61d627aec319069d3cb604b810b05da3cb27adc21f0b893d6643987e89eaf0bb41a54f5586320a1a7a9c6f71ea31c5c438888511053d3e23785fa9e9b1f343d6c8610f593d2e2978bb09e9315bc2a04eed86323bb27a3c65b0bed3d1619e840c90e721d443947638ec603427a1c6dd06ae0daa3eac40d0e871d0c3ea4f4186ae0da279fc1ef080d3cf631f8e82838704240e14f3b86521aa2784c22d04c11ece15880d11e121eca3d8c87d0f613ce6114860b04fd3cde43687a29e6b1e543a4c86d0e913cce03580d11e320542798c88d0fa93cbe36e83691dbe1bda3a9c87f0ea53a1636787171d0a2192796c05b016d3c9643f87b29e2f3c5c3d14ef380da3c923cfc1d103560344052873b8eb621f43a84737900e034439d87648e571e7c3d3872b0e6e1d144028ef29e571d7c068473181a21d6c3af872b0e621d144008ef39de60202794c0d108fe1d7c793c86d10013c9611482789e4710f42a984849e43047c39a4f1f80fa00140a44f1d9e32034239ac73501a13c6e43687749e331dd478bc86d0ebd1cd639a87608f8b1cdc3e24ef3801211fa3b8c05b04c1070e04b81c31de5094643e8770849b093c5324249849209441268a5e9e2b01ac02080fb1e2701f477ac0d11dea1d12788c32500ea0e04143477790a61e0a39ac7350eee052277ecefd0f3d3c3e0ec81489e1b21f43cf477f90fe1dfa3fec87d0ff93c2e3bf8f0990fe1d72783c79103fd3c1677a87909e07101c18d84328f4b1ddc42987a49e03052403e8eff8ee23bf643e87449df721fc3b44ef98e6e1e9a426c885109909ae3d380d10e6e1d8a131c263004209aa77bc22904ed1f0e1a080d10f863bd643e875a9de7016405b4ef181ae03642034eef80ea0c94776c22d050d217e35e873f8e7e217a775c077087e1242774c023006e0982440c8810e2d1f4e234853e88030eac38443ff880203a41ff47418e821f4a773c23704721b5a772c2731a793b8e32f87049dc304bc0c24ecf9d9e1f5276fc8710f9322143e44edd88ca14fa39ec8730e7a1fa42064edb8656103276cc6ed0e460ea438447e59d4a00e23a1c7430fc93b5e117805b04c93b5620783770fca1f4644687d09da703b42d14ed183f6103a753c36b0f971c5c75387ca8df31b6437c4ecf911a21ba10cc2190b892076446881c9d9b0f2c1e6836305753b2e43a87ca9d930c8415c4ec7863e0aea762c69108de13fa761c56d0e421c12760c231045e0f3a75fc3cb079e026c117832105753af675a84a119493aee390870c9d730f541e747db90fa1f6a75bc3d90e3d3ad6259849f1951123603b848c9d67002400280010a1a127c2a6847d02963ac64018eaf90a61dda756c48f0c2b185430f86d69d57038407380389d531c5c41f8ea790ea221a752c23104661b5a751c0770a3e1232750c0770e0a1bac24a4e9f8a5203ba74ec7230e193a6e375870a905721f44154e9981aa038c1104e9780e2043c0464e9580e2132c0464e9382223a46212834e9d1f21f44084e8d863a1aaa745c717081a220c44287e69d130f7438f4e8787b61c7a742c88d11013a0e36c86f70bca3a06438883d910a20f273fc7170f7e21844444e7d8d2a1c7a73dc62f1ce139e639083ab1cef15ec3844e758db21b9437c4e738e220d6c1f083b89ce308d418f828e96f32de42af856116d92de65b5856316f12c467388b110ac62c92738c55f0ac22c4a737c3390d120b4a37ac6d90de92efe2978533177d) (ReplayFast.packedGroup 6 0x21fe184831519c10546035855310fe3ac40a8506d808a01ac07a906910da41ae1288750a0d306c405143e9860e102c1f444b1808603f415184b10101419e021849d08fe41967e7807e826b012c09a506380a202e2830c1ed024e0692282c6950a09417e06d80d90d5141762bc85bea0b7028c81481fea0b3043c74ac0571d29415e0ef83730291415607c804909ea029a315c055099a0232312c6250c561b5a223c4470dad3c2e049830d1e1510a677e8278884710a4211871ea0a70c6c088841b068d41461128f951dfa09da09ac247026940e60889038a09f12f4247504d8a1e2022825c07303e603ba824c417068d411e210871ea08b00f425784f500fe410e7b880a49e0f0944783504183e60c6c20b838307f940de201840507ae40da81fc31d06953f960398fe4a07b0c6c7b0503b861e3caa81cc41b069d40de1ae83cea06b105c819c31b069d0fd61fa80ee9d3f07dc74f50318b6614d2817c43708f940b60908158a05707fc05290298ea61e4a813c5291fd5409629284949d3f0ca474f50238a4a124a810cf9d0a69407e25a85b3010a3cd40ff501d887e406e292848ca0331df40c943b986ae0ee280bc4f5014940561b487c920271f9c20650118b6607fa807c4bd0919403630d8494a017052c3d2827ea013052c7578732a00f17c4381866aa00b10fc2465003806e11da7ffc8090eca1d144038ffea00312d40424fff8102002423e4ffd8fea13a422b4ffb8aa605427fcc8091e0d3b0676082609fd70ca4355481f903e07fa7eac76d0e653f3621f84949f8317fc24a42699d4a09a27dcc74901013ede21f848e9f6718147d3c43708fd3e8e3f7871685f3149c07742f585f21c7417a4f998d0a20e279ccea90bd1207e79c87948d9f207c3674f97823e07443aa87510eae3c6c3be8797029206440fe8371076210241fe43a381460e8c3aa4f8f8e9202127b9c7551e731dac09b444388861b5a179c05b05e613f405d4f2383ba202278bc07d1dfe3c3a78ac32908090e8e3a4807c87370e6c36983a28ebf01d43af475b820a1d6a39dc08f0e753af60368f969d6b01b478b479f81ea1e7a756c0771d591cde28987368e5701bc395488d83a63c52157c093055d222e07f8fc0911302547d14887812a3f32442c3111f71220e0378f3890ff1454791487d811e3dca43ac63b1d7921b60e98fea90d701dc7ea486983a63e9a430c1d31f1d215e2868fb290ab023c7db4853896a3ad2040c069010101f6034807c810701a4041407f80d201fa042c069010919de38786768cf31c3c33c46758e1e19d2339c70f0ce5179e36d85e68bd31b6c2f441918122064213bc06d04ed029e04780a68563024c15841938122064a0cbc091032d1206037848088ff01bc23f40a3811e028a26fc09509bd11f6037847c890b01bc242448380de120a0cac091032909ee036827a84ff01b413f427980da09e213ec06d04f905460358150829701ac0a5414d80d605320a7c06b029d0526035814889bb025426e40a5811e0292054c08f01510db636e836c86d71b741b5436f8dba0dba1b4c6dd06d1138604a84e08def1b6437b43b98e220ee21dec71107790eee38883ba8df71b6437d45eb8db617aa2f1c6db0bc5179636d85e4907f21d441f4839910a21a23ddc8850f751e2e442878a8e5f21b4397482390da208a3b5c86d0ed5202643e8f988e5321f439447f190fa20223f7c7f10fdd1f3e3f887ce8f831fc43e047af8fe21eba3c7c7f10f1d20de41c8836903f20e440f478d90721e32428c86110a121264308848908321844204739911a1ce2425c88d1095211644688448fc71f8c42b48358fc620d2413c7e3104d20663f188188ff71f8c3fd48339066215229dc8530a7520c64298830904b214c412479790a61e5a396c87f0e591fd643f87f48f3721fc3cd471791161c5a434c8830e2d219644487169053221c38b46cf90d61b3a40dc8690d9d1ce643286ce8b2320a42c8453b903614ea00cc73900311cce39980188e5f1cbc00c472d8e5a0062394c72900313dde07d80691eed3fde1da81db061a0fa277bc06d1ded3c3e08f806b1e1d3fce0e88ff29eab01d47aa4f418dba3d02763c09b1d8d3b2604d8ec89feb018c74a40bd812e02f205dc097017539ee03a8e7a850f01d414344e7813a139a147c075051d0a2e03a828a851301d4144428d80ea0a32160c09b05810ae604d82b88577026c15d42bd81360af215fc09b057d123e03b848e82b301cc0ac40b9812e02e205bc097016d0236038808c834b02640d2449180ee1242249c07709253a8e2228ea29d2f015474b4e7180ea39c23b4c74710fe1da409b444b8baa112a7bbcf7700f93fce0488119035206427f8c7cd0f7f21843df4fef860e040420583409ef71c941ec8e7c9ecf036435547618d2a13fa3adc7610b5a1d6c43e879106720812159c0910565125603b84948f073c6c3ee42b3832e1e0c15945b98b721f860f585a28f073d9c3c147a790661f823d1cf7b0f4d10c63d1886d0fb910ae218871b0855203e3f1880e8efb21f43be4fed811e03dc166804701453fae08b81489fd30bf4085834e9fcf0e9c1a74fe583ce03ba7f1c22d04c93e2e2938f8a8d5b0c8c3564fe180e201540464fdf8a4a18e27c0c5a504091d860828f8081a31d840684fdd82d20e927edc5790b893f6634c8b3c9faf)) (q (ReplayFast.packedGroup 6 0x1d4038801b005232ac6f88e5f094622bc149829b1c7e371473583ab11f2099a457c07700e222bc459456780ee01c42b388b311621574457c8ad09a2119429888ae8acf01dc03a80730ace1c8c76c83ad1be6377c3848e371aa61bac48d45678ace1bb407280e300ea01cc03883ab03160e6c1d08e9908060f04867456780ee01c400d80290ace245c26b86610cbe099c46a88e3121e093c06a80e5069e01dc0398db11a6a246e2a6892892330d5480a49178ace039406a807700e2006c014891b04ce245c24f84b518d60a441a78c80922f246c48388d9122e23bc48c85b306aa093c1b487c90fce24ee19e8410923701dc03888f910a623bc139891b0dd6465247cc65b127614cc47c490b886e419a2b3c6f301ca035403b807500e601c400d80291a5a135c3308267069e31d42b38c4b18e21534485456798ea14348cb807500e603fc6d18d330a9a159c4128fc69b4701d4039829d008234dc03f854d0e9620942b34c7580ee01d40388c751af7368c14e8dcc9a5b465c03b8075122e16cc6968dd9234635ea696c07500e624542a68d391a5a468e0b88540a32f01dc03a8071093e12d463a493b8cb619848cb490f927609cc19e890e92770cf447648e391f609cc49d48d591aa09cc4714e6d85220a4c6424e67a18639968a08368926310dc22a48f991f209cc4984df58e8e1fd422a490b867a242a494c92911ee09cc4584df381ce038c2d14def9cca37cc6f786011be939967368e650c06399a736c6050c1639b28d0c4092335467e1488c86a1930f74864519d833e071a8cdc0e501aa0d3a8ccc297052636aa8cbc8ef04e6246a8cac07700ea464e2e98636a3230a5c7034fc78e96200c2518fc687d307541f4518f8e5609e276ac1d903b63b528c6c12b024a071a8c5c2c105760d748c4c3d50795461e21b849b08f946164da855f1371460e1129181862609e27dcc5351f7220528bfc7f7101945f6293848ea2f7188c8895179863e0b841a54fc5864a3f127b3c0db1ecd45de7738286a2eb0f5c38f517380d607843b1517181aa034c2208061007145be185827ea2db041c046516ba13e1bea8b4c5230892139a865c3d32195459e0398071043e06128b2c075051200bc077516390e220f42f146518d16194275bc7251d6d45862e585e28ca3114c32885e2a29b174c8a6515f8d321744339515d80ba02f289dc6dd2275456e6e38ddb0cde378a42ec83f10b9456637591578e461c1a8aac7230aea1c228a9c097013208540e244d588d21352214c4290101454669f8dc906e6380a8a7cdfd19e20b1c707514d8cba17d28a5c36b0f9e21ec37c51498d261c7a8a3c09701360bec17a8693225145162b5853ea28717948a0c8410f9944fe1aa836aa27b3b2c7a041bb83761c5a89dc7cb1e81161607080dd013a02642d18584a27321c43e48f40a26b1b6489a51378b96179289acf510cae1bda899c64f0bc944c604e80990b0d184e30986d690bf217c432512f90ca21042f1512d85f644ae06f80d3069d41c62899070a25300740178266a24f214433a4d6f8e2220e2674cce91add1d063728740a24b0bbc1a54d878f9e361a3a0c3770df21d0443d4f71807a01fc7b88854a247037c069834aa2431cfc4324d8790f61bda674cce90356361a88fc31f046a0a2288eceff0291446e18c9112a233017405d46c98d821b242aa5117847608f436b511581260c0c3b15113845a0a22827c43f209d44463058482a21f047c78c510d85463782885c31103c63caa884c10b05be02ea883c1ef078a0692882c11103d203ba881c11103d603ba880c527092543fe18b834aa1fb0c5c16d90fb845e0ae287cccf1008a3472861c685218543de32585eb21eb3a0437b45e98b9617a2879c4ef09d6330a843d0870ce9419635e873f10ed359e832847c9acb35946b386031a75338628684a319c2120a878c03d09de0292877c1d9023e0642876c04d026d43ae04d832101dd43a61928286a1cf045c08f8cb2a1cb1cb43a34f1980d63c62871c06321c317c413350df80c600e286ec5d921b71bbc36b50d98606089c16282b0a1af03b406d82890042023286ac1ed024e056285cc51f21713c760e98f1d029d434e0f783c506420ff2764c3c51d9143461ef82ab0791433e20183c3206d0bc61788351821602ea1a4c35101b20d22866cecb0fd1432e1f8835d0791432605a81cca18f195c32589eca18b15ec75d50c38b921792860c123034942fe2328546a17b15b42a050bb8a521aaa85cc445091d06ee3c781baa16f1b7443250b586aa1f3c1b450b38cfe4222858c715011e024c84c50af8d0e20a2856c0b5033e072a440c46f0a8919de3418881109619da855c4690a8d42a63ec8ecb1e85429e43886f8a14b05042a250a38bae175401c50838b1a420a850c19f0b05427e7ac840ea13b156c37c509b827a150284cc33905a9425e1ea871ea12b15ac3e9485190a22192849c7170d7e1be2848c3d30e3d423e7a886f4a11b0d5c1de508b845e0aea844c09501264202843c873109d42167a886f8a107024404781b983f606e2840c5cb0cf13cfe19083c51e7d41fe03688051e4e3be4795800f04f141f604b810901dd41ee00f8260a0f310fc25d848c90371844424881aa05307f481480a2a0ef017405c507580be099a839c7530ffd41c621e84a920df11fc670cfcf0101) (ReplayFast.packedGroup 6 0x33c24151b781fa463a8daceff00fd3c2602a8f08a36740b40c64fef858a3fba8d8c5230d59463e48b918ea2df08a48b751af9c7a391c3378dfca35b19f434386851789469e32691a6a3571bbc24851a98c9a191432a8bf09d7f2ebc34c8bb094471bbc2e9863290eb190c32b8a228aab155443a4bab879e0b6c75f48538aaa214c656455589461552510d1a71756195c51051a78cb2195452343a3807a0e8a42ec6850bd6217435e5063820e418a8d0c2db0be209961178264a30307c4860516381f2144439d51158dae110c887c5db00713b1e21c84eb09b935ee203840507a60f3a61fc61b22f925c611a8ec6874703cc1d149659af60a5c61f4959809e12b42f0845692af255c4ac896b049e25c24acc247049625fa4abc95712ca09544ac46a5813a01cc1cc83911dce1b5c22480388d471a8c07686a4a0cf0c6414450478d16178a815c6e10b92458c37b50298c164602654c1b1195134560e080b88b8301142e0402b805615bc68a4ef38e7a1bea735cf6f0f7244526f9c37121a534a60d88d1f81ea40a268dc54d125500ae492802a9a2b14cc49a4d0f80e60622685c1e11a03154c0a54ca9859a028a653c1e1029131ae19c841098a7077c8374c51822e04da621c56f0b8930fe1498db0987b06c407a80a4987704bc497c55b0a812496097854091c711342a245c1836240aa210c04501ea39aa015c5c1005601dc038842121ca3232210c02b0842238a2e0c4af0b8110860bc842091330b3405345c180ee00ac2518e2d084205e4690426b90ee1bea015c4210a7a00ac2e0826b00e601c42b7817f094630ec6538c3c8eb7466c213c427208d00ae2e0842104d62494299807700e2310c25b8d29125e143c0398d0100ea343c24b802b003605fc682875b08ee37cc2f888991a160a4c446475b80ee164c274875b198a13ec2c0475b80ee01cc6808071188624bc0f0850f01fe019c047803d01a21cec3cb875b040a468468a492f80ea01dc68783050622345468f84172335249629e8420912f0ab473946c98f9e0dba2e0c42100ee01c429e8c3f0946346a29bc6e30df11086135859300ea01cc0388029084231ac2e086c9124a146429b892f190a314c63b8105060a12642a98ca1112e419c8b98c6d1df20894148827706e20dcc64d8c511de616f2628c171195124be24f892580ee01c42c98073194a31442d4854b221e2492364cc6b094612d403b8555125e164c03980291c3a358c257850f052e0c1472a90670d92443c0b88d990b5a2264446510f82e216fa828c6f71dbe0daa779c0e501c61c942024c4581fa0a5c18288091e321d14002807c884310842e0c0770b82128c25a8d268b8301dc0388c45188510862e08c6b0842466a2e0c5c118d701dc8d384a3096a38d229bc4a3093e14da2e0c26b0b82109c8cd45c18b261c7c0b885c1233631ac251849f195301cc0388c6118a6329e2d68553124931ae24b807718d615541d6910e98d701dc039807118be32942d98c510a96249229bc07700e221d4656426b84d6128c29b493384523af2459c68d04aa0dbc2ddd1410bd514de29b88b3126609ac2dd84b500ee46a471a489b86163bca44ac29320a116ee39285bb094601dc8cd84b51c3916ee251892f052e2302135c933116614dc03b8071005221d48d3826b194a24bc65484ab193e419c63591a90e4a466c8d58c8084d7469c03b807110ea329c014849f195a12642868ca120ce31b48d4807500e231dc112807318a6039407180670e4a16ec8cd8c61190a074c0818305052209ac64d840506e209dc79b889b1e5509ae18281d300ce0dcc2058277112a09aa8d5c291118146a60b885c4a34f01dc0388c8d093e32428cbc1d3040932ae6c3913e994f01dc0388cab093e329a623c19f06ba0f2a499c56f116724cc29b853d1166128c0388c4721cb12646454c47926605e429b49339166128c07380e300e2311c2d18caa9167439429b8933116601dc0bc88d4a1cb14dc499807700e205e464649338a7e22ce2998567126622cc29b4dc38d860daa623c5330ace311c49948b39166311e2b08924916714f4497807700e200a4652855520ce22cc364492f80ee01d48cb8dec8d9312d46e14555896a12dc73045378a66125c03b807500e200ac00d8c471a1e310c47184b71a52155429b84770be21b2229bc533188e01dc0388c43096e34a468d84b51a4e1c0c2aa8933113212bc07f88e300ea343c033846f124a14dc49746c99166342a2aacc471be514de37186f510e221bc41e881d0d9215542f385370a72010411290e51f2937ce03b8071188612d42b78d26988f128c62348b3852622ca623c071187e311c61e817f188b127c6224c4780e201cc0fc81850ade01c46f98c46a34b200c7938eaf1e5600340a5519f8b9619fc2f2519d8ba617da63cd19f18f1455e33586690ba617ea887c0e501aa19ac349834a8f3f02443cf50cf8b92178a837c3111f75419e2f89074a02b1f241b74e6b836224a272fc251029137c634a80b50a0d371621e84dc9b4707648874d3390e234b63e4836898eb093c7a04c4184aa1a342f549299ee6029248dc8d51919245e00b800720dd243e1eb919c8acf15d42b348f9808601fc22b87f50e8d238e03b88e3094612bc69048e380ee01c462184991881235625184af1c5922be37683a922ad159e6f9856700ee))) (q (q (ReplayFast.packedGroup 6 0x1ba62e886e90d3209cc30852db88ca4a7a17cc07705f1489e0cf8586a44b489491352d9888e125290dc6db24354b5e39f87ea93eb195c4fa52d5866e1af274ec57d075a3a72969c3ab0e154ade95b858694270ce435e4859908a21624eaca1314f60cf44ea4a1386720cdc50952d18e1e2ffa967c52109cd4b361aa8ea68f6b089c39787b51edd4b2e11792aaa1b7174c2fc50938ba6436a842d0930f9e0da436386c321092a3e96586810d062a3a965cbbd0d1e2a8a843c6c706d111ce84386f681631a4405884730a0d4b2619b82d286eb0d543728374a58f0cd420652c5812e027428140258132009495952c386c60f22960c6e50dc22cea95fcaed257b14c42998ad095a7157c56952bb8276151295cc5d10d3219d295bc5210b45279632a865713c94ad636c8f50a5670f2c1e6809b06c54ac604c809b07990d8e1b1836500714abe10981cd020e0612956c31111293a9e36e8ea6a12721ec84952ab862e0aea954c6e30dca2c92766c3d7226242840cf85870a423b342d152a78882139a952c575075a1c3255ac67d15694a8e2af8563173d3c860358f20a51319f494452a18cb61c2a941c67d25054a7e09e85730a8d48f609e923ca40f156c2a346cd8d9a481a94ec46f08d24a6e5e0852f174d49161f89244a533091c1b452978c6e18d494ac52709193b3607481f71d99119e3488466a4cb0aac9325293825e452a903d2070a894a467528260a51f15d493c528d848e48b2945c6e524414a263448ab2a22b00e41b19114a50f1c8c84852858b1a162c4d84ab58d122ad2941c6870d122a4a940c6e51679477e8ef86bf0d8e452a93fce8310e21b2c696527d8d86399205bc059016d49ee097855b10a7214c37d5279827a151a93bcab50d1a2fda5cec55f0ac62e7293ac68d205549ce12a824f13a949c609e8544a4df1bbc2ed86d6a4db095412789dca4d725c41e451df8db2477a934c6d921092e6e2b18b9aa4cf1b843718bdca11f1b64847526587be0f3284ec87321393d660fd8f58a4c73a0437a52618a7e1504220806108ed26ee2c589baa3bf488441486c323bd497e2b08bd0a4bb091c51d525b8ac22b9292cc44d0ced495e8a1836ea4ab0d741fc83c8a4a7249489f52518ae615024d6d2510b1616344d6499f933a2dcc2c7899e933b162c2c6899c92c7163c4b152519776163c4dc524f8dde4452926d24d1782163c4df524d8b1616344d9524b97ce162c5e3497da4962b742c7897ca497162c2c68978a493018c02f8544a48f0d7437686d6a48b0e9c8e1473d8e7a1bda921c35d07a143d633f90f522c148c61959230a4831a3441c523f849e24624e8c255049e2742754cea922c148f610a81cca4771f3c91d50a786aa219c853523b8d860da291cc553199548de12789de9e7b17243708f3c9db70f7c76d5235a2820dba919c35d0dde0e82699cd331ce948c60fc84108c7f1b8431f522f84aa48b61aa83688d931b2438b52258cfe489285ad0b50e2d48ae1e9835d07e20f2a914c5ad17c9489e913868d0d162a4a913caab0d1e2f12912c6830d022a42911c05b01710db68a0836c9dbf3b7c37a463f8c7e1bda910c6dd2109487e1ae90dca43b111428f84e6a4371c3c2e5867f24333aa42f24d3386aa34ca90bcf4306d60d5458052158dca2caa909c6d90db62bca5e9c5630ac22f4a908c02b123d2476015891c920f00ac483520fa2ae17f28e8c6e323a1483618b82c0a41707bc2015209831e42328fac68523e9481e097836aa40b0d541b652038e421c7a900c68517ad47fe1958410a3fb1b8c5ec50818cfe4202104c20901dd08f611e822f0bed119e233914ca3f70cf48f751f98c961af28fbc3df1da147d63258f509b8720e441488711d96370c37b50158cb6174c80a51f38b9218f4342912e98bb1c0c62e51f18b9644ca80ac6eb0c6535f66be85ad1c19214e80a88708aab155442951efa27e433686684109eb310447ac86f6a3db19fc5be51eb8046099a8d9d1b30315183e23d860ea3d31b8c57451e788ce17ea8f2c7cf06d5478e84f8e74a3c3097c2fd51df9d960daa78ec06b1e3947761d3839a91b300ac46c51db862e0d3a8ecc235063e0b028ebc68517e93d467a886faa3ab1b9456251d38e1e2be28e8c55f21092bc6342867d15e1399e31e8e669f7303fc7dc505b81ea416a785c1db1e15407e07f901ea05718fc8154ca9820232a22e0c0f50b813f1e07f8fc6a21701b48854ce181fe33820a8c1e102a11cde07f8736a2671a148994899808e22628e7c1dd032d444628d9110a02f03e480b510586364412834c04520d142b61eb90aca08b03e482242af861a0aba444c5171111221e289888691070c3c441487d807a21f28dfc237237d468603191a09d8f142c7634c3d808a30f22f4c67f0bd145561d691549f8b07cc7e2515f8cfa457a861c63d21853c560fb8f1490db01ac436486b821e21aa42ac0f310a945b6028916ca39b182c8c751cb8122024c84651c981b2036c15d803709cd4226294832301dd214629290788cef04bc2a242d591d2253c33d82d50cee422442851c7845a0a1a428c8d30d26250a33bc67b0e1e1b7442842d58e1e1b7404a80930cee023c0498e7f0d6a0b528e2ce7f05a9470e1ae839ca267093c89951c186320a32400c801000600446b351bf86fa0a2a8dec22d051546ee48b827aa373) (ReplayFast.packedGroup 6 0x153471b406783824b9469e8e990382019c2ad807300e2062c37f802b270a247a0e0c93500ce49444a8406780ce07042b38950838324ac0e0806712a10cfe03b80731c6a154c6a841c18dda1bac47f802b123e15f44a3807500e64e1c77240679a7a244449a855711ce34f403381fb0b261b7c37c88710fae1f24015891f113a2284850875b2625019e2ab85930b0624d447386df0df221c43c587d7111e34f446889350dbe1be443d87ef08220cf403385951161019e49a86f910f61fbc208833f067a31ac2c5858d081e0c1c0f188710f9200ac03380d10eba1f7c3a980a903823d0c8a5835507dd070603381e310121d143b18ef901a23abc3b6807500e601c40e08005000e012c01f922d0e6a09dc62541c183c601dc03a807300e202040e08c4918be316c1b981171ff5070649a858d01c603540398071044207046288c3291a31b7c49a86f910f61fbc2078411060e078c2c988710f161f5c447802b0db201c4033850f020a20243a286b9067a421491091df009602046008c0702fe3022447d083111d21862c588388aaf24d469e80e701c6155c2d1891106e21b7c37c887b0fde01d4039807111ce2344207840d03f20cac64983851bce32744308d5c91a31b7c37c8879106e4dbc45088710fae1f2403a807307be0e6c3adc8c12142240c2c18f412656063c120824f11a242344a083dd0d260aac3ad82f68aaf239c46b89350dbe1be443c883726de00ac69e889d123d14e608b85390aad227603980710ae6426c74c889d030a0d5494948d79a7a1b7c039807111ae23b448383550ae6426c74c8ee12295245601589149a7b24d469e91dd24a3157c49551dda4a2239c69e86df23ba484447f857306aa4a4c2a051dd81c601cc0388027074e47741f881a5042a04f40c1525181ce038c2d18582a3bb01d403991dc912704f4928488f911e472c8508892a6fb17fc4854f3581f607f479a807e9dcb3b944604d3d80ee01d4039802b12a2159c37686eb11fe247c2b8892b270e251c460827326fa34f29c3c07700ea154c2a58947118209cc6f6538580ee01c426b53838ae61f4a9c0c07500e61b5436883a08e731f2438883570d9a1ce29bfcc730c1632329bec5491a754dee03b807500e61bbc9b086d507494de6234914ca6ef0c8c88b918aa6eb18bc6c64ca9808a32a2282c0b50a0919ce33f86728ceb19fc33a52a58e464a928b0c67f22c13d3e3488f4e913303dc44c506981ea41a29aec69326b9484e36e92129cf31bb473c4f89862a3e2239ac06b0e693b560e88ed49eb71c947ad51a580d646927e3c1d32689359e257804300fd21a67e384a31d5e21a400a80051acd4dce02a87e4a19b43347a152418db6490284fd09f0ded4dc618e9102a6df07ec2c685b4a6db0bfc17e8343058140de0a983a0804b0f5c04c809b01ba037c81b8024a6d7041c05d53698baa118c2fa53678daa1b441cf4d1f808a075468f53658c5a1b5a9b1c1f708054d863778636a6670d8c999535f8d0247462c591d0a6674ccc01c535d8bae09742fb423d847a0b0299dd33b17154d6e2c589e6a6b30ab41695357811a06129aac13d1e912f8623d8be0a6a711bc2835351858a10329a7c7110e1e2d929a6c4630a894d2e04c809b079d4d1e04e9346879707dc1e5534987c22b1280bc049202d0afe11782bea0f700cc83d5347888200e29a2c11702954d0e33782b0a68315bc2a3533f9922382c14b8ddca67b0c941444da38aa6368a99dcb6707c22cfa99cc4e509fd06760ce9335266f4b3c2c353358b02160c273819d1d554cce98e813b07ae4cc60cd812d02ce071a997c6ef264a1b5a98ad31513c54c5e01f807e94371a3c16c4a11940228441f08a1aa3334c5c63491991b414cb612382a4a657091c7a05329a64a0e72993c4a1096e3232992c35f26494c4e03a80e526254c860fa818aa62f4c8498b532586c200e2456c02b115936361938288988b01b46224c939bbe324c7068d5310c23632991cddd1b7a0a4c6485321853a0a44639531f992a383c14b8de0a63b00e409d8540a63702d428153199c4e382c2058d8aa62f37248cc8c7c86cf0d9c221480180de200298acf41140508261098208a61f4c3c6e4829b18f94c4e03980e308060e6a988d1e90ded4c3e14c82a318e50fd62d0905c87e70fcc1fa530d83f2171292bc25524ad4c2e29284d6a6132ec42b08bde8b7716ec1b453078e4a0862328c5cb0ca149e62269278a5ff0aac97f5305859a0e8a981ce0b0d6a390a980c45f0a7d4bfe26d86789b83036406b84049b77085c2e24da99b5237043378dba8ce7172c33952fd8636101297dc6e30e79183e34c860e8aef1bac39085771dc54be639085770b8949f61aa927d2515474636c91d0a1a3434420652f78ab6426a93ec55b0a8204bc753510fa4fa17922ecc5d9221d4bd6226853ea5e7117c2a24e65825e4bba135c26b0bc917a673285e8a5e30ce42d88410a5df11342a351378cfe44da976c7bb0fcd2ace346867f15654bae7af853484d721041354e819d021bea735c3031cd5429e37290a6a3eb1b6c8fa51378dea3a067409136a4d70d7493591c2a46f095491b8a64a5d320e4973c7e718d54b9609e85750a8119d62e58674a5bf093c96f52e38d322bda93bc67d24ed4b861238a429d531c3c75451c58672471296fd22d228244da96ece65226d)) (q (ReplayFast.packedGroup 6 0x131425f8ccd0bf24f54a25c29f13ad512601b848ca88f130ca22c48d01b6023291cce9f2471510e7b09441884a32faa1fc6b5199d50ce2ca942f0a9a50caa1ec6bb197950ee65f9439063a043474854398d62333aa1bc17b197d50d6251849f186250ce0be8cc8a86307540ef8cb5285f058c658542d870e32faa15cee128530e0465f54279e1e32caa12c43d087233146619423897e4f9a499c093126550861b8941f9976434c659541d9992506e0c08cbea83304141898297282f128c8e644298006003c21454158c36504e35d8ccc9f773eec6585411a81232faa07d11f1975503665f940b82d205b461884a7199150260b28cb503a24354659540782d232fa309c6190c25501632e869322ad500e25e8c3e81570f7405581cca137150484d90c0a80312642518ca09aef16cc2d48d76a7ff16cc6b94b63970e2d8c1f08b3aa7fb2ce45c283e116c1312e3178c4aa7f703ec0fe53f989ea13ac66353f789d645fa9fac1d30a9a053a9f9c1170e691e7679282ae8edb1db43ce4f7181e63dc29f8c8131016137a9f7c1d90eee064a9f6c52709294f7688f911b05f94c7e28e888ca61f3c648d28c69802a11f214ac2951b7e37841498c94852b4c3c14d829518d14c3e6d082a118e53e8610785be98df4c3c98f4c65825606925bdcc6f1f424f746328c6f1f424f746334b5796ae2cac1f08b7aa7d7278c4e88a149f4331bc14f82a1052a31c2632c29918c9064608f87550ea21d5c78d877d0f2e3c3c7d08190a7d3043c9f3c05701193b3e73a8ecf1ce54f9604b809922a94f8e2b58540a7c3025c04d87190e360bf29efc031092918ce36986d50c654f7614d82a30542367a9edc6931d6d4f6634892c4a6970d749a553d7813602641ae8eb8a7ab32dc2f08cc2a7a706ac0ff53d19e4e11fa1e6c09b01320f541e653cf869e0bd29e6c6910be94f2e38786810b1e20e296fc67f25bd47968b090f510861b0c8f253c9806a40c62c390310b01498e9319160a78f1c549c8c65327214f1610a813d21914ace1ea92b3056e4b0a9e1c45f26714ace01c81a32565167e271859f0b0126562c5858f13294786349847523c14f0617e810b01714efe2eb825d1e9d4ef6387867d24d14eee1ac813106d54ee62c68838a3f31a148fc53b782ce0e7a9dac83d1a5b34b436585e6a767045c0a6422b844a08ac1b4427b844a0a4c13d52738dca361c9164a5d93d62bac1258a5ca4bb49cc92e8a9ea1ef1a1487b53b18d960da29d7c19f24554eb63428c489f9f3f3c2ca53998d1a4e629d5c30504f14ea63fe87f2a74f077c9a253a581fe359a754c67f1d51427e372909e8937013424d53a38dde0e929d0c357055a0ef2239c5d10d32190c239539f9e9a4cb2422c8450f8d4e763888e8aa737161c8c08580a733095462453958dae18e47739394a72f0adc75c50038042400a9cac325071a0a1a9c9c05901794e461278c48a71f174c9b8c69108de17d2927c6930bed369e237853e98f314a49b843cb83e20f2a322d325249d183e322860e98df369c63c8c6e9b4f369c14b82931b69369e6d3829d1ba14e362d68202a71701a407e830301a14dae01b802f005200841eb92c2903f045c0e9881ea2ff10e426f917f08ad0146028936aa713018429f44518a523cea07bc2cd01ee005c00487a10ea61e6c051889904b6163c34285cd08a244ba2fec6910bf94e1e0918582a70b0c4413e50e9845a0e4c87451cd8a364732967c0f3010149fe0ea81030ec92fc619182c08fab39cc1f087d4949b49fc5f88a470c7a2932949ca4713e209544ee4af3848e092c579527f8cae192c3218a42a4a34944561824714dd4946127824b14ad47ee02a929097e3193c3238bf0a14f010485351f7854602128eec04100fd46fe08f814aa0eb3a9483a51b7823e064a8aac3db0391453688b82b8a297074c79a510f846a18741444f05860e3c12853c29d00f9421621e851308fd41ae01e807e87770d6c1dd503183e206921b3c037006a0d9a7b4c1d31ed20522808c09306060b143e14c4186da31023acc7fb0eb13fee02a826704c23eb634985f49ea31c842e24f4782064042772c5d31e8d3b8611a831f050d3a660878f5c9c6f147c22284949bcf41fc23f8d538022005c75e4d3d89ee0b62698c31d1f6a3a3264ec49f2061324e22092ce98b71474350437980d601b41bc4c4b864e0a32624cc490d82443a624d27f0ded30ce36e90a68893160c2c38449259d302610683f70855301e1298f4098030e9c10a842a926b1b642c78f50923f018c9a3490780e64acc09380389207182c3018e3891db0c148db48d78cfa1a1c51648d183ca0692458c0691f592286311904e913b13ac4ac488fa37e125496c803707120a2a3efc519230d1d6e286854d230d1656289843d08f915f608c81d10325107e0ec814a882b107c20a871e8acf07847fd449b886e126c22a4557987a41ac436433f81fa02020e0c24f1ccd039e23486932299019e033802b0ae6247a033c54100ce239c073892b038204bc49a807500e604f4450833f12a21b8c8a5853706a60d5443d88ff0fde0e9c1d291f712210cfe49a91550756244447f88c103f647ea0e0c93500ee01cc2af89510ace05c42a585490b5634c2073c92b00ce24d4039807101ce157c4a89155027a3a640c540e79256039c07185a3067e01dc0398d531c7e) (ReplayFast.packedGroup 6 0x1041508f17288f0dc4143531f9dda0fec87e504b80ee44c4077831b292541260198393294d3a7607f88b09af707a40fb8cb5263e332a017c235045a0c942ed8037005e0084a1b808d1af633143119447091612fc666904b0bf24f540c38e9d2092512a6bdc021011a125c11a8cbb199e0c3c0498283045a0c9401985ff0a3635ec24194ad294e32c2a56d437196a074c08191a49af700cca538cb12962154c0fb8cca828b08d465d8093045a32dc65894ad0aa6332c11185ff1af605146634d7b850608d411b832503ee15fc6bd54b1996e32c42a68cc90aa6332c111802f005203bc2908cc7028a52bea0d8c30828b10f403780411f621cdc3ff81450e5948e611a8cbb045a32dc0178029295e18bc6709239198952be11a8cbb045a32dc01b802f00524fb466285530a9a332c66485291d3e51e42dc8112a95b08d465d822d196e00dc0178029061e333ca548e9f1996154c66294ab8c5e4fb2a54c30f199e0c0c65e8ce128f1529e0f98158a85750ac65d54a5a93e3b828ddc4a9053618148dd54a39dc232eaa50c54d029233240e9817f19693f9e08783191fcd527e08783191fce32faa4ec22d21c1526e18c911b051a515c65b549982223f92a4bc50b0872137aa4acccf29271acc65e549188722272a47c40b0409523618c8cbd29170c9ca1f548983be01ac1b9900b1e563ccc79b801304fd402e006800f2015521e20588090f221d8c3d38371070e0fa47fb8cb1076232cc39a93fb022a5192a3fc1d303aa32c47c0c3931981338630e8ccd01b6035c06c80d319c230c4a36943c99c318bc662861d199a03c402084a9054202043a2943d19c214342888cc50c5e333a670c111196a03c406d80d704a21ff402085ff012651fc66284a319c2215c04180150e961e5ca4380cb061a0c3c6608ccf0c4e18b4a448cb10aa6052466583711e2a168c2048f80a9130e4c0ac81290dad521e034888d101232c40e881d5196633041c990d4a8ff01043118ccd096e020c2ff87451e1a51fc65c862f0c46521666794838d623332a3fc22706160a4c13c4efd9dfa0202a3cd47d01e2043c6188111196a51e465c80d929063314a3f8288a907044465a810f1862074c049806901e2128c434855323ba332c3a2874910124e141878cc12903409c667547f806e036c24a547d8a161434a3dccc71c6e3312a3cc09303a60c2c1498895111a41bc1b8850f0a2232fc6608ccb199e51de20b8f14a8eb154c7eb547383c2075c6588cb502c651446184e718ffa50a473d8e71198a17fc30e848309523332788ccbf1e2232daa38c10f197a1314a09546f898a188c86b848ea8db01c408780eea8d732d4994837100d201e4078818d070e0e9c1c18cb919820c440ea8809112a024c65b94699976519e16d8348a8c7332ca31854928b63322a32c1a70349518e665940d0ffa4ca4078847d0022002465f807f070e0e0c3a48cb922163302a30c1d5060e20229c2c093061a3caa994d32928b64e14a2fc165197d5056286850b0a1e14446628cc71996333c04e8e3718f2505465e545b82da32fa994c16900e614342858511198a331c667809d088a38dc751945b0dde18bc0449328a70b1424618818d070e0e2c1bf8cb9270a0a6c666850d0a223314667861b25b14e16618837101861424664818d07160dfc1c18cc10a1a12d4662808525b21d142ff8f0d2709517613b8efd0109516e284809d0a1a143c2888cc51996333c222848d01163a7aa2bc293286732fc1c38cb8a1bf110c86f4f8780ea429c03e8cb7007608b402180390886330a40bd455020601bc285809500e2205c65e910f28ae3cac0ea81d703a233046658cb301321ad4667905f1d3d205e081843d0a1601c4087905921e650cc665881703aa074c0e88cc1196232cc0b5809919923a7c64e8ccf102a3c9c23f860b21aa0e4c65c4817a0b243cc087941d020601bc28580950b663274408881710121e5c1808f87040950ce82c90f30206142c2d68535102a3c9ca1954598d56333aa2bd45703a6501c6585457a21e01bc04a850b02062024408843d1e4e11fc2ff941b0206142c6648c9d21e61ad426593e71ece333a887c30106060c141848cbb1972443c667542f860a143403781050a52148c6658cc7012a50bc65a81d71e563c9ca199455893e5072a19c5950aa61524658816b199150be04a850d00de50d4a198f271e560784a17545388fe18146665451a86a32f4082829d008202043a287fd2862333c29485231996331c2ca85530a9232c4a1dc167199150c635a8cbc9d3304346189435053a01040414281850208dc11a822d05ea0f541e49039046a00cc65a82c319760a0c1d882230a1a040c74c8ccf061e50c274cc23704724d923cec235045a0bd4286806f05863334a1d8cb502063a641ec81cd0f3a513e20b8cbea86301bc0498f6f1e4a1d740e98fd782b232c23cec2351976024c11b8223006633041e49431061a06943ae879d19653a760108235045a0bd4087808d197600dca238fd7199232fc0bd8169196a32c42d9806b03a63a6465a8103199a102474e82050f22105c65a8103012633041868a4d0c5e2024a26c511199d3a6611a822d1d320bd2a24c22d196e5124010808d098a333411c84bf0bf24f54524544b997632dc65e82f5058a512aa24c239046a32ec12080db021e32f417a82c52892)))) (q (q (q (ReplayFast.packedGroup 6 0x44443c7c5ff28b10376286802f1972073c3c78cb5020603742a98ccb03ee07c4418ccc11966439c18883731e39200624b84cd099233347d98cc281bb1e3c65a850d020621a461880dd28391e3e286802f197250dc0f281eb03d230c46598ccb198203fc2a9888481bb14340178cb90a9a037465a943703ca07a46188cb3198203fc44240dd8a9a127c2d980dd07a31dec413856481bb00bc65c93f501ba0f4228ed4071861145628c8cc50a3a14546678cc7088a30fa318ceff010918a683c8cc2883f00bc65c829b094a332c25c80850e8a1d24128910b198207cc0f78cb11966152c873841e890300bc65c806d039e3c4c0488cb303da07bc24045aba22e0b02252c02f1972073c0fa81f7196241bc66044819f7633021e8c37319810b2e1d88196853f38dc6634209896e0822106c10101fa055e65a9437186103760e781f303de07dc65890e71a02332a03dc1f303de509c658402f805e01ec618942d053d01ee06e802f03ce32d407d81ed196607cc660807b01ae03a403e87450e9a1ec43e28157050e3b84111822d197632dc7f782af1f5232f20abd42d005d037601780e901c603740208043196e330c1168289050e1bbc1c8815721bd00be106802e841f50a466040c18c460a22017ccb1186200bc060420da8361292104c50f1161030665a81e9198207ac66581e5196601ec07480c1050e12041b88ccf1e1e147418a877928961e9c07e8f88818332d40f48cc103ca32cc03d80eb01d2038c06e8c0b181a08dc1168235196e32ec1e883b5041e08241068a0912ba280c2c681bd0f1e1e3438b87ed0596273c8ff82f4805f30c403d80fb005e333c240822d196e010403e874504a216ac06088308b57073c0f7923921ce052a017cc3101f601ec0e78511005e16ac001800500821cd465b8309061e18c465e931f197516ae03d802f01f6073c2d5807d001a44722d5c06900f6073c07d802f1e2e3c4c659831503de3302252c29f286e01ec0c3837d07121294a248447090251bc6678ccd293e524a252d437030e33246588cb500f633142a684a5199616ac7d08a32894b0a7c1be838100f603a40f884a5046a462a252c1f11966330465d83d1076a281a14fc07b1dc203a414382372892331414f8cb1197e0604664854d286e32d44fc802f0c510a7e65d81f303da07d40b58cc119660f446658cc9076a1524503407b853e32c4a03807a853f129414f807a8eb71dec4038482894b03a41438037051a01ec252946f0c5e5212252cf93198a03a4143802101ae01ec0468497286e32d47708cbb0126073c667851b061e32fc0c094b519910a7e14f85ff094a18743118ccf198a035c74a8cc306e250dc65a851b086e040c24c880108fe330440181ef03ee3abc873856719951296666949f28790a7e06b80e922260a241468cb7004200dc1b8808d094a333414f8cbf1fce32f2252d437196a133474a946f1992330c66293f51d621d6a03dc1cf01d230c403d9113223e0a3465b8f8519760dc4a2b8ccf01260c3c6588cbf0702223c65a947d01fe0794873873480f712946668c3100d2073c06b80e90bfe18743118621199e331428d807b196207cc0f681e7198232cc65a8315012203ec485875d19863c946bd82871dc2088c65d82af05860cdc748c34b197935ee07180dd0506515c1c8815721be32da03dc4a5199a18746678623198a146c6188e9100f6332c0fb81eb1af53a4661880d701d20a1c1168cb7053a32f41a78c31197e0a7465e8425082e35ee4478cb480f733142a98ccf0bfe073c1b8814f0ef6201c6bd848500f6004400a8735062a0c3ca158cc0894b30c406b80e905420a8c65b8cbf197a471c1c38381196203047488cb4890303a4144861d26ea33142528ccd01d20a1c0aa8cb10902154c66581f703d632d4a0d80c0890303a41438155196233341b882890bfe073c0a7877b1d5e201c3a5941b186212a404180090901129607482890c3a33349ba8cc5050e0dc42ff81cf199212940aa8cb10a9a053c3bd88070a1a120a7c2ccb7054220c67c28ccc8fbf1254662459d8a921f7c2ce883110053e267c48cbc9af7154c241402f8d2e0dc406b80e9050e3b84146822d197632dc049830f295a35ec0178c30a95b0dc47708cbb061e024c0748287045a32dc010828d039e035c65f94ad011a51240c08497198a332428d94b58a9a040c98754ad986203044468ccd0a36188c662488f81823334074888f06e20a1c1468239046e188436b488f8182333461880fb198203ac65f8f85199e20046628623111d20060e783150a3620042a98ccb03e232cc8738f1d81221cd2400d1a51e3a024c0088cbb090a17fc88f46318182333461880fb01d208b48bd9113198a17fc30e8ccf0a36242c8718cc281830304314cf93199d0306a498c3101f618c465981f11996030466080e9295a0a8465b8cbf238e200488d838906fa331431486d6a95b332c28e94ad06e23bb465b94b3911a52c67708093197552b666080fb039e3c7c3d38f88900303ec0e780d701d212a42a9851910020c1c1868cbd19761cc616d834a8c6303040e78c31012218c466286010a3612a4398944b054208b465b463181d652b401b84950c623b9aa56c0c118621444a25c11f0122073c074875e818303a461880c1061e0c541848cbb198232f411a81f303de32c4659931f196e) (ReplayFast.packedGroup 6 0x447c2ff862f10ae3312504c1df00d6055c5018a070e8a1d243fe82510292003400a89f9199e3e2c662850d10ae4e142ff940e940f055c6b38cc3088601fc24b84a3096e331466686230921280e0ef806b02ae000c00480050082052465b877b1e36446c40385ff10ae33143178ccf13f3144418a8f2a92b301b465d80930e8a202465f889d9982077c65881d5111f059465a433f852e0cfa2cec5ad03ae331428686b1199a13342ce8cc88d4b330c66284370a1a01bc04e849702ae00bc290888f199e227465a86a500e2043ca368fc31f960c6c65c8cbb1982182c0ea93d127091a9604e8521111e333c6628cc3005e30c44ac85ff0c1632e488d83191f8632dc032911f23820a2465d803328f21a9465849598a1a055c485489d998a14346618157005e50dc0888c311f8632e4305890a911f3314661831d111e510c65a488f805e148418e946d186214340ab937d0a1a01bc0ab91b1204e32ec660809303aa0c3414f4885900e330c24b85b302ae2214662806f0a1a10dc8c386b508fe152466785ff199646c48138cbb1982024c0ea840b1e09221635d86b5199a333c418c61b1c6d20060ab8cc727f2142c29a46a18a4e00bc18e913128d918c607d807e894b12940f181d7198232d4a27903c894b128c0ab851b00de0c3c04980d110121d947578745100e18c4252860b1972446c8e08cb706e20104040949b1962154c6348566894b024c187851b00de055c3b2880710121d1425184a48c6301bc0ab8765100e20243a284a30bfe12967d58856883f0c641a5834f0a1a148420f8cc71f62201441984a519760c3c314c66f0d4112962908cc71f62201c3a784a307b2055c16d8ee1046a0b8465b936d00820fc40408cc128ae0c5465881df0e6d12061879342883f17fc20f8cb9063247041a7834b07b24f743498665075232fa20fc5ff0c16333c2948e8c87a332f466686b3199d07ce8d2847c81bb406c06e8ccd03d3008c4358cbd286e32d40808445198e10fc66193f90a16506c66485b3095614d440981cf90163b1a06ed01b088a331c21f8cc3086a4fe4285941b095a055ca1b8cb5199216cc29a88150fee256465b8e97287901ee0178301061251b465e402f80f630c4017849701ae32fc0c08cc927ce12ac661407b805e037466280eb096a12bc3148cc8805f055c06e8cc5005e32e403d85110a1e142c6678ccb198e07d40fb81f1088a32c46608cb306e6073c61884a51e1e0a6c7578ccd0e96500c0f2cd671985073e03d850b198e037466281cf1992130c75141cf805e32e403d850f199607dc66081f519620dcc0f58cb503e2439c0ab85b30c623da203dc1cf03ca32d403d8cc103e607bc0fb8cb121ce332c2d681e91992152c1e8814a83d307a4a57407b82ae01ec0f48c31083e079465a802f197201b40e7831101a21e5c2408cb103ea332c2d682050c63035c074840908160d3c65e4481805e32e40368157083e073c1888f2b1e6e0dcc13f80130e69107e0ab80dd198a00bc65c80eb012a02440638cc7196611140f681ef03e232c46608ccb2912152c24684c3199107a60ab802f197207a40488003001a32cc0f681ef196233048da905683d3079465a815700f600bc65c81cf181630340f48ccd053612947e48ccb06220c142d68cc103e607bc6588cb321ce02143a5879727de08140d686b71d1507a60f28cb502ae0374662802f197203ac0f48ccf0c36413c661841f06220c2c6608cbb03ee46c46658d6727f216b4810441f81d6037466281e9199e186c8278cc302ae00bc65c806d039e0a7e79582758e92359a0f4c15701ba33140178cb900da073c07583131e561d246b38cc303cf10fc80741e582ae00bc65c81cf03ce07940f488311961055e07f810302ad01ee2ff80dd198a01ec6189437196a09d426284bf098633346618cc90b660a7c06e8cc51c6e00bc65c806d039e03a466393f9087214d440a88110fee202444e830b060a32dc65d8cbd045e0b6c15d427581ba3314075849280f717fc06e8cc501d601ec20f848f087e2214661407b805e32e4188827504e23304318807a883f17fc06e8cc5005e32e4075880119922214661904f199a0a6c20f8003090122160178cb900da073c0218d6709021d141398251101202440068cb3029207b4658480181ba33140178cb9039e130425d8ccd19860a6c02188b1053f025414f40dd805e32e403681cf01d603a428680dd196207cc0f681f503ce33046598ccb196a0c4404881031e563c9c4008c31094622144478549199227e46678f8d231e11fc14d8437199a131c66149f9900230c4251802f197201b406e8cb103ce32d4081850d03da32cc04881cf03e633041888f2b0e923c9c30589cf80fe002423f488f805e32e406e8cb103e6330418881cf03da32cc04881e7196a040c03688011862128c2868f2b1e4e223c4fc860b139e333a4fcd18f08fe0a4c14d8437196e32fc66690071985273e07580e91f1922160178cb901ba32c40f98cc10622073c0f68cb30122079c65a810300da200461884a30a1a3cac79380eb01d22212400c0dd196220040b5888e92bb1264817488f81ba32c40f38cb503ea332c2d68cc90b7e127c2a48b989003143406e8cb103da32cc04881cf005e32e403681e7196a040c0f98cc106223cac79381f5199603ac0748497100233242a488858906)) (q (ReplayFast.packedGroup 6 0xc6c18b8cb9198232ec0ef809307d6055c795460d8f4a45ba304c20f1962031c08a8035004e00b401780ef28da03c40888c31196a074c0a487351d5e0244001874b196601fc0958497096e3ab466645898a22333c31782888a3b0c64019944687d73cdc7e0916e85670dc414542998f0a1e9c3dc87811e6e08a41b982af04ee0cd47fb420f806a162466782991756083c2c48ccf063a32f41938cb90a3a049c659832919820c8c65d83b5041a0acc0638cbf02d230c4a058165010a32d43a2840b0fb60faa28ec2970a390a661078589199e0c9c65c8323197608a418e8cbd065233040938cb30252031c2ff8613199a0a647b487a304f11626159820f024e32cc0488129018e1ad465e8317063232ec65c85890f4218242ff889b280e30c414d8ccd0c1a1854662460d997201b428d81570eb918262c4820f0d6a32f418c8cb900da049c65982b30122031c670875d280e32fc61880fb111d16260938cb3041e1ad465e831b19820c5c65d83b5056604543bf8196880f021424b848c8567083c07680d9024e32cc0948035004e00b40ee81d103b6332c65a8cc11d3e50dc8828325199e30c465e8cb90566506466242b3805e412c66686150929083e01682b3041e32d43048ccf293250c2107c609199e144410743b7876e331a107c127196607442c48cc50c1a331c10783b78bfe38da107c20f197201b40938cb30122031c0168027005e0acc07780f101a21ddc1db87b71982045475a82cb86e20b2c20345898c12333c1db802d004e00bc15980ef01e2083c65c81271966031c305851b0cda32d40e885888cdb03c4a1b9435239a30c2306c4db024e161a304c2b30d511626a068de689c30ec48e743b7805a009c01782b301de1edc66083b7199e1ad465e8cbf0706105c6e043b7805a083c65c82b31af6333409486130d550d1e1c18cbe85671edc660820f197201b40938cb3012204a406381151816303406d850902ae1cbc65d82b3198a0d1c66785290a46332c66381dd0f0e10f40688f2b0eca1ddc793880f239e064c7bb859509c213741db86090c1a19b21a3c6b5197a32fc82084171d720d1a159c589041e32e40ab872f197608a428480db0f6e330403681271966024406381150a4a147c2938ccb198e333c0ee866f0eca0acc40783b1111250946188297197e410465e4589824e1ea466285250a3e16223d4c20f1972055c3978cbb045214240368127196602440638115181630343d48ccf0a52148c6658cc703ba1e1c21e80d11e561d9475e87771e4e203c304860d239e064c2ca84e109ba0edc336c54f0cda3a123d4c2290a12049c65980c72052182c3d48933100e07747bb8ccb087a1484663472f8f6e33043978cbf07065022397c50901b61edc660820f197201b40938cb30122031c06887770e5e333c35a8cbd289e0d3a7bbc509281a11fa435c29b01091cbe08a80330a52332c39791ce8f6f1edc3bb812719660f7c094803310d63da60ed81151d630ed40cb4d7b805e0a6414d8cbd28da30c25d5d3ed19891ede3db8157024e32cc0ed820f197201b40488129018e0344286850b198a331c3128e368f6f055c3db486b90d632ea3dbcccf1756049c6598091018e076c1078cb900da33843b2880f006a1edc3058603198a333471b8491198e12f47638cc299c3146c28b947a9757333c2ff87b7824e32cc0ed83df041e32e409480c7006621ac65d8229076a1edc1578cbf058605a4618851112660a4c83d8cb68f6f04543db8777032d21ae16091890575083ea16820e8e5f0ec416043bf806a52aa107c033050d031e063830100660a1c06383bf199e0c5410743bf818e0c0408a8033077e149c2948523198a332c663872f051e0dc43c3886b1962154c2b38eb10b2921ae01980c706021cbc147812707320e4c66093771af51e1e251945518611cbe0638035003e009c016872f06c60322397c3bf0bfe148c66385291996149c66280c706020454019802f058232ec1868cc1080e3f141b8815182a232c21dfc0c70602009c0168033005e03bc1df82c119760c34660828919c23c421dfc02d0602009c0638035003e00cc1b182890193189c9b240c7860232e41898ccf0d5232e41858cbb060200cc1608313199e148c6638527198a10f42948ccb004e0c2c65d8305197a0c4466080cf0192031c08a8035003e00b41d88363078a0efc65991cf0f021e1c793880f1d8e330c5d58cb7044a1cbc0208c3120b25154a2945db83c650241c18cc0853f07840eb8cb128be32d211cc0690a1e055c14f4209806e125471b93ed092214242928cc7199e332c04a85db197208d465d866f0412130426284bd199230c466190f30b5210e49f8888a841308d465d830f045a32dc11c8ccb02ae33344358c310542010410481e103c632c48248cc090d733346659437097e130c65a85bf0bf24f5491445db8a4a332c2849483092e130426284bd199230c466190f30b5210e4021888b1f72204c149880b196e137c117866f1975140e34b8223006e00842ff85db1ed20dc437782830c6a32e4435831304fe30c4786874502ae359c7ca8cc3196e17c425e9003091a3a8c07680db224a140a7b4c033005e056278ec35f24dd3c160e98115000a439ca328f769af70c3465d4d0183be1d240358157270a32ec3a287fd001a00544048311060e32e465e94a51862) (ReplayFast.packedGroup 6 0xc6c194943f197909be28e820f1962032465c828f197e0dc418f8cc1018633142a68cc9032e332c0968cb300d6031c017875d1e4a101c242826f0c1a32f420b90d307fa32ec1d88f6f05860d22306c2970c4d12160648cb9025a32cc1078cb100d6031c01989331d7a32ec11283c51d92434c65b90fd058610243e18cbc880f17fc3059480863f083c65880c919720dcc147c197199604b46598485041e101c65840c9832e332c064831f19760c9c6678093018e0c6465e820d041e32c403583251982077c3b2880f025a32cc0618cc50afe221c66340c982ae04b4659812b041e32c40638115006618346189437196a074c3368ccf0192079414783710e6919b60198287293e50c2306c20f1962055c0638115006614743af81df198200cc31945678a5216e228ec197199604b46598485812a15fc6634299878a47620cbc1570186331408a820f1962065c0f08553018e24b47994197832e32e41b88033077d065e1078cb105320dcc0cb8cc08533030c6628299199e182c1078cb103c2154c063811502ae402c7994197832e32f40618cc50532333c3058485005e0dc44008cbe890b030c662820f1962045418b831b197633041b9860d0acd0b2ea448cc1197e105c7b04299832e32f41078cb103c2030c6628553018e045418e81571e3207960968cb30066024c14c8cba832f083c65881e1018633142a980c7022a08340cb8c31286e32d435a8ccf1e3200cc0498cbb17e204b465980c3198a083c658811507620f1466083730ace1e0c1f44197841a083c65881e1018633142a9812d1966031c0198297032e182c66781e5012632ec191829983460b020f2c20f1962031c0f080c3198a154c08a8f18832f41fc6a98484825b030c662850d053233040f28cbd032e00bc106820f19620764048806b018e04543ae877f059602440968cb9041e32c40ec81e5197a083428e85ff0186331406381151e6632fc75a854d052e3324313c18118610a660f28cbd025a32e41078cb106e60a620f2c1e5199e04b465c820f1962076404880c3198a031c08a81570a1a32fc6d1873519960dc41b99477198114760f28ccf041e32c40ec80910186331403580c7197a08343138765100e14742918529198e332c21e85530f0e11f228ec02f03ca333c65e8197005a009c28e4627997a065c0f28ccf004e00b401785090a3b3d9c07742b3a04e332a14cc20d0a3a030c2868cc4832f0794667812d1972083c65881d9018e04541948323198232ec1da8299032d0796a1881e5025a32e41078cb1063633041b981570c4d07960ab9431041e32c40968cb90c4e32fc1b98cc103ca00bc40041e58186331428d820f1962076404880c7022a0dc40ab8734825b00cc0f2812d041a419c65e412d831e0794096803305661472096c0c3198a083c019851b199e0c9c14783610259079601981e5064a18cea14828687a3102478a41e582ae33040f28ccd0c3a333c1e886278186331428d851d841e32c404881d9080f0454063873487a3030c6628ccf0a36083c65881d9012201ac063811506e2147465e820d1dc21d7465d877f1d61079610780c3031e18ec0f283270c4e00d400f8027005a00cc997828683cb18cc09640c38f4630c433685ff03ca0dc41078cb1018e00d4013802d07a232e41b98cc1197e030c05f81e103a607646658cb51966149420c90d3220a32ec65e8229052e09e47868745080d030e1078cb103ca0f4465c8cbf06e633043d18c31018619b42ff8371018e00bc3d487b7197a200620b84048f6f1e8c61880c30cda17fc0638035041a0a5ca1f8527091a125c2148fc88f530c6c1908cbd1976083414b893287a319b40f28371006618bc3118f5507a11e8e0f28371041e32c401987a90f4633023d4c7a90cda009c016802f09161314a388ccd01de0ca418d94948f5300d400f94448f4b036c24640c38f4a030c66047a583ca0dc41078cb100661e8e1b98cb9077f523414340c3818630c42848027005a00bc1df80ef065251321dfd47101ba143c66540c38186142433681e506e200b4019802f0f4603641df8ccd05460a6c65e8fc319711e8e1438cb9053633341dfc61b2899030e1df80c30a1200d420343bf80f2142433681e506e2083c65880270e8a3c34288850f282a333c66583bf0c3632e4666837305361e8c6608cbf28ee044a3d1c66d0bfe07941078cb1004e00bc1b9889b198243ac65d466d806a19b424a47858d6a5202397c3c5197519b61078cb1018e045428485250a3e332c66381e1012a055c78c8157041e32c403585090a4a332c0f080c70a3e331c04a88090e8a00d42a58491199212ec2618cc31ace30c20f2c1e50a4a332c1078cb10a1207840ab8115018e147c66380950e69079601a81e509190fae03f800704fd079624b866d1d5e1d2c3978c3103ca32e41f58cbd041a359c8fb8cc30b13228466643bf8a220efc66743eb80660fac18c858883cb1cbc618866d1d5e1d2c3bc8ef9092e031c19f81e5197a030c1f5472f8cda1dec40c8497286e12fc2618cb5198633242d98801110a32f41f586a12899079624b80c70d560a6c66684bd03c91aae3558080867f0a5c19f86ab800e09da336c20f196219b406681d9196604ac1f58cbd006a1254312943e8cdb083c65881150291182614d84291d690fae1078cb100d6031c01a86090632))) (q (q (ReplayFast.packedGroup 6 0x30c42518157122e1cac66790291972054466684db083e14aa104c4a3010507a625793f90872020c34c87450fe2137a061c1e91981019603291db02a233340328f9f199e147465c860b198a17fc06190b9198e01ec6188cbb04123bac66142098cde145c02184af27f245fc2ee86668187147465c8151199a01947cf8ccf062612f466180c3005e01dc7e58cbb0bfe38dc288815700f630c466393f9087219bc26f82751019030e292851f1996331c04a820880cb147465c85ff02a2333403d8c3100ca40fc1a58ccf01da0c0418d83170c1633148278cc30086030c03d8c31095e3afa061c07b1862125c0ab851112b218c406140658a3a32e42ff8151199a00bc1a183ed0aa2331403b80651976024c1858209199614949ef80ee841312f4661807b18620a7c11c406582a2333425e807700f6009c01782db1f96019424382091d55154628e8cb90bfe15421f6c51d19720d0c2ff83ed198a154630586a3199d0fb62ff851d197200bc85c85510a4a0fb42938cce87db332c663850b012a055c204807b186201a4189944f1982078c3b187a707da09cc2cec69914a5154603b80ef0062123a28ec5ff0b39054603d8c3102a217fc2a8851c8b3b01ec2038c308aa30544898802f0c0618146678cc505f30c7417c454f84f6010477e4151997e05442a780e51ef9153e03d8c3100ea32e414d807302ae330418881e48a3b101c65c43919dce0a220a8d439226201ec618802f063a03bc0ab84b70a4e148c6628cc71f62201c3a78151072241c40208cb72236147465c439180f630c414d82a11972446c65b4151a26201ec6188523198e149c6628fb1100e1d3c2948ccb096e055c28e8cb90c5a01fc03d8c31004e00140218041198632dc776822d21be0dc41c881508a3b01ec4358c3083d3106c65a407b80f617fc2ce851d03d232f203dc07b199a15442a78cc500f633343068cb90c0a50f40f4c54f198a07a4667807b199a44c4a1b8cb500e200bc18e849d069e03bc663840902ae14342508529087a332c23f81d70b5a200c3cb82048c1b153c66281e9199e01ec666802f064e36342ce879d0d763a422cec07b199a1546087943c8a9f07a466786a1197a147603d94128a2b32f465b83e9862e1cc20f9c34b058612020f4d48300f70fa4667807b198a13140f48c3e80f701ec65e910f280e32c4a1b8cb502ae5074008c50d03a6127c2a681f300224c3a1f4c07b286107ce24f83e881bb131431190d7092501ee89880dd199e01ec65f40dda86e32d401786a1093a331440b8cc680f744c403d9059198650dc65a84c5198a167440b8ccb0d4a331a03dd0591986501c6588181199201ec2a6854b198a0374665407b999212aca1b8cb50b6614440ab94071962074c5cc85bf01ba331440b843703e6331c290807a893b148c18e946c890b069465943e983a615340f943b58a1a12647d340c7998a32e40638cb7076a50fa063c30500de055c28480db004e00bc35a8ccf0a4614a46638ccb012a10f43c380c71bce1d8c4048f2b0c0a3be43a28f27199a11f4a3a854906e23324355862b1861031e0eb81e1196a32c4a1b80c718621654403874f01090ed6182832b0a46331c2948ccb0f0e02540ab8509285e30c402094511162075c65a43b38656333c2918cc70a52332c3c3843d012a088c03781570a12009c0178c0b181a09b41168235196e32ec18182c528e61d8c7958e6b0d761ee479390d908fa11fc33894750aa2153c2a9881b19620ecc7c040c1841203021ccc4070a4a32f424a80371b1a50fa151ccbf05460b2c65e42a3861a0aac049947f01f60dc403a8069004e00bc195839905460a7465f8ccd196e521c1168509076a127403f84851986018c1f4449d8a1201d4013803b0086330c1f4d3471142331c2898cc4876b102c3a283b50fb60ec41f44485892e127428a8cc51996188c81143b5804e00bc3a2874b0fb61e5c7fb93fb28ca32ca1ccd47f06e232f41068027005e50a4660840b076a0e6465f838707120df46588f871e0a44721daccc1197602646599243076a22aa1ccd47f06e2083401383b106ba0fa43ee87a70e923c7c7c383991961101e8e0831f997e0b2e1b8838707020e241be8cb114123302147c027005e1534658839302b109be14b820d1f1d083e666861b199d079665881df1f75065e0ea948e828f0c9c30e9164825b3fac66040c9887e500a063c5492875030ea208cb4805b0c643194027818633142868027051e32d2013c0c3198a032465c9435005a009c1378ccf032e332c63c8cbd059650dc61888ed0bfe083c65880c700d604b40a3815703ca3ffc0ef902719810b2e1378ccf019232e40cb8ccb004e00b41478cb5286e31e4618829719790a3e0a381e502ae04b41078cb1018e04540e98f1884df065c665814702ae04b40618cc5041e32c40638115005a00bc35a8cbd04de32d40e98869186251b42908cc7012a3c62137c1470d6a32f4096820f1962032465c8157018e030c662860b0595051e09680c91972030c662820f1962031c0ab8147199e182ca448cc1063650c20a3c12d019232e41078cb1018e04541948323198232ec0ef83731fa104b60ab80c3198a083c658854d1992032465c8197199604b4659811504de074c0a38cb5286e159c618857f199e331c305843d10ae200c75794a1197d09be18f8cc104de) (ReplayFast.packedGroup 6 0x8b486f414780f60c7c618412d86e203046588cc103be019407880db00f630c4034906f112a0a6c14b8cb7199a32f4009c0c710123cac39a87451e6e00140098d6700fe09fc66184a30bfe413c66240c780ca030465880f100f630c4049800d197605248d08eaf19861d2c6b340c1804e00bc0ac9433018e32f40608cc5004e00bc0ac806501e2036c03d8c31052e044c251821d010a1d142d19462818f009c0178159018e0d1c66040c780ca03046628027005e0564994837101b603640638cb9025a182c3c7412d80ca03c403d8c310622225465b8111196a07542518069121618246618ccd23420a8c65d40c7804e00bca1681588183516c6648027005e0564994837100ca03c406d807b186212d40638ccf018232f40888cb5031a0b2c1c1838b06fe32e466092d9062207542ff861b0c123332063c0c7018232f2063c07b1862332425a8027005e056403280f101b603540698111031a0e2c1bf946b25b2111c3a28503007200ec03f40c180f60194195945f022501960638cc5028e0194292829f199501960a380c7198a01dc03280c11962077c0ec81e1198232cc66580991d3e50fa060c12d018e331403b8065018232e4182807b18620a5c013802f02b20dc40a887451e1a3bdc13b827d1976001c2ff809b1c6e3f340778cc719860c8c0f48cce82a3031c662807b186201940608cb9052e083404180851986125c8024147825a031c6628065018232e4182807b18620a5c10681471986010c25788b1085202541db414782a232ec04d812d018e331403b8065018232e4182807b18620a5c1068069005e10fc0a38f2b012a331c28f80ef0646333c0ab85ff0852079624b8ea282af031c6628095198e147c0608cb9209e25243018ccc828f031c6628147091a031c66280650a4e50fa0a8c12d018e331403280c119720c1403d8c31052e0834034809312663cac2ff87490106330c21f814722fa50fa0a3c07b186201940608cb9092e09ba041c043095e020a096c50f199601940608cb9060a083403d8c31052e04b40f28cc1018e331403b85110a16333c663809d1d3d04b6013802f26520562063c47900ca030465c830500f630c414b820d005e506406384a30a1a333c8c785ff025a32ec04d832301de01cc6588147112205420a3c1df02ae3302096c0c1197201ec6188065052e0c14286820d0946463c2ff9419199e11e406381470259055e0f082b282a301a47c84147818232e411480930a1a01ec61884a300ca0c1414b820d00d23e4403d8c31094601940608cb9060a0a5c106945d03be107a060c06529160302061c09300d2010414e82c5044e02043a2874d0f621f1486c8f6f06820f9434d88088183019419580c1287a3332060c06501821874a1f40c181823314032832b005e50c414483b322c9030631180c080cb01ec6188cbd02a2333406180651972188c2034065997a030c03b802f03e60194288850b199e331c18e809d01dd01960f98cbd018601dc0178065199e0c7489880ee80cb32f4032814719760c2c0ab807b186201a411c80931e563cdc8b7837103e6030c03b8027005e09d4663809d01de0c6c18b8cc084eb32f4032814719760c2c0ab807b186201a411c80930eca1f8c3144239997e32f481a889c83e7051c65d8229061601ec6188cbf02ae32f4061806901da1424292851f0a4e332c6638ccf03e6176c0f08cb083e7024c3b187b903e5051e03d8c31028e0a4c28a414782ae32f4061807700ca00bc65f82391f96051c28485250a3e149c65b8ccb198e333c112809523060c4c77c82811d7908e665f8157197a030c03b806502a2333403d8c3100d200bc65d80930616226c79b8ef904ea08e407785090a4a1d8c66582818bb645cc65842399976027445c8239198d09d665d809302ae01ec6188069063a0c6c6678cc1113a27e211cc61b199e19bc45e414787d232f2061c239198a01940178275198e051c65d809b1f963f0c65c82e100e632c403d8c3101861cdc18882808187074c0ef80c2828f3314032807b186209d46638fb1100a3be41f6814719720c2c8b782af0e6e107e1b894111961051e662806500f630c413a8cc71f621ffc405823902a233340178147110e333a1f6c275198e33141f68f5d19710fb6032807b18623ec43ff8f2504520c2c39b8f9f197e333c44e848106363e0a13accc50a1a01ec6188157047201a4013802f013a3f0c65c827505c232ec1a78f9f197e0c6c6678cc1113a4e1479b888306e20c5e1b98fd685c300bc8cd8fca84eb08e4017809d1f8632e4662806504ea333c18e80ef00e632c41578faf19750abe286807b1862055c0348cbf082e330444e837305474e1479b916e84eb143403d8c310946055c0328069062609d41498cb7197e109420b8cb5198207541f48cbb12b24e1479389ce8503513c660427580f630c40ab941684733314076823906961424076807b186201a4013802f058609d438e834f05c20bbc65d8cb70126089c1498cb9197e3a4c20b8cb5039a330407d81d505460c343b191c11eaa1ee414082af090909d6076831684730194662807b186208e481f8f9f0a46331c7d888070e9e08240208cb705de09d211cc509198a01ec618806502ae128c395891701da333c8148cb90472331c2908ccb094a32ec8bc8317869e09d62138cbe84731424662806500f6)) (q (ReplayFast.packedGroup 6 0x111c24642878e4a4242140c1c900b2071a13ec05f00b6072a13cc8290d8a178a13bc6ad1fd60f2213ac68b0d022fda137c059017107ce12781f306dd08e691590cb07e2049c88f83a4846b11c42a2420f8d8a3a0a106c3dd038d07ce8a085e68313017c02a818883d3163c85741e78e321c7421641bb8d0a2f9a0cdc3d3085d055ea0084af1949054616881459fe20da2096c67d2571033634985fa818f0f740cd83cf05ca0712062c7cb251901ee938807b15da21c441e844d253a2f9c342864b0bd603061278a4080f71bbc59992f71ce9019634a8ecc80771a5498d402f8daa1b441ce402d8a1e078c404402782064132009c05d268d003e08582df21fd00160078371005e32e40608cb1000a01940628eed196e52a4a51400f80f6003c0328113005e32e400280c1196201940668cc1002632eca548cb7045a00b2009c0cd198200bc65c8013018232c403d8c31001e01940788027046a031c6598f170076010465b82db04c10336032802f1972004c0608cb100f630c400280cf019603c418a8a03199e01f43a28d011cbd031e88380ab1d9100be65f80c1196201ec618800f00ca03c40178cb7008200141888cc1060a32f420b830b1976004c013834905ba031c06683711e2e32cc0e69106819b0ebc3818184818f01ec618806501e200bc65b8f950e8e1e6c0028305197a0c44660841706920b0c11280130082096c66693d51b8201ec618806501e200bc65b8f950e8a3c3400283111982033c06d8371070a0dec13d91bb088617fc3ef402f800a0c446608305197a105c18594688027001403d8c31002632e4182831106160a4c65e8cc1197632dc65f841728cd004e00280cf00f630c40098cc1060e32f418f815080270014067802e801f00140328111197a0c1c660830319760c2466783051972033c0608cb100f630c40078cc500261d14738828f0aa633242b38cca802701940888cbd001e3314002830719820c1465c8e991e21003e002830719820c0c65d8309199e0c1465c94291cf5001603280d5000a505403d800f02260192007c0c7000a143466280cd018232c403280f101b60364069807b18621444667850f0a16003c6658cc71972111465f94771982004c83740c7800a143466280cd018232c403280f101b60364069807b18620dc40078cb90a22142c6678cc7088a3c04009cd7b201a3332007c50d198a01ec618850f0a22332c667862f0731001600780051972004c017d429018232c403280f101b201ec6188287051a3bbc65b829d054232f466681110c4632d4662814510d1004e0078005197200bc00980c5997a019435a905f199d00be049809119760a646594005800a003c0608cb100ca03c403d8c3100d2302c60680c7197a00bc204812d0e8a1d2c3a680c50f2e1f1465a834103a64fec10286891012163404881ba825b001403280f100f630c403e8157000604b2062c419197d00be0638cbd000a003c0608cb100ca036403d8c31005e031409681d903c232cc66581570e8a3c340f38cc52832333c78a837108063bdc39741e7818232c40f08ccb001e1aec35a820f0f09055e03280c11962074c65a81e1199603c403d8c311ace02146619435096a33144288cc8825b031c65e8005018232c403280f101b601ec618806910123cac7898c450e8a3cdc003808504f2125c23d85ff09263312062c0c119620194078807b1862024c04880c5197632cc6f98f00818f001400780c119620194078807b1862044465a81d31e0232fc1b884170026024c048941e802703046588065022232d40e980f101b601ec618806910123c4c3a28043010a40040098cc2800b003c0608cb100ca03c406d80d901a601ec6188069052e35ec1498cbd199a32dc65f8111082e32d40e980c710123cac3a28f271ace04b46618009000a1cd4139885703ce3312063c0c1196201940888cb503a6024c0489421018d04b603280f101b601ec6188d6700fe330c25a80138946332483c8cc4801f0304658806501e2036c03d8c3100d233040ef800f197a04b465c837320de0a6c44a8ccd002632da096c0c1196201ec6188065001e32f40888cb5025a33047768cb72966054603d8c311dda32dc0208065080e030465881df01e201a41508f551dc2333411b8cbb0c424e143a48a06801f04b403d8c31001e0a7414b8157196e08b465c400f80ca03c403d8c31018232c466081df001e41bc65c400f825a01ec618800f008232dc11683be828f0364143400f818232c466081df00f630c4034806501e23c4c0968cc1018232c403280d90126000c0078cbb028e32dc117815702a21d1478681e9238e32e20f4c37304ed055e03280d900f630c414b82871971054603280f100f601f46184147825a03046588cc100f630c414e814719720dcc4544147a96204b6660812d197205440ab8cc3004e024c65d8235012a331c03280d5123e32dc0068371018232c40ef80f100f630c40a38cbd02923bfc853415782a200340018371018232c40ef806501e201ec61884af223a01fa0a8c0c11962077c03280f101b201ec618806910123cac3a28f27028e054465e8cc3010612c414e8ccd196e45ec8898cc50bfe0ed20a8c0c11962077c03d8c3100d2019407888090e8a036c06a80d3004e051c65e8113197e0df41c48151196e010414e8e991162331425b858882a3) (q (ReplayFast.packedGroup 6 0x2282171c37104ce1774171800519aa338c20b886c85c7143404782e71b02344c0e993f2829f01542a1808d01b2444c1168147117a17fc74b878f22da053c171875b1a5e33446a4817704ce33fc2f881b11a86405c83983b48eb701542a1808d01b2444c1168147117a053c17185ff22da099c2ee85f10d6a334c6b082e789ea012424c8437076a4ea422b42e38a863a5c0b4816b2605053e44e814f1ac606046a7414f8a863a5c3c7916d21d205740b4816b2632349c67b8e491b3206c468f40cf8a863a5c0678a0300aa023406c9113045a051c45e86171e120b9c17186ef22da245c1ae86d6819f3c2406580550a86023406c9113045a051c45e85ff06e21e3c0a7875b019e21ac6ce817704ce341c2f881171b2e105c0a4486b8a8645b402a808d045a051c16180d9222617fc435817502ee390a435c37104ce17c4435906d10da33d420bc4170ef521ae0028d2510d60ed23adc14f00aa150c04680d9222608b40a380cb0bfe0dc443f854d093e1d6a43fc14f00aa150c116814705860dc474b878f22da21fc02a8543011a08b406c9113028e22f430b86ef272921fe184831510fe35fc70a906d02ee34420a7c5431d2e053c18a8309140e2824874816b1c29282602a8543011a0364889822d028e22f430b86ef1d2e2822503c14f06120c5402a8543011a0364889822d028e22f416186170dde3a5c5038a09a72a3502503c309062a032c2a18e970f1e45b4874815d10fe35fc68885b3008a06c482d414f8a863a5c0a78d4d02d238420a7c307029e43a40b48e2a829f01542a1808d01b2444c1168147117a185c37793951abd033e06780cb06e215340a7877b100e127c2414a03940638841878df894070c0c1848e00939f15343adc75b029d268e0488f209333395c27a8cfa9327146c241496f87aa0f224b1c6e32429257e28584ef0a6a3d7c053495d8ad6151a481ce150a9a384a450c43712b918ae31585530a963922315ce4b0a9a39422a1c8a1045a18ac2a188ed045a015403891bd0512054c13380df21463fea2a1c62b114208b448191bd267a150c0ba895e8a8718ac48191bd045a4cf4450895f0302150a4afd3671ff5240e315890292bb01bc28d8f2892b319142a1462b811618ac450853e9267013422c4917a3b20bea481c8a1045a23b602a82670ba63fea468c1d3029122f61168a2304cd22e60e98f469157381c2a68d3e9153277419c8a1891430154116846904cd1d6e28d875a913b0b0c784489ba126099a44ac05504cd224600a845888e71b84239488f80b6099a444c58b12c5221e3888b6685630c34158441981b61062442c6b10d6a321a441c52309cd21ae839905490d3026c844486581223c8a1e1c1ef07863192396c72d1331179e2e4824f0bcd206e89c86f4902f39746ff866f1cb1051e0a3808c849b48dc4f9824b0499203e72389031bc120060b7817d0a811f9601f80fb00f91f8e04983031e551f7e7a682a88fbb46042a047db8a92152c6ac47cb95662ab43418bf48f8b09047a047c38cee3d0a2f3c6410bcd1ee62b78da68f6f15cc85f47b38c9e0b2a3d4c5731db91e9e36d86851add1e8e36d8ea88f430cf491f479d8dca41423cdc6d91b851e3e0868fe08c931b8432486f68f0f19748ce475981f21d623c2c3af030d1e0e33e8af88ec719fc9c8475f8d0a0b2a396c72d13451d66277850b0e751d369a48ac68e632d2c2c6899281eb03d405343bb87c20eea397c64b18911cb61f08990833b0d5c127819c8e572bac4bf81fb15991ba65c2867f17111ab68f68b7e8d5719f44e346a58dca2c8a350c311061a371a34dc6d30b5519c609494a68b7f460446885be8cdb15cc751848d0a4a1602322c139027e00e231fc1530c8914560e885148c671a24509423986c208e2008c103002118b60e9814e8c5313949e446278d064d62310c0932715183607e91f6803f00cc00f41b98b1a06e2304c297221917be2898dc48bb713aca4b45bb8a1a25722c4c2e51dad127604e849c8afb03cc8354567807a4b3a2a8c1a90af900c61d38c08803b00c400e453780e24dca295c3d926d9067633f92dc804b15bc7ad401f803e067200ec01d0049149e08490768a3b042468a451780be1f9228ac0f527a5140e18c9102896307648df441d80ba110427d84768827104c20e871e86470c8c845415782ae127ca00415782ae12ac25a8c9e82af055c72a44a5864a0a32243c6fb10e220f443986d923be496413c44858ae642aa223c4471d9910062ba8400888f1a548ba44298b1a20a2213c31304fd107e26c8fcd09ad106606b85a2882f201c1da4407850608fa1f6c21707d315b47a843bfa05a15021dbc45d0a7d0ece09e818c874b419437b43998ba63d3a1c5c695212d0e161f083bb0352478a1bfc68925910df64af864713510966815844d0c7e21c439c886e82632ff434c8bfe81ef0a44112806d059a011c04787a101ee1d4c3cd872d1fda226412c83590b1e1a1c0988ea686f702842c78e7f05b10dce04987b2868f3b84146832507910d0632386e8863f48d48614317849e48d4899430b8b1a25ba170c5ef0ccd0b7637282d18db23d4a165c24f055d0b1602484550eb20292157c6dd10ca1c5c42087cf055d0ace3468255107a1f24157d3b10bc90a8e01786348543157c29b429f8a1a21a214dc1d303fd0a661ab85ba851f) (ReplayFast.packedGroup 6 0x150c26943fb9fba0e721fcc3f907f603ba5c7c0b30a0d28e63298a38971b150429f845f0c892d0e2d181f10b0d223e17b888f05f52d069c485409567145c2a24a5d83ee03ba1d9c217076528663258a18944f14a418e80ee94431c44920437b8d1e0dea0cdc3f1033515ae22e864485471bbc18d831d05450d861b09036876f15ac1db856b14423c740a088a494433c742a2846b08ca117400f80389433195c5244a138e1e2fda504c58d15a9281e5d1858b1725072605a81c894072ecc4d3cbad15b21a149c88a28934b2c3c2c58b1293332d0c2c58b40930f2d1c1f08b189097163416842598b921b8436c82589077113409792068ceb20ec425867492b3261c2c68b1292a308d401c494d929a163c2c68b8c929b269c2c589a4928f1a1433e8ba892831a1c3428b8e927f1ad464b43178b920c5a495d261244d249e916913f048204bc488491f889a24763668c32922b2b4c56a4911a19248c411048ff95aa162c56848fb8e5e3a0457c40bd87ba02f2479cfe905ed23be2b78dba90d31b8c16845e7a282179a00dc01b10d123b600d89588a2f006c28b45038036140a322c01b0c8918fe00d863e8bb3006c2ec40138036004a473c01b123d239600d92b291bf006c99748db8036428a45fc01b258522de00d8c78915b006c99948a780364d1a1f9c01b07e5229600d931c8f4b006c992436380360d8a3cec01b22291d7e00d8fca8e83006c8814639803641f2307c01b1d3d03be00d80ee8073006c01c459183f631aa1adc1fb1275081e34791d08403193c3af41ad86b60eec1f087411daa103c08f81ad03261df42c840bd8d2a02d417e40738e1e2ec202cc0bd22ba01642a240678cd217da015cc6b25ae18ca00dc02b00360eb4015863900cd01c62e8860e8057019c01580710c76081c039801b074e22b445287a5114e08041aa812f20a101c601588bf00e223fc45640718036019c0389167074e22b409788a5114e1b941aa879d116e192c82848d98c964e62460ce351bba182c7214207917e00ae103802b1239190e33e92b48057081c48a82070dc6019c00d80731e920e9c097802b11b223bc1aa865720a1081e033801b0e4a087c7ed4201803615e48b340bf840e02fc10046398af601c2039c56f00e3006c0398071043e062a201c6990c6503961eb8c4680eb190c03a40e38d263a2206ace531bd61814727407787c24d44739401b918201dc488833d0cae006c4a38075129901de07184030756254203ac6e111cd006e90884030dde006c32e91948037038c20180770756244400d893f116e195c19e873d0dc6249a00dc91111820cf446080e3080601dc1d5891100362394127840d0fce00a641e87c9276244ca00dc07500e2039406a834f0052006c13388c116f618ec48888c100ee1a149c892fb11b501de4608911067a01d420186ef00ee01cc1ef93a30daa18e434b921126f6197431d80e3075623cc47288df11b61a1447648f3880601dc03983df0052006c908937b0cba099c07280d5069e019c2bc8941049e36c469a8d1b1b6523b637183a48807100c90848e78cfa1a641d2462b8c5635723cec07700e213562b984d48807100c07183af25f2019a34dc3550f39100e071817f82e205fc2a0422187ba02d434a82fe81c7100c90880e301aa01cc03885730d36062c09e8220880724ac47389990dc601c403992110af2062c0fc869b025e01d4201839b0dc601dc03884d109ae1ea422684690c76414437b86cb06aa21c447988fb107a411a201c911242223b407280e300ea01cc1ef84050806103c91987e90a7e21cc2348a4d0ded26664768950922f075c0ff48ff8ad6019a476c8ed2702491c98948f78dd61c22476c0e501aa0d3c48880e300ea01cc20288ff11820cf48a848bd8aa635aa450c29d18ed22763158d5a90ff1b6c8f9486ba0c2491486a48598dae0f1c8a647a58dc61b9447b469b80e2343a190c3210d351d6e29985311681100637684008e6b0d0442c86bc8c2f04340be93e70a8d155e2b887d2882f175c11685f6871b497452e42e38cde38220a7c0f9020a337a0a3ccf10362363a06ec0dd0c96288206ed1a71442193c51340cf887e12fc3d2404980aa08b42a1808d01b2036c889804901ba4014476404980aa150c046804901b63ef2024c22d00aa150c0a3808d01b2444c45e949d0092156c29f404985c601240ba81771c690126171854322da012467b818119d90126171814f019e01542a1808d01b2444c1168147117a185c377837101e21e3c04780491a0a366c08b85110e6a077c1c68d9280930b8c0a7806b00aa150c8b6822d028e023406c9113117a5274067837101e2074c20b8d2b1a42144427a8049113a1cea20bc1d3011e045c2ab87350a222662171c0550a8608b40a3808d01b2444c45e949d029e033c02a8543011a0364889822d028e17fc0788e970f1e45b417184170eb60ed44018eaf10d605d40bb8cee90d70dc4002886d0d6a335a3adc4170a8645b4679818119d5105e116854300aa051c3c7808d01e2036488985ff019e053c28688bd0c2e1bbc1b8808f082e1d6c0bb818110d6340c08b873503be36441c6c38d0dad21ae28681d30e6a045c68c475b8a1a0dc46ca81d30e6a045c69181751c5d105e1da82e70ffe17743a98fe305864152171c05505c605dc7128d8319ca386c0e9808f0932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2de437a88710f921c3c36c913f025e22044cf89a18cfa20e248fc2170f0a08645bc89a7123e14cc565491f8e1e247c5be89a116d319f44e84785842e1e12506c70f0ca11e1610c87a90dca1c3c4cf86518cfa0b422bcca0d0e3623ba10bd3550ca1071e10b85790f0a43540e3871b0b8929ee34891570bf9283610b813d0ade12140e3854721aa11d495793568d5b40643b346518ca2224c5bc46519126194409e86ad16da22042978b728d5b04f444085330d59243e99b85828d5b1c3c5b5935f16d1194610c86e50dea21c442687c9107a224c3998b6d16fa1ab42e59161233e1944226824116e6141453d4733912614cc4d3453b8e1e311221dc5410a7e04bc22691e486f3243c732879a848b44fc56640198dca1bdc43887c9227e49cc025886f0fa20d541bc884d0e1e1b642e590b321ea0914506886727760c6421d8733003214ec3fd856108a929e633e82dc941b012c37b8871109a1c3c36c85cb216643d41228867023a10ec7ea90ec80ef48b410c807706ea4a3453c407793b601dc5064a458d0a2912664c24f2459299e37d88730e1e1b6453392b5131a33244fd89d112b533262e5867f049e09aa663c1b3227d3316097888086eb1b94916873d05220dd2661c0370515330617e920d05fd32fe2d8893a997b050409d88da807737c4453803a99772b543288adc93a3163495a49bb93a24fac1258a5892db086436c89bb107226344b6939914cd32e6551852d15252cde9178b36996f25f416e48979d9a225c5534a7b959648bc53d4cb5843226b48d682dc95bf25fc9e58ade996725f441c44ed89da457a341c6830d0229a264ec241089a1412535c58b05b9299e4b98429158124760d98c6a8bbf34cc22685df123919c62b7930686331b749e542a386320a8a1d9c56f0765083e35f820e88e719f42394461820629aa1e0c10314cd0a7e07d829e806b44c42b5401f806a007a1b2c5d508c10c861e08320867f0e3c33842798e1e449a0edc6db04f1030e18180c28323076c0c840c786ca031a107c713041d0c16182833e82030404a30402783ae009a2a7c31129110a4e149854e96bf1c649e14a6b8a1a3272533c1d72719241e958890691cb1c4489d43cd879a239245fd2b1117d01c637380708e7320f436c93990b9645845358a67089a1b8c39c4b259636162c5924b3780ee2d7a2e6c6850cfa2cda282c0bd25fe1412227c44f0b9a178a53cc3e114f1247e37d88710f9220f438785cb123e4582652cea309fd327e05980610a0d2fd69cd84e701d643045fa4b239646163c4c84b59987e14cc5ac496d92da16345364c47963e162c5964c4592c60b4250cd2850fb2163c5de490f8db220a4168883f0d821b8c37285e3164d16d648781f90b6a164c850421984322862581c7110e1e2c0a4cbc9970b1a2d624dac9b50b1e2ed2539cbc70b1e270a4f5d35b13d5082e06b820a943b1c6438d82f686a30bb41a8412183160484a534219a7060862502c7a9135927d637293bc931b2cb42c6898c93cb4ef45fb4121831a04840c549d39e8248b458049bd8e221c3c506498fa576236a44bc89716b926264c48681131d262e54b858b154d25865ae858b16a122264c5858d0b1e2c722d0c889145616344b04211842216824ddc9bb14de19fc53949bb8d061a3459b49a580be00e24c5c9890b16262a3ecd28513790fee2c789ba843308641fd46f987ba4cc232bc46f1409105e20b82f6843344c432a8219188a1a4c31d935d0ba6493c9b485c3048227944fa8d330cae287210cc7d90caa08640448ca50c76269c9c78ecd1966266447f89a525ee1b9437c8d3310e221ec3eb87ef16e201dc546421984321f669aa8ca48433195431d89a7271e08646528ecd1332327c47f83550dca0f6c044813d042a071c0e689d3031e43548b683bd030a42743ec42198caa311c0398cb30e4a327c3728ca524d2156c10c4cb3993e1b9432a8c4700e6195c50e9268994b18ec32a89a7271e31dc6524cb1825e3d22652c655193e2a3432a8ad90caa01cc36c8c470e2e1f3c9468a28993f19544fa4c79a7361502542cc79150a1a045454c798d061a3c5c94c779356163c5cb4a919522162c54f4b4d96b2162c5a649f5811227d2623c67d0d122a2a622c6f301b930fe1568ece8bdb17b436b4c0d8e221c3c53c446188c24f32144d11f05112ace02d805f039928962318c0c940b18ec34888810bfa04ec55949d38caa195c4e98a25055a2812044ca1901124e0c1fd4c3181da125243ac70f14a517e606c907685130a2418c82f687f7195443a4089943230c4234863b011215cc26c40898c76174c2fc86ef2262022402491930c6a122c2448f3b0f4a0fea269c4d30bf130c650c85d3226218ec61886930bea4da46064c3388c6237a618cc310c7628642e986ef1dd24a5c141924904c130c650c863b21b6118c50c863b21b644c4606c5d308ea237a2e1c6451e9116862d085c2956718ec9b491310bea1b445594a1f88d24a7a0aac3a707ee05541cd4a1d943a157c50f4417a4460bea1cfc6d50da20e8420b839e9817175c3224417882e4cf22b5c5730a8215ac29f48618d162182604c3db24792fd62c1852127350a060ad839a8417082c1ed8199050202ec8aa4bab8306061c2a2857327cd2e765ce8ba2975325c4922495792ae16341c64b9995c6150e2c58aec89a7) (ReplayFast.packedGroup 6 0x6457c835504321b94828812f1e920b3c00c838515f21b9410c86f710e21f2443d87ef10de1f443eb807714fe4a3450b42cf80320e1457c86e504320d54828812f0b223b34167888114310b3e00c83850b222be437282190dee0d54828812f10e21f249168ecd0d721db4242868f059e220410c8a8f1eb226c2242c881090a32e4542476d80322be41aa82190dca0e14828812f0b221bdc43887c9245a220476686b905ba1db43c5934d090a243c039818f138e1ed42978bbc8f6b3d6416681b88edb2a8c4408a93090a245235ccb7f11022dd4242852d16dd1646372821900322be41aa9051025e3d2400c83850d722be43da835504321b94828812f0dee21ec3f7876d1d9a1f644e08aab0b222f923ecc21927322a8c3db853315151ed637282190dee21c43e487d710de1f4443d87ef00ed1db600c838515f21ae4912876d1d9a1ed23b6d225043249cc37286f710f61fbc43887d70f922cdc10c8aa31526303453546b980321ae45c1472b8dee076e4388873107a076a35cc019070a29fc10c939915f116d604d809722590e16395801915f20e141aa86e5090f08646629050870b00642da872b0eda1b9410c8af906aa414409787b70fb23d2457c83550dca086437b88710fae4144379848714062f4c1c2853316b5121e372821915f20d54828891d090e1a1435c8be4923b04bc979821903662dac84f448784320b740398bd3090e14cc5f244878432121a3ecc2190dca1bdc43887c9138233244b3476d95f22e0c37282190dee21c43e48cc9142d1cae39587d90eda00642da86e504321a1c4d88bbd0d731ae47ac47d98432006457c86e50dee21c43e4913f025e1f64242891d177a14cc5c9491d8432006457c86e50dee21c43e4913f025e1f6424285b5138e163c16e8beb122b14b403947d98b6a00648d687b58dca086437b88710f922be489f812f107a21cc3ec89b1177a2f142c687b48fb324542c787d8922b1b9410c86f710e21f2457c913f025e20f416e86c50a8a150422685730bc62eb42968be48f6b238c0ed476d8e5600645ba853116fd1cae00c86e50e562be22dac0190dca08643b686f710e221ec3e487ef0b6a249c57c45b5a6aa096c00c8bcd00322be409e86e50f6a09d449785b48f6b162c5f545b584321bdc43c883724424d3c2da8bea8edb00643b6935516fd1db600c853116ea006496d853316dd084e37b8871109a20f433940ab842602aa339c5cb21ea32748cf41ada16619cc840830f0f69006600c81ad0eda225e2ad8da68edb1db40d680190dca086444b855b0dee21c436c85790fa624549e5897b0ac225da48acadb0ac22b4244bc2190e1e225c48a8a1f12fa29e244bc56324b51db610c81ad0dca0f8637b88710f9230ec89f43778de619a210bcc8f192e19bc63d41ad803208640d682170ade15e46d386e50dee21c436c898327962b8a10bc1ad00321b9410b837707c24ef43d48a090bbf14cc57643e186ee0eee09e888086ef1c3c10c867d196e1b9410c86f710e21f5c09e934d121e063c0cf83bb158d0dd6334935c835b1b9410c86f710e21f2489f812f1e9206b20e3c52f136506b600c81ad13ea1b9410c86f710e21f2489f812f110249320d6c6e5042e086437b88710f9244fc09780191102177437981a7035a27d41ba81c71d9a1a4c3938e8886eb085c37282190dee21c43e4913f025e22042ee81a7035a27d438a8a1f0fae1c3c12d8ecd06ea474444b43758eb62d2a12dc3dd0d261bcc393871e838f2d242c58b52835b49cc37286f710e21f2489f804b06aa21bc3e887d7187e0f841dd8ecf06ea0ddc08f822704b61db409b40198dca086437b88710db206b400c81c70bbe247456f8ae70ac21ea44d3472b84321caa2efc219035a156c372891e838f156c37286f3027a071c2a389a7089a158487a8bd88033086497b80190f522b2a0d6c5df035a2bd448ec2190f0b1b94395c6f710e21f24658913e8bbf06b42b786e50432247a214c67f133d06b6372821704321bdc43d87ef0e1e06b493b82dd0852177c3c28a5f0e5631aa3c2ca05134e1b9437b887b0fde21c43e4913f0a6626e448e8a9e8bbf10a43878217035a49dc10c82dd1d9a2a4496d89a716b214cc54f4429835a08644ab82190f0906b637282190dee21cc38786d90bbe06b45788aeb0e6610a44bf41ad8dca085c10c86f710e21f2489f812f0bbe1c3c5a68cb50f6e269c33e86e50dee21c43e4913f025e4bcc274887b0fde1f5c9108533137206cc0d6916b132e2dae1ef823507992d3637286f710e21f2443d87ef0e1e249c33e924b2441177e37286f710e21f2438786f324c644dc22685df04822d341d791f512fa1a543d485450a7e455c4d38177095e32525a6c6e5226e090433f870f0dee21c43e492630bbe11342e5884d107a141494f89a70a6632ea4abc70f0dca19fc89b895705b92826504897695971b942ad891f15962e6c5e84acb8ac22eb200cc6e50dee21c45a6801912fa2b2a5a6c6d9230a2b7c18c8bbb0abe2ed2565c70f0cfe0b72548cb4d187e2a423c2c6e524c609162269270842f09143c2821704321b9437b88710db21f247a48acb025e4f2c89f8974959715bc7a48da7025e44fc5644245848a1e124cfc5cb25ea178a122c2190ade32c437286f710e21f24122891fa5ea43d23c2c785042e086448f8acf0dca)) (q (ReplayFast.packedGroup 6 0xde422486f300ee19a437c8719241e17dc1cf86d50da211d409e815322a6255a37cc44907b60de43ba444980ee1bcc37c84138d260f6417b84490d260f6420982fe8f1714bc5e446f9804a1bcc941837900ee0864033924d0b0917e6542896c8827104c36885cd8cd2493a2c2d34f24ce423a033c3d307e249ac0f386d100cd1126334920f26ba17e21cfc39f0bed104e349823907a64d2c1ae895700ba483a1f0c56117a90de61d38076838f071c4d54213898e171203bc21306f201dc2bc85850a8611a42e6878a840f1a4c1ed83e080ef084c1bc898f1d9a08641038a1f1d9a2c0c03b8b1124e21bec95a83e510e2063c3eb841315fa162c57f44138826162c59093a114d1104e59893a114d9081e55e8ab914ae2b0455f8711040d0f8674493e10a86118c23a82ad056e0bdc20988be855b0d8c45280390a7a1be2109c2ad06f2007c10983dd22924f844c78449015e033423483e1269e086437286f710e21b6446b88392536162c5184449833e11241f280cc855b0de44c783e104324a0c76686e5137a1bdc16888710f920ab42a2812f227e27aa156c6e525063b344de82d10dee21c43eb83e5031e27cc4b0908d14a60ab44ef4543819a14ae65e854487c3150c372821907c244c41bc8485003e236c4c78543043214ac0668469253614c42998b968a574a0c4c48ecd181a1b944c59134815f1a4c2eb88db015e14aa4c2c4691309150e10c86e5131e2b8c2a1898c931f15e41bc498d941a2be203bc67d00ed06e60dc8af886f34e0c1bc49858cba436a476c57311d914b69e58af886f325ec1678b1104321b9437b88710f920b3c2ad925313090b3e4bd83790a5a0b3c58e452d86f225ec4c2852d131e14cc4c6498f8a6619f45c9452d8dca0de44bd8bbd249a4ef21bcc21912f6263c2968378931f1a1c4c2897b0a5e2636039894d2515261695e89848a5b1a1c296896c930b25ec4c28adc93131b9476f928c930b14bc95e8ad492ff474c95a497b804a0062276cad90a5e2b8a1fdc4ed07f525de36c88390e1e2f324b9c9730ac62b4a4b9cae50ac22b524b6c073129a4ad24b3c2b7111117e629585f90581247e54b8b771792100c5e64731932a1cc2454c91f1151256633e8a4492af236c36b49278136025c06980df279d247e19e891e85a70b4c97692c68ceb19d48cf435180b60d4248fc3371501217e36c885e923b1a2434289d68497092c41b491b866e0e9248ac0eb034923de33e91d691eb2f845d948f1a616107a471c6db1e710826020820891ab482c9b1858287931b0441b41ef879210141e481ef079d228699091b2912f180c3008de491134f0417b4739977e1ce2442c7210e1121e664d84a31c9120de36d921885030a0421547d98d322fca3e8d2b70b05085e10b915a8f171e2c58747b58142286a25bc7b5096612da3dac4b7095612d465144b7896e12b42578cac8e732e542988ba48ca3194439c478b8a622c4a35cc6b918e51db639188f68c0b1db430186051c751db66ec86011bc5008e01184908e7338d42518c908d73128c6ec44b79cb612dc65042e385c639b463682971b650b8e6e788a11b490b266d08cdb0592371a10bc2e3052e085a171cdf705c6384230fc121085d0a3e30f828e8d5b0b6c9654005807e00f4002468381f60812340c885195d190e99386428b23164448d4651896a127c6464643992a128c71c45cd8a5e14cc58e459191aa439229dcc6318ba3182242c475214910ee9ec846f131d0f9648784410b0d0ee686e85d911bd0e16371855f211d01de3438b208033006403b8b3c83b7238c0ed4213a6aa01dc00c821316422cc496d8533162d084e00c80770a622cc203bc213003201dc2bc856f1b4e2c8c10c89631419084e10980191671070e0e185c48427258c10c8077026715bc48f4077842601dc44b8213026601dc10c801908de0eec135824107720e1456043b98b1a25cc1c2c67710a509ae9ec88811e9e04e409f88da842704cc03b8019043209ac10980190e1e086437d887110de21cc4b68ecd034e04f41c287d70f9210ec5618a6f1602485c9d08c07055a04641dc813707ca1ab221dc83d11c645821c2cb0b0e722aea109c13300ee006410c821304d7156c1358385131a10ec56043858ac609ac3d4895884d74b6c58842138e2a299c13586fb10f61fbc43887c90e2a04f41c289110426090456190ad13a50e16371813d122247545938241189109ae37d8871109a20f438a8b09161616342e5826b22c232744c241bd866e189a099c01900ee04cc3878219037a2c4423392c10ca10cee2378df082670064387821902660cec596867f25520b4219dc55f0a7619fc593413380321c3c10c85cd256901de00c80770266222450f833b163a0de62978b128677162c167c533161d06f610c81b98e1e190a099c21900321c3c0998683188904ce10c8019026606e458e855f163506e63878681188904ce1618219003201dc167870f256a1bec340898910e221e443d8b07163a23d44788abd0f1620dc3f781fb26de3b4420885930a1e27dc0f18307067600b43a881bd02661cec0dc818f0b0506f637d88710f16214c44c81bc859f1c3c50f8b110c8501de00c821900ee222409e8b250dc615042a2855b089a498c6234077803201dc38782190db220a443986f7256a47542ad837880ef19fc3408b1e8033) (ReplayFast.packedGroup 6 0x118c29f472f827a11bc9a0472ba0461be671b85808baf1bb42fd436586ca175c9b846a58ba209e21b2c3650c8a2202340c26b003919de3718ae68ca7492494846438d12448496a42c18a7e2d0423187a5058118a652686651b69185e1a480dd0cd636d2308c6db10c117ee3908e768bf3093c90d45d595f2093c57c825513b510ce38c871d0865050698088a508e205042a3419b86ba0fc49db819a8b9b445c44445c591ea2ff22decbed0b162f3a281c5030b7a487c2dfcf1d0c8916f6281823507730d741dc45858bba26ea2a1d16d0a0d02ae09e80aa8a0718a478e864512a112161f891c2884b00641fdc64b07f5104e781842e87f704cc20993c507f61c94477813287f704cc1fd8871107a1094122916087f71bec37b86e507f5104e13a82410826121428186850d4a3a0a281c68b12c63a0a242c6c10d963cba209c4130ab609d412081330d0a475437b8871107a49e42f5441384ea09049d68412889300dc8f5441384ea090420986fa87f72ccc2af8b2a84971a3412543e599ba182c67c41db9c9a182c6f441338032192c0ed870f0cfe04cc1fd84490dca2ccc4c8858d07c9112609981db07f6172c33f870f21ea113437b88710f921b6c36688670a7e0d542ad8b3313a226421fdc13303b619fc3878aed130647544254133857a3dec1fd81db23aa04ca1e5c44d0471076e15e84250d2a2be44e39281167a0f2c1438beb0d0a32ac2c6812f03b50f2e9408b651d6e2fac37b858d079510962ee8af924ee4e649c889da87f70fec91b927287f74e6453b42bd8bba192c15e827504824eb215ec2bd07f60af455e86e504ea090437b841390e220f48cf8af887f7194c4f342bd84ea0904345872f218e1a2c13a824107f60af2203c69d0c2100d678e803487f7163c4c143e587c20e7c41d92b487c31b6439586c10d7e44ba1e5c7a710e10f26831907709a1076e4b181db0ded0e7e3cd86bf0d8e4142108c72504210e26092889a870b07644d1437982de185a1bac1230b7d0d3619b837a84eb08641a6801d06f20dd413a8a310ec62f3213ac275070a14c45204385849e0e142e58e830dc614c45ea43858a622faa1bacbc714262f9c925827506e90de69aa8379069a1a149c88a3110ea25a42c7879b18764ad21bcc01d14924d5400e8bc704ea284c53991fd22690dd61c28bd8869b2b8c1a6853115d90d3600e8af513e62b8c57c91e90ca643d42268453228a2b621a2c3cb0b450af610783c905a108e62b7853e829f2ea486540cd8a622b8a03bc98301422b8a017c1750a8d007603b801d005e174c06691e1029d00be00e8985003a01dc017855b038f44c4512853e805f086401781c70a8a14fc9388bf5273605dc2b781790bf211142c841c780ee00742e98475029f118c061d13111bd00be03b801d003f0d74849401d803a287c0e3401d8de600bc0e383450e4e038c89886f3068a00bc10c81c700ee007409e934d09221a8c00f8485121e151401c88db0f4a066436b823901da036c15e88d522320d3411f8669011a0e243408e290c8636fc6fe8e0f1c8e053c061401d803a3b321a2d355038d007600e854308ea118c1ba82ac868703e44af42c18dae302c2a041c7838e156c16087d304150b0684a81c7068600bc10c92670dee21dc39f855b068a14fc106891f0d260b021a2d2670dee21dc42488710db24c2438793cb05a231dc4db807113890d0e84a86870cfa2edc2b08b92838f086437d88710686071c1a28379249a25da1bcc469005e19ec94185fb124e175c2ea88ec868b071c234834304321bec438884d0d0e0d1438783fb25690d1657c8a190cee477a1a1d095038f086437d88771092071c5e68bb9179201c45cb41c784321bec43886d91e964f2c0e342c187aa11d423183e511120f141e6423d97a62e72103c6450a8905560d183e4815f1c3c5ef40678e221c3c5aa40318cfa1a1c5db402fa70605542ad80770de600c401783db00ce1a4c907820708ea118c11e809705be229401980ae805f00c403b86f300ce1a4c1ec8345241e41dc160823d27ba19a41f8924f074e00ba106cc790a8214fc2208bf480cf055410580310e4a05542ad807722463efc2de85c50a06106c212839b02b61502018c1550ab601dc0338343040e00c409e8215213608321a1c1550ab601dc1d3813d042a3024028818c80cf01dc37980670d260f6417b82ff0826467404d85d3117e5012105d2a307c22e9a033c07702aa00c437980670ab614fc84d83e480cf0e9c1ae909300cd05560aa80770de60de410540af815e00e492784070cd108f6349834305fa0b04334823c86f31a4c907846308ea081c00f9131015e237c2e6420b82aa00941bc8fbf041608e609e934d0df105561bc807702aa174c11c8345019a41dc160c69307b20bf404d85d3019a1bbc8f0839e847301dc224815586f201dc37981550d260f641a28343241e19a483b8475249e4d7417e86d10582026c11c88da82ab01dc1bc802504324a0c926858521964aac4b8803702aa3efc37cc5a309ce16021cfc46311ad0de637c83db0de60de41cf920f0e321dd21cfc077073e1be409e91531449235e3d286d68df301dc1cf85d30df21a4c1ec82ff019a451c45fc05d18651be603b839f08930864224934f004a4a0c92692b4880f0d7c20344498dde0d741f890cb245625c443593a2873f))) (q (q (ReplayFast.packedGroup 6 0x4246bc81d7021637240838c7304ee371c18180cf0e6d09de6ed810b020e31cc06c827704120b94845420998e646641048da084ef1d143fe80cf1f61020e0858dc90a1e12b407880830e8a1d3c3fe881904ee14d435a843509d2220c6f14083821235e40eb810b1b9201bc28784ad01e2020c29a86bb0d6a13a46f08de3077a371c3f182e91e4e09da1ded1692362186436b42e9821235e40838c73095a002431842778216372435a8de3020e31cc42b80cf8bfe3d9a041c1091af2041c63984ad01e220547938835021637240838c7301b60c241818de31b8e020c27391c9006e10d41748bf110ae17fc13b4083821637241818dc70612378c083808318e502066ef8081019e376c1de8cdb021620c46e44083815a13ec1918dd72332020a1decddf0102033c6ed84ad0cea1d543a488311b92043c1de46759bbe02040678ddb088a034c33a8c73021e04346e48d7906120c0c6f18dc7110613a444c8c3d1b4234349c3822f134919d6065829d8a1e0a743a2859b9056166a306c1ab1ad90a76256857c819f143c2568865102a204c3a487f71016033c6e4810b021e0ef466d40cf895a0c241818de3053a336c7638dd70192176c0678c728bb718242b3429d895a041c639829d0c1a378214ecde3095a18ec0648dd7008613ac04184390bb6115c14e867490cb12b4078853509de13ac66d8dd7021637241848a0c8103377c0408cdb020e042c0848c731b92219435a86bb1062378c6f08ddb01921f6c6eb486598e635e425680f1106b01a440a88110e92009c001807e90631ad435d8de310623782040cddf0a1e12b407880db011e020469c806b03c220243b28811106a14d427a8dd70b32152c053d0791bb902060478ddf0a1e12b407880db01b2034c4f58d79021a52646398dc900d200f40408865005a35b46ea80a71f7213d46eb86b5141b1aec6f180c91bc1029e0938c73007a372425680f10c1215f43a38753014e1ad45064081807a12b407887451022020429a86b50c12283627a8de30192375a501cc73007a01a46e4808f0a1e12b407880d909de0d0c29a8fb905860b1c40891991b8e219401690fb1ada0f146ea49eb811e377c28784ad01b227ac0138069000231cc0878dc91406376c1a18a0585860b341638da12116371a501c06918e6022c75149eb895a03c43a288110a6a13d42778dd71bb63a8c25f906b18e512b606d8497095a3774255849f1bae40146ec49d38f8e376a256c0db13a627ac6f084ad140527ae4e984971116274c06d8de313d6280e83c8dd693eb06c47838fc693d712bc639810f13b71ad46e449d3892e03c435c8dd9021e041c086806f0a1a12642508dc919b635e46eb8de1011e08843a983d11bc60c244e843d1821e3724037850d021a35e40838cdb011e08843a881011baa0f442288dde93a31d740e989c582d634e21e8c10d1af2075c1e8422180ae27042778ddb0882088416949c1987a05dc68643d180ae041c66d808f021a35e40878dc90a1a01bc07889c11bb611040bb816b1a1a34e40d8811704421d543a887571e3604043cb886d1a1637540fe837107a2377a110c221195217c46d049c18a1a01bc0838cdb09de023c0868d79021e372407889c11b42011c44c82cd0ea21d5c39d81010f2e37542288ddf0b5a0ccc10249c18be215d433549bd84ca371a4ddc4511ba91f1e0d5857f1ad9189e7b8889905860b1c6d083cf8646371a1dec57d18e5029e05380a5058e069c8838dc685a714f4686422188ee14f42748c3d1a1903f63c880fd0b660cf410240e587ae0d740cf80e5079e0f7c15582d28397189c89e87bc8393072c1559208831f3d0c3e38f3106ae0f7405e822105560cac1de90cd031e07e40e4486384c60d246da4335848e0cd438a885b10c61eec3e487ef05b24a641b78f6d06b210824dcc7e725e109e633e82789367447c922489d81f63fe243cc67d0d0e2e4a41dc879096a20ea315c62b113926c687c8e3d068633c24d3c0932075268e94989a315e649b453149a3948e2bcc556499f8dd64a824cbc71724760b424cac6eb0ccd066e37687230752066c76c42898dd60a224c6c5d30cb61bac94b91c701da0c9c24690149313191c19b8273273e4a324afc33512bd25de19b895e92db0864939495f848e189c7f8932a92af370481949518a92154c6b4491f894600120a9c153123d252e5cb8531174d247e50a833714f923d60868e9491df2b647a08b4691db097c12e803891cf045c6534005800a01fa03bc07714c9236e6f6854b1a75235e36b8ea50256239a148c0fb010903de11280f705224eaa2c2c58527d62b341238a7c85fb1c6c38c83491eca1d7c17e43b9a6960ee246accb11d4d22fe34891e68bcf179c63a46c98dba1b2244dc25506ae17a2422c341108a44fa445c61b2201221612088679e9e0072430c2410732007222dc4f308b51f6e28584eb1115146612887fd0aa614646348d0a8c571f6c31542ef85de0d2241dc49f19310b4e19a82d28fa703b47da47a78dda22123cdd0051c6917f623785fc8eeb361c1b747078a523f7a04dc09b235e252a144c65b0e0d054e19e833913ad02ae334935d05121a4c9b480390272054c10a80ab1755121629f84630c890a26334935d07b21a4c12f920f0bee0a2402e86d1090a330223ac69304be11d490745cd9d4a17323b1c56f0b86) (ReplayFast.packedGroup 6 0x31cc0838cdb0002377400384c910a2043c6e480030daa1b4c25680f101ae0364023833f078634e46b68f970442378431b837c808f37246bc8dd50856266a003c1b105a500060098c73020e336c0878dc90006017c6bc80d3095a03c406b85b3008e069c0d587c71ada376c0418c650a160d0c1d883c70002001c7358dc6808f004c639810719b6000c02f8d7901a63d1c3cc881901fa011c21f84411bb2376c277846081fb017c6bc800301a63d1c3c987530b66004c639810719b6043c6e480f120b602940cb84ef0882376a069c1d503a6375419f8d38808f041c66d80030da6034c02380451b42343409285368027017c03c80fd0026062a089c54d053d004e02f8d7901fa34e40e9807900d2000c07888511bb21434089810b00ba37240b087490fc6371c11d8129012a02446ed8d6d0256004a094c00300f2017c6bc88511bb2044c0858dc900d203f469c81d30a1a03c402e81610e921f8c6e38129064237520b0c07900060824040823121c104a603c805f1af221446ec81130216372428680fd1a72074c034840b02021e4414e868281fb01e4034805f1af2000c25680f101ae0cfc09481591baa0d7c07e8d0d031a00fc428807f1bb21d1428681130216004c6e48ddb012a040207ec00301ae04a40ac835f06ba0cfc6ea805f1af205848b88ddd1bb6025428580fd034e31e207ec1d5203e3d1c07e87951b92033c0858cda80bf017c6eb80d301b603643a08dc901ae18e466d810d18e6099427484ef1926376a0cbc00301b2034c16182cd058e36846e3823100c60d8c15c405f81a6036c06c87411b92035c31c8cdb021a31cc00186d3095a03c427a81971ada41147b881af05860b346868da1024a017c28b8269086a177447c419781ae036406d863919b613d406987411b92043463984ad1ee2020e00186d50da6036416182c7010506567638dda810721646e3408198e612b42be829119b6042c637402798e600f46e4808f000612b407888b10c12466411890e2800707f466d810b1b9209dc0418dd90a1a07f466d80811bba065463981091af2042c6e48027095a065c3188291000626ec07ec06903aa040407e419783fa336c0408ddd021235e42d9810b1b92009c078874b0f2e11440cb8dd48107080c6eb81fd19b6042c6e480db087e123425e8082840702046ee819518e607f466d81091af216cc0858dc9004e113414793a50e9e206435a87db1bc6376c2228ea3204a186c26c41fd8406034c06d802701b207f46bc87411b92065463984ad140a3dc2132c4ad1ee20b0c16682c71b42371c03182650be2020a181c50b1bb5080e274802709de376c27a8c931bad07f60ca8c73007a02046ee8027095a16cc31887470e961d3c3a98797103214546b6820309de07f2101c4ad01e2029429a850b13a506560ca8dd9021e372435a86bb1bc63784262888a832b041c66d808f021a35e40878dc90102377401380f1032a13bc6ed857f1ada06ac0e882030aa2064c686811f0605080e286806f0b661ddc3be80d10f220ccc10141958a1a04346bc810719b602046ee8027095a118440a88131e4e202c3a98c3d1a1a0654004847d06471534181c15d1a7106560838cdb021a0c8c6bc4081804e02046ec830319b606541e88dd709ea0f3a1e8c1950992043c6e480811bb21ad46f186bb07a237821e7c10d1af2143425680f10832169429a88130ea627020cac3030102376401380db022616e46bc411399b631cc01e850d095a03c40fc80cf02261d543c08795101a2054195857d0e8a065429a8515077b13bc198cd6d03fb15fc6ed4195811e143403780f1183616c419184ef09f2376c2bf8d6d035607440fe819510120f8c9ce432381e202942f789d28607020425680f1020e31cc1478dd7060601fc01f82d286071d14013808102120a3c6eb8d79021637246ec850d00de12b435a86bb1bc6378426382e91baa184c81342e987be102c080842b12110a3e0858dc9020e31cc6ec850d01e2036c06c890b0bfe1ad43538de28103036c01380811bc20a3c6e486b11bc61894746429d8b4a1062147c02701b6020c040c4c1051e408a013c0db1bbe009c2d685a91af237740888dc90102376404184c10c2a124a041c6bb1bc102066ef853101ae036406d85ad1af218e466d81111b92020416182cd058e36846e3832304ed020606b80d901b616b46bc863919b60434639803d00d204446e485a91bba143c25680f110aa1d5479387490bb6159c10483310e76165c2dd84831bae17fc2f884c70ccd009e6ef850f095a02046ec808319b6009c6bc810d022231cc6e4803d0152376c2778a0306860cb47dc40a9821a31cc01e81111b920a7428784ad01e202a429a8fb9102646643a9885505860b1c1e740a981b613a427a82e8804f023c037850f095a03c406d80a9004e204429a84e909de13d46ed82e9a54e375a054c29d0a1e1864639810f1b920c1c1818dd51b8e0ef4409880b0ea602a46ed843d09de1372054c0f101b20ba444c8da1045e422c5f882c3078a183405442e989d213d417443bd895a03c429a86bb09d213bc6f083bd1bb5186614e850f095a03c406788150a6a13a427784f51bb60ba66eb844111050a766f186b51b9204446bc81d7021e0a7463940cf895a1d242be4083810237646ef810b1b92020c06782778d6a378a067cddf1bb6)) (q (ReplayFast.packedGroup 6 0x13bc2e04003800e34340228dd7208a405c63987550ed6000c2558ddd020e04da001cdd7000e000c6864107800e343408b89c48007405c3aa876b01f243b400a800281b312ec75140cf98e636846e49199260903260038d0d036216b408340b7a262000435d86b11b920be46f140a7800e34340fa81eb03e234e46bc8d6d03520a6a048d3a51f3a1f6a041c0950a1613ac7474007800e033a023c4fb04dd001e0038dd9014e377424f813d008e1694000809118e603fc04188150e92208c07e857d23ba15a466d8da10de609bc2f884650cd5020e0538ddd093e052c0418cda812337640538ddd093e143402385a506462e7c2b284cb104237843fe86bb0b2a120c6e48ddb0c0a12740b783f4800f029c6ee843f000e31cc25f815d1a7203640488b9e800f02dc66d843f008e001c2778ddb013a147c0648de30d62403c6f040c9800203246f086bb1b920c7407782111ec9001e0538ddd096a15f43a788190e961e5c3a3875301e6011c2d285350a1e14442858ddf1bc6376c2bf809d0c4e35b46e48515000e35e205bc0a71bba04f400080b704de13ec2748ddb0a16056c63980ff096a052c40a88130e92202c8ee807f010a36840048f2d05ca137c63780c9042d056e0308001097e02320a5c13d000209bc0538ddd008e169407f84b5025713a427d83030a69041e079857d020e1d2c6ef8797122d04a60ec82510efa202478790ef06020f9c1b883b107fa3752092c4bf2039047e2be80f32085042e3c8832f040904263fe825108fa00540a54107820615f43a3874b0ea61e5c8788515066103f66f0847918e63c9c3a4857d00fe021466d800918de0a5442b8605063a3d8a06cc54b2036377a067c0a70a7d024600084ab096a375c63980610119011e05380470122376406780d19d461602067d01d0a7d02460538ddd093e011c5cf854d1a72056c6bc85b3174d011e053853f008e125c0538ddd0002119426584bd18e637640418cdb112609ba041c57d0e961d3c3cb8819010615242a68ddf1a72056c6bc85b30a2a0ef423040838afa1d2c412874504a2020c2b28ddb0b6616a46bc8ddf02b615fc0488d38808f37840538ddd008e376426784d708d205bc0ae8d791a7216cc2a68bd10c9e28ca023d383014e14fc09e8de1014e0004232845d20ee12fc66d8047092e31cc2be874f10321d2c41280f9226215ac6ee8c1d09163c740678ddf0a1e16a42b48535057a1adc27b8b2d24fa2baa067c7e11141029e2b980cf09d2029a067c53d1bae033c0bb8c7300864e943a387f5126211546ec84391d46376a067c4af02ee31ca053c53d1bae029c6ec81771d4631cc6ed80cb895e010c054d3a509d610e46fa40a78a7a375c0008499086e04f40bb826f18e6336c02193a509ea37d2041c4a7010502462588d6c81073f3c2be4081881231cc07f8091010210542118dd51b923c2c1838dc71d3a31bc8cc85f10b11020602e800105e613f46d0911905e20bac6e491992022371a02fc69f1bc5011e9f686b11bc500b618e85231fc9009e16183428027059c69c40078a22143c6f188b71bbd000e27a82c4800300042c18007034e00046ef850f0006035c09583c3034a37541e381e31b8e004c66d8107021604246398dc91af218842d6840b0f2e1a0a009c003000e069c1e18dd50256035c0d283c71b8e00046ef81e30a1e03c40098dc9021e31cc03480cf2709004e0018007034e04ac06b81a5078e371c04983c31baa1a840008ddf03c603c419582c7004e31cc0868d790b5a004ca4740278002377c28780030daa1b4c25680f100f201a401e8e9d0eb21cec8cc8ddb09ea235c6eb40078002377c28784ad01e2001c66d802d1af204340888c731b92009c2d48ddd008e059c69c8081236e017c6b64081807a01a404787810eee1d243ab80d10ace0cb4051405f822237240868c73095a020c43e40478002377c00181dd03c2078c6b68d391baa0e3c86a4027805a35e4088810d000e336c0008ddf004e032c50180a91bb5009e07884ad0002377c287800719b600b46bc810d18e604446e48081008e375c001859900be34e419f8dd5060e009a040c03d105e20b43a487530ace0cdc051405f8002377c06d85530a96029c6ec404789ea4bac80b402d8002377c0eb85ad01e207fc009c0011bbe075c2d6850f0b361e42003c0011bbe143c00184ad01e2041c085810918e637246bc80690b5a001c19f8dd50856102c18383c10f220ba4016905d1219001e0008ddf021235e42d6810b1b92041c63984ad01e2036c69c829b0f2a1e443a48519274a02046ec86b51bae413c30d8de28003000c256805f1af2034c0008dd7000e31cc9d280430e8a1d1c3be875301b235b402390171e6a004c66d4047808e336c0008dd7000e0a3c63993a50e8a1fc47638ddb088a19b429f40d98002375c0038c73274a1d143f8857f0329011e0008dd700be001c63993a50e8a1fc46bc87c70329001e000805f1af2041c66d8007036234340bb853e8027042c6e4840b1baa0cfc0c9811f1a71001e0008dd70006017c6bc80d301e2043c0838dc919b6405c3ab87970d6a378c2288fd31ba90006001805f1af2034c25680f1002631cc08781071b92336c04780011bba21442648dd900de1434003804702ee34340e280450106028c3a882e91012375418484511bc5011e02f8d790026) (q (ReplayFast.packedGroup 6 0x36842a68eb3044e4022013c1d9000e343408b80270ee61dfc0c9402783b2001c6868117000a376c6ec851300de000c6bc8095268a342c2a68ddf1bba07ac0be8c730d7200fc03f808102521d12001c0030037164c0028580800700146ed850b0006377c016805f1bc6015c6ea81d5000637746ef80051bb602540038d0d0002009c639803f01f618c404f874b0d421e5c00d85b3014d009e02f8de300ae37540018ddf03f2001c0008103009a009c3508097003501366ef80051bb601bc6ec81251bae13ac026409783ea061a013cddf00be378c29480571baa07540018ddd000a376c04a80071a1a00044048791004e336c04b80a3035235b40f880ef063a372420585b30409028e0ea80051bb6025440487911e8d017e02f802719b5027e034809e80bf000c6ef802d00ae375418a81d5000a376c04a80071a1a017c6398069007e03ec04fcef50c61017e02f8dd700ae375418a80031bba377c0928dd900de07540028ddb012a000408185b324fe3fe440c81a7025641da026c0051bb610e40038d0d009a11543f987f109b9017e001800725dd015e0018ddd1bbe00146ed80071a1a000401381030b66336c04b860f1bc6015c639803f012212d43188dd70e8a1d3c35a805d0f6220646e4812b017644241a882c31b8e3684113848080af009c66d80031bba377c0028ddb000e343402f8dd9013e375c27580570145027e0008ddf004e336c04b860f1bc61ac46f084cb013d028e275849a813f009c04f405f8002025c3078de303ee1494077831b13b500b66ee84970956127c6eb901d1bb1000e6ef802d0006017c01386b9013f45b466d405f800e34346ef80a318e600fc07d807f0e8a1df412880051bb600b46ec851300de02540138cdb013e34e408b81d30292202402f81f103ee35b46ea83e71fe5027e6ef809f004e336c02e809700062e7c0168dd9000a376c289843d000e34340518c73007e03ec03f87450ffa11fc373806f0ab602540008c1b183a07d402f81d101a607546b68dd5024e435430783971bc6110c303803904461ca408d811d0d9e14e202fc097000a376c289843d0ffa11fc03780950002202418080ef0a52017a051c09f000600049f3409f800a376c0168dd90a2610f46eb809f0e8e028c23f806f012a4e940818c7313a217fc180869f2176378a051c7ff013f00140e78dda8007000c24b80051bb600b46ec843d0a2601bc04a80071a1a000426484c718e63784081803f00fe44c407e87450f021ff4128847f0c0a183c6ea81d502024e146e3801b03e207d46b68d39023206a47f9914b0faa0522001cdd7000a376c0168003099a018e0658c728007375c6ec8de1000635b40f8913100021aec3588dc9144e378a001d131000a376c08180071a1a013421e851300de025400081190352000c66d86bb0d62018c6e48de31b420c7430794911baa1fcc78587291b8e088c16f82ba80c7000435d86b11b92378c18e8f56805b001c4288544800b001400385448027001c68681170025001600580071a1a018c66d80d91bb2000c07c81b1035e35e46b6817d18e61ae4002874502ce34e428c802c80c7002c2b9800109f6446402e80b90882107407180071a1a018c639803f034e002c06c8dd9013a128c07f807f0e8a1d1c3fe8efb026e045400a8117023200e442b8d391ada4d742ff81ed02b21c041d980ab0e4d018e02e80010016132404640578fee205423040458002508a016c57f1bbd009e0038d0d0362000a005c0070a81000e001805700c6009c639800b1b9200b463783a305860642016c00b1b92009c639800300ae018c0038d0d014a04646b681171a7217c4016887d05860b1c4de402d80c6026424b86b9087e124431f90d48017009c00181070586002c24b86b9087e3efc246400b804e041c1618c730006015c03180071a1a029408c8d6d0132045c69c800b022a03e40228001023e15f427787491bb6229c2bf822f1bbe371c28780c91af200b48298de31baa078c4d340278006015c03180071a1a029408b8d39023235b40f6804500023fd46f0808d02c6125c2648d791bba16cc35886bb1bc6372424e831d1bb6009c1a54057813e00046d0805705860b2416690ff1b91015e07c80071a1a011405187551e4e052c6f08003019e015c05281191ada026408b8d39002a00040468163092e132425f8d791bba37642d9905b0a1a11fc0ea81d70c0a37543078dde8297033c00180011d29033e0678161020f31cc0038d0d014a045c69c81191ada000c04f887d092e1ae425a843f1bba124424690d502ce1bbc7df87d310d60f740e640a5800e343402280a51bba041c0a5815b18e61da42be4191858e3de46e341618586027c00080cf21fe0b220adc0030002508c0528ddd020e052c0038d0d008a376409b87670ede1df4413815b1bbe15242d4856482b7001c686857f1ada15444008d788297127c0f28dd8820f03e40038d0d008a376c2778928814b03e40038d0d008a029463981071bb63dcc8784107814a31cc00180f9000e3434022809f01b237643b4891e814b03e40038d0d02fa35e40b58d39020e3764286814b1bb60294022881e814b027407c85ad1bbe14842bf8d6d0a6201ac0038d0d008a0004052879f03220c0452e8dd4829713bc2104107800605f46bc816b1a72074c0038d0d10a2377c06c85ad1bb6) (ReplayFast.packedGroup 6 0x125c015815f0bfe00340168041189a3224640861d27ea153463887790ef6089477c8807237209fa020c5ff0c620a4c3a282510082187471093f51a99010669b93f51b9900b62ff861b0c4632241498dd2801b125c015815f0bfe003462681d3139e320425e8c7f03a601ac0fc84970c4631c42d9851106260e34041838520ba320c2bf8c54801b057c24b85ff0c620a4c3a287470e9209443fa800d008200b43118c191a6e372c316845b0d5e21a2020c51b27ea242c6a1402d8c621d1c3fa874504a238646a2889111a1003612885ff092e0a4c034815f0ab612f40168dcd1a8a0e040e9862d11a2240c00689f8805b09443fe85ff210a4fd46a3809d088216fa015c1f90bfe156c1318dab0316063463e804101f618c4149874500021ff430e86231c22381c4c9851b08fe42142a4890b086a38247068e05013a04fc31f88a0804f07e42ad826306e21b941d786f71b56063463e887b0b0a04bc034804101f618c43f7869b0e9210344f68a5f11c2075434489f91235006e009866b092e19942ff815304c60d2426584c5003636ac7028e07009e0b9c1da843719be1ffc7fe80508037004c33584cb001e156c0174013801e054c005800504c60d246da8e0f184e16141d78371003600ac009802d1a9601140ba80271a2d0116131855b16f60a0c13a9131171900b61c3816916f5009e12481f90bfe156c9098143022e21b40c287730ef201e477d8ef9005a011437b802710ee297c3d682430e7a0a9c188827e808b17fc37180450d122a62022c7171d16217c3d785110206153c153401386e2309c70782631b6a156c4eb89ed123a094c0098c8702ea05a468b8d4b022e21b43b98efb146a1b8c168802d836604da009c1f906e2383c03c80fb002601f40c28d4b0e8a04bc0e982510c5a0524371835920a100ae1a4800b02a6383c1d7837104c636d42c28005082236143f4817102ca05ec4398d171a96321c37b804b022e1b8c0a68eaf0e9600ac07f807c8057002c1a481531c1e36140b28d4b075e001400782631b6a161400d85ff06e205ec64384110fd221cc37b86e302e2345c08b814d0ef23be413d8dd10702385c0ef8f1b00d62a64123802b11c203fc4fc401b84c636d400d84110fd221cc37b86e115524b84577401b86e2309c707801b190e05d40b48d171a9621b40e98f1b0f2a00b4521891d0dc20b440d98f46805b098c6da802d1552091c577402d9c1e321c0ba8d1702d2352c43687731df6045c1318db5184e1b84013906d19ce45b43db8050804f1a2409a81b305a1006e0fc8e0f04c636d42ad807900d2010407d8013030a352c09781d3003609b41c0911f1c2e37ec049830d004e00b452f8aef0d121b841d2869d096a027a016c227048e2aa4370864900ea414443b83730d96212420340279486247444686e10d3a0e9200dc07916f637445218c530dc21cf2009c371070e0e0c6e892ad1c2d003e0a980050016098c1a486fb10f61fbc00785851de6104400986651c1e309c71183af02f205b40c083711a2e352c643886d01f61dcc78d8eaf1e4a1e543a5801b0fca19f43448b7b14be447c12182b11bf5004e0a9800b0692004c7078e0b0ae619aa009c153000a002c37d887b0fde003c2c2841106920ebc1b880130cd6309c711817902da060468b8d4b190e21b407d8f1b0f2a49dc00dd2b5036616c414d40138bfe1bec43d87ef082221dc39f80130e26309c61286bd098e13040c0851102063084611890b1809004e24b86fb10f61fbc2088ef303aa21dc39f87ad10e21eec2b98013256a1af42d88511062a009c858801b00da237499688b48037040c00d40278206232c466801b8eca3fe440c89350a69004e76e9224801f054c13183490c2e15cc6d9400b800a0374003c2630f5209d2002c34904c622a44d18dab0c2e0ebc01a86288007237c8bb40018036377c0018d79000a375c000800b097a37840f580b6800b002c24b80071a1a009c639803f000a02a46ed400b800a376c0058dd7004e018a005c02718e600040018d79087e123494a80ed0a1214946f18ddf001e377425a85a900161ad410a8f611b91003e000843f091a4a5477580031af2004c0b380010a4a377c6f185090bfe34e4016800f13b500b60138c7301fe378c0028ddb012a371c8ad830f22e620cc62d400f800214946ef8d3903c2009c63980ff1bc603ac0768069000635e40028ddb012a001c686800f0e8a1d24128877d13f2239c6ea837108363cfc1fe84e11ad9003e00085251bbe34e40f0802718e603fc0038d0d007e01a40018d79262e00b46ea83150a5e3efc00782c322c6336a016c0ed2071009e0008045004e001c2a34027800605f46bc400b800635e40028ddb000e343401f80ff012201fc6eb874f103214d427484ef0a4e336a000c0031af200040b3800a800337640018d791a7200b4000854d02fa3772000c02d004e34e40028ddb1bb200042ca80031af205f424f8ddc8003001c6868117000a376c21e851300021ffc401880b1d5e137c9d98d0b09624e9c1b88ddf1ada375404c860f1e7e456a016cc73004e1ae40038d0d007e00146ed8dd901fe01fc3a287f10bdd009e69c84e9000e343408b80051bb6376421e806f000635e404a800109de13ac66d8dd700ba149c88c851d034e35b40ec802701fe04146398dc902fa0b7c1768ddd1b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x2494391870d0c761db476c80a50cc2098c226811301d62aa453889d906aa028a075c44d022e27fc0758a42822f1a242268247022e22cc59a411786aa305475385af1b790296041802500c21c8c386863b0eda3b6477586670be2045c5978a3d1742029455041178e461c343b6866705c21c8c3b68eeb010601844928ed9024601cc5448b190d120d547538531022d048e391870d0be2020c030863b0eda3b64091855d149e2ac41238dbc82472ca451b8a9b014b0d5412380a51b72129c6de41178b1a3a1c6d389ae82272cbc5f18aa101d70d5412a8c4081071c8c1ec91490e46020c1ec8e7d254e00945a1858081071c8c38483d91cfa1c3476c876d005a11340128061124a18ec36886d301d6199c22e846b0a821f4438f81230cf63aac04190c1079a0f1411f824102262f8c2988bc2822717ac42187cf240a2cea041c19f010502be273903081430cdc3da40618eda2bda018c001005b12948e0842c802700b42ad8219002602bc03081130482369c01880a080c3018433e920080c300b42ad821917be2f643d1844d00c1020610e8c42802700b42ad80810dc6086400986c723a6249482840818ac202042ad8117128e04d66d38878822f3b7484a91ac8103156c10c892f025e082c08b8af9026a02041208edd04e904d6016812f04320e7c2ad868517ae369c0184117925e04bc01682190e1e045c33f82d1073e47a208bc1170e1e24bc097802d043219f4168839f0ced045e387892f025e00b42ad821902260904040867d0143033c57440818abe1b8c3ba8aec80c3151c097839f15d100b609a935500c24c24040855b0432150429f812f089a47948f4802c8103018409a855b043244c42a0853f0272045c089846f08c61d8c2f985f1041a31dc476822d050e158454e9393136e2ee405080190a7e118c89881c7058246ac351808117b9045e5d6856117b101862ad81370dc644c42a0853f1dba045c030844d08ba11a413a81550a2e1b4438a8a73026600b4061902b17f504de2ad91310a8214fc76e811700c2113422e846904ea055401c851704661b7c4da8715026600b4061902b17b504d62ad92f7026a158c2af8137173d04d697b855b043244c42a0853f025e113409b823d15da1a6c58891e5026a044c16082410dbe1dd209bc53f089a15048988edd08ba11a408b8a1904ea05544d685170dbe00b209ad25f1759038607085d90e0d04ae7a08b5c82532be410c919e824f43144ca85fa824b1bac771411f8db63e6208ec0890ded046e10c86f682331724664824f0c82450a08bcedd0419003633e8647001904569b488a4816f02dc77241139b4e0072083c83d049e34b2082c6ed1d85040e32d8ec2820309040978881003903f69ec836481f74f5c46f40f980660e2206cc6892131034e9248476819f1b644cb40cb94f6032612080a6818b19fc33940b78cb62634774869326d102ae19d801c815302a4346825506720b6436e80ab06de06c40db92e881571f3c3e487170fce06d463540a984aa1a3436e87bd0f821efc76587eb06de0da463586c703661c5a053c53f24f61512052c337048e1f7c94c40a38d0a193c127836d0bd5027e3238e0e8133093c19e82a900521eaa04bd2e30d79020e1ed8199037e104a040c3e519f901f62e588e280db0f5c9018ecc80c71a1436d882880bf0fcc1fc801880bb154c4fa40578b1e1a3c414404f8c0a203a026d25113c2273412a89fc809709345248aaf048e2bd2022c9a31b7d01061ca8390807f3cfc17d4035a6e211bc9ec852a805b086487a402b87ba02d40e480bc804f3f6459d401b992e0a5c7084017a6fe325a00ac6dd0189004e10c8868801f1a1412787b30d8e399a006c699067a1cd2005c4bd1dd500161a48263002a005c002800b001a4e6400d8dab075e0dc430b84971b6a18a43428f3d001e17ac6d790f710ba210c25e84cb0dc614443d78db118ce27a424180ff054a201440383131df21d3c1f5400fa732006c342800f0b9e3a0c2f286e310861ebc3e089e9054a08a41bf400f9b560ebc1b88db50d0a004c36086e30bca210c41e87af10b647e40078026802736ac1d783711b6a1a1437b83a510ee004c00787ad004f0aa44f4401b86720cdc4f1401784c60014005800d0d0a005400b8f3d00360ebc9d68a5914c20cf401a86168037098c002800d002a002c3428017069236ac19e8c4914b1005e62489ca802b093400640138dee21c441e8dab1b6a17ac74183af0b9e0dc40078c67030213140b48db31b62153469a400f8bfe144407f890b274a36c43a286231e1a109c6cf400d800a002c131834902a6003c009866b001a005c1d78371002a35cc0b8816502f6342469a8c6700361b8c2af854d0dee36c443d84bd0fde10444ae8b7c803700fc24b93b31d5e1d2c07f807e802b0014005800f001a054c00a401782a6098c1a48dab002b161420887e70fd21f2443986f70d861b8c497812f06d62b9a006c0130cd6125c33285ff001e054c005800504c60d2400d802700560ebc0068c67005a18c43a287470ffa3c343fa80151a6a0e1c0af83831b3e34246d6831104fe005c4998daf097a215c6d84015892e18c43a387f50e8a094446893f5002a36c425e84591b5d00b6021803f1b5e342425e815f1b62044c69a400d801a09244eb825313d90036006855b04c642fc13a400d8206) (ReplayFast.packedGroup 6 0x38146fb8e091c22337c278866f1795026e32e85d308d2000c02185f50e320a247d689850482022437791930c6a122c79d86a9054647ec0f38c6f115229444f889dd0396283a021c5d30cba11a42fa871d1f5a1bbc93580430726464c31a848b1e75010e2e9865d08d226143778fad06ba0e8414182610ae60622001c9850ba61974001936100921352001c65d0086000c233921d1c7a18bc24585d3013612ec26185f51c621c642758289145e31bc15186a8813711a432e8e9b0086000c233921d1c7a18bc244848b0dde436c71884d909d6015449087a51e760e72001c0430cba174c377863514460a1432e84890ba618d4233921d013612ec25f80028137197471e84670ba63eb42fa8e3112e21c6427591af05122f2a001c5d30cba18d474d84d908da026c00140438086174c32e936108d2134a021c65d023a1a5c2e984670916122431780010026125c2ee83711c8212ec26185f51c62325433d84e7008638f421c84eb0df6115c43b87f90ff61cfc77c874f060a1af208ec5d3023a197423384970bba1bbc7238635144601242458489192a14440098e4109763eb4718897109ce010c8d793f71c7904367cd8a83067a277a085c24f145104260bc859081eb08041279086814746f405140ab86aa0ce448c9265015503c62428540817f4e6c2a240a1848e0282058c68d055d00ae0158743122102ae0a28e6e810f0a947a0822b06220fbc218827e80bb0f5c9014053803a02c421d886680231a240fd80aa801345b4678805301e2043c0868e0f0022021c02e817702ba05440478d8f1aaa074c0358e410b6633c47518e3d0a1613bc00487930eba0ccc8cb400990161d4c26e800901e901760298087002204346c7810f22da33c487c8d1d02a6051c83487550ed601746288d5480bb33c468e90690eae1e5c0b58e410b663d1c0eb8e45203a3a8c71884ab1361004671c80530a1a04346c7810f1c1e03c48b6808700ba39042d9849f145202fc0ae8d550a9a00440e98109021502fe6c785b31c1e33c468e8153028e41a43ab8797067a02fa02ec08f00a6021c286806f021a363c0878e0f01e245b4678816b02ee355468e81d300ba39140a9813f20da41a4204840b06e21d4471488091e2a0c2472341539c1e33c40a8c2c3059a453c7bc8dbe80bb074c2d6805c80a7023402993e70a89053609188948293193c5d6413fa2da05dc67890f91a523472057cee920f602ba08ec8bf0039046e37692d281b304bc01540aba7724b9a04ac35306d604bc979823506c5023e0a48871029a023a049cf1d0b85023e4a7813f0432023c42788730285023e387813f0236102400c86d9012a023c049867d128619e436086cb11860474438887b0f761f243f780d911a623a41b5893b10720da40d982410156228a0a5c70f1341046e09f814b023604fc371892c8297244c0a5815110e2253c1ec813f07f6213404a80930e1e19f433c82190d82250c8a48725126e14c4491833b1096228a0a8c13f07f621c40a98943109a024c04a867d0cf2171c09f88850f921eec0aa815111910556047809305ad054e09f83fb10e21f243dd808f012623f449e88cf0d122be489f810105ad054691688c6829721c40a5814d8d0a2134859813f15f24e4445d414b90e2250c4a787d7027e024c239894911d2472c00f8904829304fc10c814380261bea09fc1491226050c09f88d28287230c0a1824711d1050e0a988e90dba0ce4047809301b21efc3f584110f7a3b2c0a8836f0d8e06cc0a5413f82a6254c0a48913027e1c8449b908303f61e343f6893b118504fe0a1890507aa05340aa813f126d05560a1890507aa054c4a9920307160b542c7892282a70534451413f8e3e39f409f82d482870534451895302a624dc85e812f0285054e0a990830f123cc48e588e882a70524489414da5ca254a0a5c08f01261a248e24143828623a20a4c14112a5050e85491ca828315d4016413f8b1a162c44f41378bba1bcc002413382661a341618425011204dc09f844d0a7e156c12688fa827f1094044939911d649d457b8f1d0282156c37d8871107a458457c4137884a022409b8142826704dc09f81330112050e9cc8982827f04fc0a182a114724e6498841438c9621c41619399173228847668ac6827f23645764137834e04cc044868d273204dc1f0844d011204dc29f855b12fd04de2c68aec807f10ac219803e82473dfc17f412186de1e0a08bc03906c64e5a089d24904cd02961b48aec80c3018480d40a39dc2470417b40618a4a409432f8ea08063155477584b6805b0eb40168ed9158a00b403087230e1a18ec051866113e62bd42e4802515da00c41ed83d307b2260c5638a650b1a1c44125403180c200b44f982731db21c8c3b68030814700b456c80250bbd00b629f8061124a1c8c386876d1db2028c0528661005a020c520846501d714c451840a5814a14fc391870d20b23b642a0816f086610ac9438ef11d29029604180a306aa14fc2268061124a029410a80eb0eda14fc775865081d701cc4d58ba70b1a3a9c43f8687175a369c5cb40a58e463b6409091b30c3e10ac1ec8fa4814700943918ed90e1a028c3308b190a662cca051ced91672018476c8925062e2802041c21f07d100b61aa82731312000401683d9108a0704555406180c214fa00ac68900290186041802500c2)) (q (ReplayFast.packedGroup 6 0x2ce44e186e50b1a2792062c0c507f62f9a064d3c504ea112409e80d2818b02dc1fd82190f0a2ce205bc3fb15e902ae2c085b7168502a62c8802c8133193c04c40a1849e02aa015c02b031d023e297802c810f163c10c808e81070f548a44029849e00a2039c4ab005901b634c8bf680bb1f645f7402d80da2ebc0628083010e02dc0438ad9018a28a40508721010601cc5d68b190ada00b45b887a1130e017484b89ab01522a32062c0c50142175c04340c580da2ebc04383a914522b640508721018a2eb45b8824f01921c0c01487e7261a24ea064c087020a0282062c08701421bb408140b18aea046a055c02904021f9c65f402b825e00aa050c08702822dc456c8ba7010e0284055867d176102ae36e807327721f9c1ad8a2880db2b645d8867d01562c640368073216e21241a08a2881572ec42e880ab00da17fc041808700e62b6436e8a291d7e191c33e814b04f21c5c42d82ab0f9e1af4195833d16e20f640cd82f7048223ba055c0ab151a0ce4204806d0bfe01cc3518ebf1452191c3218349185102ae5b88141010d01b603680870e4600b40418e8713561634062406d80da2b64041808701561c84901909707ba2d1c63b856d0a7e369c2268bad0bce28a2055c087174e1634050d2e5135501b65b880a1168e2b645148647151a020c043806d176231dc20184e9066902865468ad91452257c5d8408395b2020c5b8871d01422eb438c9149151a0574058871d01422eb438c9149151a0ce43488b9717621b7403981cb06f62d1c4d5819f015502c638e80a1175a1c648a48a8d0d222e5c36e867b00e62c64514824701920d3407289aa81430284546808316e2021c03980cb01620acc5d387e718d607e41f440cb8c9e28a2050c0a10d2a252a050c0870d2a177403980a10dda2ec42b68ec30c7628a40ce8201168e24ac63b40a1810e15b45d88b1906aa1a5436e867b00e64d540508c77105242d441f85e10851028608585e881072ec404181011759020e0418087254a18ec0678a288107032c51481090c8e2d1405080830d260522050c6910291020e5448083162a2b5c94687cd0f7e021c0168b91014226a42b68ecc8213032c043863b075a4562065c0cb02031a44043802d172e14c406240cb9452020c5d68ad925be2c62041ca2901961a4c5d68695010604045c985311745040604388af0c76066c5a380cf833a2b62041c083010d032e5148087033603265d88ad9168e25dc54640c58ada2e9a043cbb30db201cc10c8087019e031441c82dd10e203bc59e40c59766031404380c9175a15bc09a40c980e61094077811f10e1021e56c8bb3010e05945d6408781922ecc56c871504322ec4065801916e20dc4077887110ee21ec51487c90f5a1cfc3f7833d12763d1435e807503aa021c4308ebe8197040458c80ef145221c43e480cb0482091c00e833b1519032e9d788ee81932ecc56c821918ee11bc06540c5818a2eb409080c90212282419d88fe821303145d680c902422ecc10c811d067611d400e9131173e004c120825d0dc6206c4298999025e042208ecbb3043203145d68121129a22040978013023a214a064c0c5175a04845d9816701de21c43e4816b019225340b08881025e05741b740c984323b34064801d0f8a2662064d3d908de14ac0648f4e82d704840628bad14120eec47f4167818a2eb45d9821916322b64080d27302021a6a090c0c5175a2ecc36c8073019e059c58b80ef10e21f2441c8879110204bc08e812082cf2be410c807305ba1a6c6628878819f086436c80730cfa052c16888710dca03bc58c40c5976601cc21280ef10e2047c0b38bb3019e10945cf86e301de21c4426883d04322e9c5d8858d018a26aa0b3cbb3084a03bc43885dd04321b6403989411072281c5d980ef10e220f48b0844d24e225320b2d3c7145105861858a8682bb091c51440358cd200d20adc2b704ba22220aac78b175d054e1a48daa82a320e4389870f01ce2be2022c2630089034e2a0857301a615120a3c0030cd1023e343808e815f3ba483d80af122a243a0a2ce870be649c206ac5491179030e3158bdd018603520a1c7c90e223d04659412b82562bb209fc9ef1e82282a099d11f1ed50476120826a81630acc4dc80b0821315149a682ac81f30d54372896d0482121c00e40e78112023a061c89703b502c612a80b080b71a2412388e480af44c410340438212055a001c0030ba61bbc07788710f92219c120836906a61b5a001c05b08ce039c941801301122be4387800314b624d450f896a8007174c02d80e70cba219c2338043002611a412080ef0112030c02b83a70005015e57c870f08ce03bc43986d91592015c50f897481872be443b873f10e21eec3198e6f0d2e0aac0dc8ae309e6205a02dc05b0f7213b202dc9730112016c231927101f225f40dc405b8ba6219c061805b01364afa061c5d3018504464f98a65037a2b1a07cc5d310ce1bbc32993d90ba6219c8f0833b110203e428140ef8112050a067c1331519026e3489352811f033c35f86c71e5d0126047889c8087487451185231dd2139a001c9850ba619742348fad00860afc2fa87190512000c044913108ce026c1418285009204fc245921d0c5e1dc408e811107260fdc0778f750436060a088c71d0e32079c2178fa502223f0a09fc65d0ba6134a08ec8a905de) (ReplayFast.packedGroup 6 0x4c205fc003267502f600192d08177000c94440b7800623da059c00312a902be0018568815b000c54a40a780062b82052c003147d026e0018a54812f000c552408780062e2a03ac003179d01c60018b6680db000c5f6406980062d3a033c00314e9017e00189c880bb000c51740578006298a02ac0031301014e0018bfe807f000c59f403b80062ada01ac00315f50076036805c80330cf45864013978e14c45f34007a2da3a5c0a64003802600fc001803f01de21c43e480570026001c00c80530482007409580350076017a01ac019002600fc029824100ae03bc43887c9003a4d3c43b873f0f76086400386d900aa01c4034846f1e82258200ec019003a00fa00cc03f0032004c3798035219648ac0d18681226249241178f79007215ac3498066806b00fc07788710f92015c0098007006a00ec340824100be04aa01ac0130d02004c01a80ae807f004c9c1803e80bf14c402f401d8032015c0098ecd21960fc419d8c0105b60072038cab51071006637980570032004c393807100ea096c0438693003a090407788710db2050c0a890970e6101d603a867d171101d602b867d17d60064077887b0fde001c49d801300e201d40fd86aa80eb1a1c33e833b179901c602b80190026001c0868087156a006407788710db200741208151003a090455a801913162e6403a807080d32ad45328af9066e025a02bc057002601a4001801300d20074120800700be022684a808e80eb03bc43887bb1a7a039a038c01d0482000c02f4069931e004a02fc0ef10e221343e48bcd15c62f247a08075025a2d4419e82ab21962dda024c0690091015e01a801280771ea401f846f277e000c395805709ca112a01ac7a9010e00fa009c0350076017c57a80250432004c02f8bd90dc61bd443b884910e215bc4e18bf7128a006418c8bc70f522e34016803300e2140c5f9403b8026017c4e1821917ee2f9c5098b68806b00d402f86710e662f9a01ac6f3000a00d400c80ef10f61fbc43887d70f92017c0038b8515ea24ec04d81f916c2432409d8695025e327c1b7824101760adc01d40358032017c00380d317ee2f1c5c2852f0a620cf40168be700ea0edc5f94007806a00b42998006806b294c10c80070db21ea400986fb10e228c42c5814a800f001c0568035010f1ea437980a6806b00d400380ef10e21b64043852d13cd021e13a8241000e03bc43887c910e61b641b4836f0d8e04bc0f48f49145500d64b4805f14922904338803507ba290434985b5000e000c84a833b003a097412f80e30d261bcc3348087266a16dc08a40878de6019e3349368806b001c0018035003a021c00e8241000e03bc43887c9027e019c98a4087833e0f5c13e8ec0806b001c37987a90069001e0448087148215e40034087811227cc00380a50f52021c13a40a5805a031432a80a48113006404493db015b017c5244007800e02da043c241015a03e4043895a815b279c07c89f68113017c57680891475029612092731401022607c89fa80cf03bc43b873f0112277c2018a5280bf109402f827500ce1a2c04480ef10e220f412085eb089a114c01691450bca1b2c10787c90c220292033c06707f603bc438883d0c96017c13a8241233e2f32035c12f27c5019e02f864b003203bc438883d00ce467c120827480cf017c00c80ef10e22be40148a2c80bf109404480ef10e2033c02f844d020e01ac2ee895907c1017e065806700be1092035c06b019e10940448715278e032c03380ef10e220f402f844d08be11c42f190cf0b8e03ec525405f8d2a4f5c02f406f817a0adc6f8845f018d01ae21280ef10e2032c044883d22c2113403393d701961a5402fc4ff0a0e02cc056805e80cf1ea401680cf084a03bc437881d10e221343e4883d0112032c16180670e2a113c624824104ae03242e59161089a141406b8545017e1b34009812f09b60dac3618359035a01ac03785591201035e064842501de21c40678089107a458422687c90f85032621280ef10e21f240678b651e8604bc044883d00ce1c5412c80c90dde2fea033c0d70026019c8fa40d7a69e1ea4016856123e9017e34a9339079a138c02f40d3a252249a067c42501de21c441e81290482213457c867f0196172c0449161089a14143878873019e2bb44c1858d00c5033e21280ef10e22be4044883d07964582065c13707f603bc438883d0112032c126919e819704dc1fd83a70baa04dc1fd85dd0de602241318dbf000e19aa064d1310a8a4bcc11a844d0f4a178c2e386d6818f11c415640bb87aa495447940ab82ae134401640a7828e03f201ac0030069026e7a08f4304820362026c6c9259a013203dcafb06ae2d9a02ac0a702222be201fc019013625ec03d80c5016e44c474b805522da09843c7808d07b203c406b8181007e1f4204dc97b018a01ec02a80b7006e45b404680db0136139c20c858080f702dc03d8881008711bc0168ec51d46010a03dc013059e086405b80c50156004c06480190de64f6c4b183db0482085409e93e5269a151447680c7231a17b4378807b257e206c3ad40ab80320f6c06480c5016e085409e8c0915664d342a080bb01b6051427380aa819302dc0628241005a1cbc32b853315da49cc59940c5816e00741cc83770bf902de00c83fb0de6031405b80dd1672012c93940c581920fec01680c50ac6))) (q (q (ReplayFast.packedGroup 6 0x1f3c1eb8095115a01940a38aa7016a04d2031c003251e00fe01a800317022bb42ba803f00c6019c32d8057253609ac23786910a8602aa033c0fd2535018e01a8b8115da26fc5f38a4100bb1fac3e680f51276093c0d9836e80af3bac29f403f808600fc5204043800615d40478da7178100fe07d884103762f9c04c824f007d0036001800d00ba1bac2ba810b15da010c02b405f82e23d4202ec0030f5215dc0668aec801b000c02e8af50aae00340858aec801b000c01a8af7001a2b3a02ec003006a2bdc567805d03f62bb4006ce79158a27cc0068af880bb172431e805f15da000c73c857525ea00d400187210d0a2b3c2f1805d1086163c3f78ae3081e31ac3a6838b14c9017e001863d0aea163429f844d00bb1e8c57c405b80060de41f440578bf6000a02ac1710009014e00186eb0bf615d4021cf5102e23d2201fc11b0bd500ee1ab8355160900d60a08002804b0a3414580e90066056200fcc4f191a005c2a68bdc802b05d4018401180061c143758030800b3d44001c01100da000c00f8067000a00540598071006a15bc6d380750d0e005400280b3018e00fa00fc011000a000c19d807500da0224001401180221ea400f401180060014349853100ea11bc44085430085001602d80050006004484a805c802300d405e86dd004a00ec036801100bd0096001813d0a8a11a4002935501950016001846f24e2019c00180bb00a61c3c440812f1b4e0014135817902e60904364805715da01540fd8092800b1ee4001c02500ea04dc031801500ce000c01280750d16001401d80b3018e01c401f8034800b0b0c00240639126009402ec08f00e90096031803500b60534001807100a6039c012803a80b70054043403f86ae2352012c245113500160028015804a00fc449803f002a01163d4813e807f042c0364015828a019c00a813b007e029c1208ec50ec2000c05b844d00f900fe09d84e5002a04ec1e984e30f521a54962803f06c6014c0a28067068a029c2c18241034623b406e921b000500fe34a8471171d007e2988074802b0514033801f006a00ec01f809b017a005200fc07b0dde011400f814e808b011404e8693006a1a44029805b00d201742c58aed16ba25dc04b409d808a02943d4869504c60272052c0cf013600d400180c70401017605f805c813b0e9c056404580f63c7402280cb014a02742b540a580f63c7402283a701521bbc2c08143168614a402985ab022636a4096805d0a620292054c04500f64de406540458f5201142378ca50a860e9c05440458f5219ac06e80c9074e0112064c0350f524f1403380dd0006014c2fc809a80f701ec01280c90f5204ea064c66901fa032a055c0310be202aa03dc665004a293407180030b9201ec01a809b226604b434288430f9e3d04038801f029101ee00185c901b2098c0648035182e179441b884300ce1f3c0a2807b06d1050e0748ed280b700ec04d805b00e104fe2b985410a7e11745fa41318a76048462f40e5911e08b450e401f8336029c072801f21960adc08940e58336432c15b83f107aa0e9c88f839b014e1ab4924811305024d3448340a7814e009405940a7806a050c05986dd00ce014c05e867d216e210407290cb0556026c05391f10dde04fc00140e58dba050c033806d007e039409880030d261e1c08541318286019c05e820101350396029814b108e04c407140b38166050c031c0bd0006018c41f80530b9600d4899809a816702cc0a183d501ca4522031c06700c501f602980bd00f905760848c6682b70424646415799ee047c61c41518242042461b40e18242042462b40c581da45dc07040ad81b203743358dbe814f038c062805280d302b402e80a712ee01a2062c0c50d49051e19c87ef0f82051a0a6d3550289052601f81190135051e8688e6e828b3b340a1d3550276111c9e28726827f432c00f89b2827701d409bc53100d904d61ee82b702463b6c9b541318682026a096c003049e00d2095cc930b0d01fe24b807e810b125c04240af892e02ba016c499005904a6250802c8243127c016411f894600b208ec4a70059046e257802c822b12a40164111896600b2085c5330059042625a802c820b12e4016410388f600b2080c55d005903ee32c802c81af07e46bb4041894a0c9402040bf8b160292049cc6b18223e8a033c10100ce1ea401680d701f615bc98091310b3e3d2429f8c79020e3c7424684fb004a0dd408183ff017e05d40b78ce900bd019e07d80670f72000a033c0350f5200b432680530b9603ec02f87150126019c7bd838b16be08e422684710bc60f3442183df0fde1f3c043803f198e103a033c0fb01261ea4016864d00a6172c38a856f1e9214fc097844d0bc6210c3e78105227e019a083c56f1719024e89880d701f6487c04941058e2a495a06bc0d70203017c2c7807481af1ea4395802d01ae031435181012352198c734410387fe02fc41d410188de08e407dc06d0b1a017a07cc64d0059035606a80fb01f2359207dc60112a1035606a8d650a96398a07cc8db0a96180c73040ef9b121c0c6cc4031806200b2073c3570056090412285e881cb1c9c1ea86930ade369c0788b4102b5000e0018bf880f7000c03d404580060112071c00317f9036600189a281af000c2e240cf800616f2065c0030e71032600187ca818f000c44340c58006) (ReplayFast.packedGroup 6 0x47c0529302803b007401380e9005a00ec01f8095083d00fe0088c2d17d2169c57b820117e500ee00e8bdd0b261be471a855317d235440b185ad1b1500b607484931c6a04a401681151c82416471740278d464c0a00ec6a3024a38d44608e43018639040088117007619ec38c871d0112007436980b300820d1c0138e270232027201dc03f0022447c721803b01121b4c0598041237a389c4b7801d1b7a093c04e4117812a040c08b403b8e36447c01f803b22360392092ce430186390409280b301121c6438d812b092612540938095089200ec01f41259c86030c7208125024e04ae0749302824f124c24a8095098a1124991859c824b0a2c14680371861030e31d808b0166030c3518e430c02180c71a800119861252061c0e91c161acc3518e4280ef01dc06141239c8601cc719411f828642ea005c11b023a002c0ad8e348237046c03981091915046e717811b19210476090811f1921045e34c8bde822b0454648811b023e38bc7db8e34822b01cc084812119163edc64640c3814e030a089c10918f9035606a81090242326204ec74d0139035664d811f1c91033e6c581211b11030e06180cf01ae03546f7410d821a001400f40fd8212048464640038c7603f4084811f000503860708157035635c408f8c5881c305440d580e0821b087400f41078be241d2082cfcd0a7d00d61e482f4803300d400c40ef806a2752001c0ef000503f6098800281a700d406940fb806a44aa07cc035021903d61f4800281e700d497e40f1806a0bf2075c03510c503a601a87d281cf00d450840e3806a3d9206ec99f0005036e3d3800281b300d42da40d7806a2d5a068c0350e59033e01a8b62819700d47cf40c9806a34c2063c0351b81031601a899c81833aec00140bf9d36000a05ec70d000502ee382800281731c8400140b78dfe000a05ac6fd000502ce376800281631bac00140ad8ae2000a055c03516ed02a601a8b72814f00d41ff40a5806a0d3a04ec035159d026e32f8002812f00d41a440958cc2000a049c7030005022e385800281131c240014087806a2c32040c035170d01ee01a8b8080e300d44ab406d8756000a02ac4490929014e74a80db200900ee01a8132800f001c1314039800615b485e80551d75007e085802a8027000c89880650072016c03185410a7e2d0409c801f00760f5403880130dd61e742208581018a014c5a140138006019401c805b00c6150400f86670026005438640138006019401c805b00760f5400f866700c62d042a0813900e2004407d806d22621c8403d807d171a46b492682cb002501f601b807680f700d46e0808d006101c600180b10772199a01dc0030022019401c805b00c6007c07d854102722d0429f9031114e00ec0588f1d0ccd00ee00880650072016c0318541003e01c4036803b1322270c96f89c680e3000c7a88171024d00ee0088065007201b402d80630a8204bc01d836b0f921f9c00f802b006a1634753835b0dd101b6006898280c300d401d836b03e61f245c293fd2025007e03180110f5201b4038813f006a000c5a08541027214fc22e807b226215ac3d4812f07aa0adc08b81a100ee01f41df84051b820c9419492a70172105c2c082f50e322d0c0308ea509ae000c01a812504261bfc0fc8001267e085c00f8af9167a2e2414b91ee80fb000c37684010e32173203dc035000644c42b587a901da036c05c804507aa0d8c15b812303de1c64200407786c60adc4b74071806a2d0429f87d3006a000c898856b08ba1ea409f890f254e0d8c15b896f0342160497e8e79168501b60018035226215ac3d4853f0a82132c831808b02ea02c4386870b0e321c6c36981230fa63d9497e875f12de04fa033c0030a7e117409280610df1016e0018575226203c429f84631b4e2d042a0869304ba2fd41ea8966807300d40018065226200440338557021a0d242ba85410a7e2d0409c8463007201d4036837927ce05d402d84191afa00aa036c0030aea369c2ab806d02be01c203ad01d01a101c68ae8071190a32046018c35189a153403b8a9d177226dc123834c80e3000c038811d022a388c2f886ff1dce0b8a038c0031c3a041470f85f10dfe3b9c4b2406d8006155c63e899f1c16015c08e8e0680cf019403380630a7e1ea48ae85410096098c034806d02e201be01a8263009604341a4803f19b2319c079803d00fe1d2c41293ff015d01b60ba8069806a04340a940678006018c29f85410096098c033837927ce05d41f48d751b7a00ac20c80d680cf018c01a8263009604341a4815d007d018e2ba800280230044520806301d50196972800280c70044520805f8f52042a021c03504c6012c0868349182500fe01a8263009604341a48db28023000c0218a49002228c434589f307da00fa021c0030aae00440478a3080231ee4524800313e639e45008f49025e44fc001872101021ea44628107004202342bd87cd108214fc226801122c2294a008c63b002100fe01f80030ab625a42c78721080228042a0812f10ea4b3201fc0030e42100450089691962000c2c7856d259a30b402f8c0e80572bb401f804303762f9c07c8063089a00ac032829916ba067c09590a080cb010c5f380c115d900ae01a844d170224e422f847100ca090412a8aa700de00ac5ae4065806a2e0449c85eb05324ed44218b5d0fce)) (q (ReplayFast.packedGroup 5 0x4400c800f15da1ea406640198002002c04a8068801f093c34290c31086210441e87ef0f5e216c15282a90d7a09c402b869d001e017449d8f450b5e075402440018016025431d8007003a004406d91c1000200641398ac51672093c035831e80332fcc59d8bfb25be2bda005c00b002f30b4009400b803e030400b800700e60484005810f27d202340118e2c802f02c404480098172007a003c007016202fc04d808901720022003c011000e020400b8019067a382c0908e072172044c8b680530a02055200cc017000e2bdc0408011012a2fcc19e8029183e1f9c050841117d207e40024017800e020457b801101822fa4004833d183e02849c18bf2800f001c0768017017a022c38c86d1016600642fa85f71f9a46f4351804e8033005c04580b3017a1c6c38c80110076028c0008c6f04e601e402040178036025401d801100320004139800701be005c03c8041016602240128a1d056a15aa012c011000209cc03c804101660d8406f84490a6d005e012801100321a8c00b4025803602540088019000e03b426280552331006e01f8019800e0c9419380ed00320a2c01b801b1c220094333848f022e381a012ce031c160a2c11b8037223e025401d896f092a009445580d68037001c19280ed00320a2c01b8237064e447c07c896f092a009435a8e3b1c56355c721854d01ad006688f80b301b60224004871b0e320254072803a800f001c016828d222602cc06d808b01f236ac02580950011001e008800104e6001c04580b30032027a003c011000209cc00d8079007e025402080db000e131402b833d1c0e182c708807b21762bb42d48e0c80f7004404c806997ce14c43d48bc680af01ec29887a9015501065628b390132021a01fc011000209cc00480db1656006408180571c0d006e3518011267e466463780010036005c35a8c7d0226025425e84491c0a1254292851f1c1a38242d48090802f000400d80170c16464201dc263009601a2016d11f051a444c0598a1d0111007604d80be8013001c00e802d02220484004803b11ea014c0678e070b66023c515833d015100ee00e80070222002409080731c5a381444586b5024500b600e916d000e009c01d8121005900ee7518500805b0074013800700e638b2013c10d27cd007600e800b0061007605f8007003a186c0898109127d007607e8007800e4c0c00e80bf013602c404480e9004e043c74b916d01e1009e08e879b0235001e00e80bf0136186c71a80070196043c08e4007803a02fc30e80010162022438d8719013618ec06e85ff1c16001c99f8010800f30b4615916d000e33bc07b8dbc803b007471f84190286) (q (ReplayFast.packedGroup 4 0x11c00987dd01c2000a009c2e3065615040978583034a3e9402d80130d8a018200ac00d01ea2d74388801280131c6c38c800901b20012004c005001215ac01080090f521c6c00b871911261732000c0150001006e0ba8000803302dc0004017816a0002008c093000100360bf80008017468c000400780da0002002c00100c60014005800d000e003e0008063099600ba003c007001e03bc04b80632706098c1c68db3015e20943a58c670f5203fc03f803d19b2224c02c400f8002018c002d1a3000900360008063001a4e0c00780b91e92070c0b8817500dd003e000800d2706098c003838d012e03bc007801118ce018c6d980af104a1d2c075806d0d6236dc6258b7b01fe0212008c00100c612fc017400f80020034031800701de4e0c1c6809704c636cc05788230f2a1ea426b805102f605d40b48cd91ae6342469a81b11171003601c800b8056001e032805f02164e0c9128007025e003c00685310015003e08593830085003600085a500da013406289ad01421682005c00d12f1001e03185408003018c0058007003a032404b80e901c603ec000808b018202cc07991c10b4604142b58b41077e00dc03b4001802e001c00580e901c6007400880950002168c0078af701022fcc5f480a10b5230ba007c00b000218ec00b80070656) (ReplayFast.packedGroup 3 0x9000200140588002800b0014031801b0a81001600080070b0238dc00280ad09ad00160008004800f00040028001015a23c2002c0630061000e03180ba80030004007800280030044009800700320004004800d0f520014069856b004200cc03e82b7294e002c75280670029002e09e800b0309005600380c700e200d2006c00d01ea007a009c0010012020c002400380c6006c01385468003001c006800100ca0112000c0630012000c05d80b100021502001c53f0006029c2a0807500360352001c53f089a006431d801501ae027408091310a8201d41b3801b020e039c09e81390c8a40c4068810d1dce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31761 : (runProg 6 (evenMask 217) (s31761,get4 s31761 0) p31761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h56 h63 h64 h76 h84 h90 h106 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31761 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z781 u12 12),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1602 u127 127),Z5971,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2619,Z7672,Z2619,Z2619⟩⟩,⟨⟨Z164,Z3873,Z164,Z164⟩,⟨Z956,Z5245,Z956,Z956⟩,⟨Z1789,Z6832,Z1789,Z1789⟩,(R u62 Z2780 62)⟩,⟨⟨(R u7 Z342 7),(R Z4385 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5425,Z1129,Z1129⟩,⟨(R (R Z1972 u104 104) u110 110),Z7046,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3114⟩,⟨⟨(R u76 Z592 76),(R Z4950 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1372,(R (R Z5637 u63 63) u127 127),Z1372,Z1372⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z7436,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3725,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,(R Z5132 u84 84),Z808,Z808⟩,⟨Z1643,Z6503,Z1643,Z1643⟩,⟨Z2648,Z7717,Z2648,Z2648⟩⟩,⟨⟨Z267,(R (R Z4118 u63 63) u127 127),Z267,Z267⟩,⟨Z986,Z5293,Z986,Z986⟩,⟨(R u40 Z1824 40),Z6859,(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R Z2851 u63 63)⟩,⟨⟨(R u65 Z415 65),Z4548,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5460 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z7145,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u109 Z641 109),Z4985,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1391,Z5688,Z1391,Z1391⟩,⟨(R u109 Z2431 109),(R Z7491 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R (R (R Z5177 u63 63) u84 84) u127 127),Z864,Z864⟩,⟨(R u65 Z1692 65),Z6740,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,(R Z7764 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1075 u117 117),(R Z5320 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1852,Z6892,Z1852,Z1852⟩,(R u57 Z2939 57)⟩,⟨⟨(R u106 Z484 106),(R (R Z4690 u63 63) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1203,Z5521,Z1203,Z1203⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z7239,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,Z3339⟩,⟨⟨Z680,(R Z5043 u117 117),Z680,Z680⟩,⟨Z1484,(R (R Z5737 u63 63) u127 127),Z1484,Z1484⟩,⟨(R Z2503 u110 110),(R Z7530 u28 28),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5203 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1744,Z6789,Z1744,Z1744⟩,⟨Z2706,Z7828,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z326 71),(R Z4291 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1106,(R Z5371 u90 90),Z1106,Z1106⟩,⟨(R Z1897 u45 45),Z6983,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z576 76),(R Z4910 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u121 Z1277 121),(R (R Z5576 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,Z7271,Z2250,Z2250⟩,Z3386⟩,⟨⟨(R u7 Z723 7),(R (R Z5073 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1554,Z1554⟩,⟨Z2576,(R Z7595 u28 28),Z2576,Z2576⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z785 76),(R Z5108 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1606,Z6015,Z1606,Z1606⟩,⟨Z2629,(R Z7691 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u76 Z182 76),Z3877,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z966 u84 84),Z5253,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1794,Z6838,Z1794,Z1794⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u71 Z362 71),Z4423,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z5436,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,Z7084,Z1977,Z1977⟩,(R Z3120 u122 122)⟩,⟨⟨(R u76 Z596 76),Z4955,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1376,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1376,Z1376⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z7446 u28 28),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1652,Z6529,Z1652,Z1652⟩,⟨Z2655,(R Z7739 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z271,(R Z4131 u84 84),Z271,Z271⟩,⟨(R Z996 u28 28),Z5298,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1828,Z6867,Z1828,Z1828⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u65 Z427 65),(R Z4602 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5476 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z7156,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3317⟩,⟨⟨Z653,Z4997,Z653,Z653⟩,⟨Z1427,(R Z5694 u117 117),Z1427,Z1427⟩,⟨(R u40 Z2459 40),(R Z7502 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z876,(R (R (R Z5182 u63 63) u84 84) u127 127),Z876,Z876⟩,⟨(R u65 Z1704 65),Z6749,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2675,Z7778,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z312 7),Z4195,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1082,(R Z5341 u90 90),Z1082,Z1082⟩,⟨Z1859,Z6897,Z1859,Z1859⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z514 u12 12),(R (R Z4707 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5533 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2194,Z7244,Z2194,Z2194⟩,Z3353⟩,⟨⟨(R Z702 u110 110),(R (R Z5056 u63 63) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1495 u125 125),(R (R Z5746 u63 63) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2509 57),(R Z7578 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u90 90),Z5211,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z1752 106),(R Z6796 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7832,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4311 u63 63) u90 90) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1110,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1110,Z1110⟩,⟨Z1924,(R Z6992 u28 28),Z1924,Z1924⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5587,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2268 u12 12) u42 42),Z7288,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3413⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1574,(R (R Z5846 u63 63) u127 127),Z1574,Z1574⟩,⟨Z2585,Z7603,Z2585,Z2585⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z794,(R (R (R Z5114 u63 63) u84 84) u127 127),Z794,Z794⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6309 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z7696 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,Z5262,Z971,Z971⟩,⟨(R Z1815 u107 107),(R Z6844 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z4466 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),(R Z5445 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7119,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z620,(R (R Z4965 u63 63) u127 127),Z620,Z620⟩,⟨Z1381,Z5658,Z1381,Z1381⟩,⟨(R (R Z2370 u42 42) u45 45),Z7453,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1657,Z6713,Z1657,Z1657⟩,⟨Z2659,(R Z7746 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z291,(R (R Z4154 u84 84) u107 107),Z291,Z291⟩,⟨Z1046,(R (R Z5306 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1834,Z6884,Z1834,Z1834⟩,(R u56 (R u40 Z2884 40) 56)⟩,⟨⟨Z446,Z4654,Z446,Z446⟩,⟨(R u56 Z1189 56),(R Z5490 u117 117),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z7195,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,Z3322⟩,⟨⟨Z663,(R Z5008 u117 117),Z663,Z663⟩,⟨Z1447,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨(R u40 Z2469 40),Z7515,(R u40 Z2469 40),(R u40 Z2469 40)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z880,(R (R Z5188 u84 84) u117 117),Z880,Z880⟩,⟨Z1718,Z6757,Z1718,Z1718⟩,⟨Z2680,Z7791,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4250 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1097 u30 30),(R Z5352 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1866 u104 104),Z6906,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 Z2955 121)⟩,⟨⟨Z519,(R (R Z4730 u63 63) u127 127),Z519,Z519⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5541 u63 63) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2206,(R Z7253 u28 28),Z2206,Z2206⟩,Z3372⟩,⟨⟨(R u7 Z707 7),(R Z5060 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),(R Z5796 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2518 57),Z7586,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,Z5217,Z924,Z924⟩,⟨(R u106 Z1756 106),Z6807,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2738⟩,⟨⟨Z334,Z4325,Z334,Z334⟩,⟨Z1118,(R (R Z5404 u90 90) u117 117),Z1118,Z1118⟩,⟨Z1931,(R Z6999 u28 28),Z1931,Z1931⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u76 Z584 76),Z4931,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1341,(R (R Z5597 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u106 Z2282 106),Z7379,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3422⟩,⟨⟨(R u71 Z746 71),(R (R Z5086 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1580,Z5855,Z1580,Z1580⟩,⟨Z2602,Z7627,Z2602,Z2602⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z800,(R Z5125 u84 84),Z800,Z800⟩,⟨Z1638,Z6407,Z1638,Z1638⟩,⟨Z2644,Z7705,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3947,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z977,(R Z5279 u107 107),Z977,Z977⟩,⟨(R u40 Z1819 40),Z6849,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u56 Z2826 56)⟩,⟨⟨(R u1 Z392 1),Z4490,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R (R Z5453 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z7129 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u109 Z629 109),(R (R Z4978 u63 63) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1387,(R Z5673 u107 107),Z1387,Z1387⟩,⟨(R Z2423 u45 45),Z7470,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),Z6727,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z7752 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z295,(R Z4172 u84 84),Z295,Z295⟩,⟨Z1070,(R Z5313 u90 90),Z1070,Z1070⟩,⟨Z1838,Z6888,Z1838,Z1838⟩,(R u56 (R u40 Z2894 40) 56)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4672 u63 63) u127 127),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u56 Z1197 56),(R (R Z5498 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u57 Z2099 57),(R Z7217 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3327⟩,⟨⟨(R Z676 u30 30),Z5036,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1469 u30 30),(R (R (R Z5724 u63 63) u107 107) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2487,(R Z7524 u28 28),Z2487,Z2487⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z885,(R Z5195 u90 90),Z885,Z885⟩,⟨(R Z1736 u42 42),Z6775,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u56 Z2685 56),Z7806,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4266 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1870 u104 104),Z6948,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z545 u107 107),(R (R Z4905 u84 84) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1245 57),Z5566,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2213,Z7258,Z2213,Z2213⟩,Z3380⟩,⟨⟨(R u7 Z716 7),(R Z5068 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),(R Z7590 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨Z940,(R Z5231 u117 117),Z940,Z940⟩,⟨Z1765,Z6816,Z1765,Z1765⟩,Z2744⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4342,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1125,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1125,Z1125⟩,⟨(R u40 Z1940 40),Z7020,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u76 Z588 76),(R Z4941 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1365 u28 28),(R Z5618 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2286 76),(R Z7413 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3428⟩,⟨⟨Z758,(R (R Z5093 u84 84) u107 107),Z758,Z758⟩,⟨Z1590,(R (R Z5862 u63 63) u127 127),Z1590,Z1590⟩,⟨(R Z2610 u122 122),Z7636,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z782,(R Z5102 u84 84),Z782,Z782⟩,⟨(R Z1603 u127 127),Z5985,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2620,(R Z7688 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R Z165 u12 12),Z3874,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z958,(R (R Z5246 u63 63) u127 127),Z958,Z958⟩,⟨Z1790,Z6833,Z1790,Z1790⟩,(R u62 Z2781 62)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4418 u63 63) u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1132 7),(R Z5427 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1974 u104 104) u110 110),Z7074,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3117⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1373,(R Z5639 u117 117),Z1373,Z1373⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7440,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3727,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z5133 u84 84),Z811,Z811⟩,⟨Z1646,Z6507,Z1646,Z1646⟩,⟨Z2649,Z7728,Z2649,Z2649⟩⟩,⟨⟨Z268,(R (R Z4119 u63 63) u127 127),Z268,Z268⟩,⟨Z989,(R Z5294 u117 117),Z989,Z989⟩,⟨(R u40 Z1825 40),Z6861,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨(R u65 Z418 65),(R (R Z4551 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R Z5463 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z7148,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u109 Z644 109),(R (R Z4990 u63 63) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1392,(R Z5689 u117 117),Z1392,Z1392⟩,⟨(R (R Z2452 u107 107) u127 127),Z7494,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z866,(R Z5178 u84 84),Z866,Z866⟩,⟨(R u65 Z1695 65),Z6741,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2671 56),(R Z7765 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,(R Z5321 u90 90),Z1076,Z1076⟩,⟨Z1853,Z6893,Z1853,Z1853⟩,(R u57 Z2941 57)⟩,⟨⟨Z493,(R (R Z4691 u63 63) u127 127),Z493,Z493⟩,⟨Z1210,Z5525,Z1210,Z1210⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z7240,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,Z3341⟩,⟨⟨Z689,(R (R Z5046 u63 63) u127 127),Z689,Z689⟩,⟨Z1485,Z5738,Z1485,Z1485⟩,⟨(R (R Z2504 u104 104) u110 110),Z7548,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5206 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 Z1746 106),Z6791,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2713 u120 120),Z7829,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4294 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1107,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1107,Z1107⟩,⟨(R u109 Z1899 109),Z6984,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z577 76),(R Z4914 u84 84),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1279 121),(R (R Z5580 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,Z7274,Z2259,Z2259⟩,Z3388⟩,⟨⟨(R u7 Z725 7),(R (R Z5075 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1555,Z5838,Z1555,Z1555⟩,⟨Z2581,(R Z7596 u28 28),Z2581,Z2581⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3663,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z787,(R Z5110 u84 84),Z787,Z787⟩,⟨Z1614,Z6029,Z1614,Z1614⟩,⟨Z2632,(R Z7693 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u76 Z185 76),Z3879,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z967 u84 84),(R Z5254 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1797,(R Z6840 u28 28),Z1797,Z1797⟩,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z363 71),(R Z4434 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5437,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7088,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u76 Z597 76),Z4959,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1377,(R (R Z5652 u63 63) u127 127),Z1377,Z1377⟩,⟨(R u62 Z2362 62),(R Z7449 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),(R Z5141 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1653,(R Z6553 u28 28),Z1653,Z1653⟩,⟨Z2656,(R Z7740 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z287,(R Z4136 u84 84),Z287,Z287⟩,⟨Z1023,(R Z5299 u117 117),Z1023,Z1023⟩,⟨(R u40 Z1829 40),Z6878,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1182,Z1182⟩,⟨(R Z2024 u104 104),Z7157,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3318⟩,⟨⟨Z654,(R (R Z5001 u63 63) u127 127),Z654,Z654⟩,⟨(R u76 Z1430 76),Z5696,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2461,(R Z7512 u28 28),Z2461,Z2461⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z877,(R (R Z5183 u84 84) u117 117),Z877,Z877⟩,⟨(R Z1706 u105 105),Z6751,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u56 Z2677 56),Z7779,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z314 7),Z4229,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1083,(R Z5345 u90 90),Z1083,Z1083⟩,⟨Z1860,Z6898,Z1860,Z1860⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z515 u12 12),(R Z4716 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5535,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2196,Z7246,Z2196,Z2196⟩,Z3355⟩,⟨⟨(R Z703 u110 110),(R (R Z5057 u84 84) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1496 u125 125),(R Z5748 u117 117),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2512 57),Z7580,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5213 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u106 Z1753 106),Z6799,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7849,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4312 u63 63) u90 90) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,(R Z5397 u90 90),Z1112,Z1112⟩,⟨(R u40 Z1925 40),(R Z6993 u28 28),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z581 76),(R Z4921 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5589 u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u106 Z2279 106),Z7289,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3415⟩,⟨⟨(R u71 Z740 71),(R (R Z5081 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1577 u63 63),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2586,Z7604,Z2586,Z2586⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z795 76),(R Z5120 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1634,Z6359,Z1634,Z1634⟩,⟨Z2640,Z7698,Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3919,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z5264 u117 117),Z973,Z973⟩,⟨(R Z1816 u107 107),(R Z6845 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 Z2816 126)⟩,⟨⟨(R Z386 u104 104),(R (R Z4467 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1148 7),Z5447,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z7120,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z621 u45 45),Z4968,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1384,(R Z5659 u117 117),Z1384,Z1384⟩,⟨Z2401,Z7454,Z2401,Z2401⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R (R Z5158 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1658,Z6714,Z1658,Z1658⟩,⟨Z2660,(R Z7747 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z292,(R Z4162 u84 84),Z292,Z292⟩,⟨Z1049,(R Z5308 u117 117),Z1049,Z1049⟩,⟨(R u40 Z1835 40),Z6885,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u56 Z2885 56)⟩,⟨⟨Z457,Z4666,Z457,Z457⟩,⟨(R u56 Z1191 56),(R (R Z5493 u63 63) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z7202,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3323⟩,⟨⟨Z665,(R (R Z5011 u63 63) u127 127),Z665,Z665⟩,⟨Z1458,(R (R Z5707 u63 63) u127 127),Z1458,Z1458⟩,⟨(R u40 Z2472 40),Z7518,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z881,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z881,Z881⟩,⟨Z1724,Z6760,Z1724,Z1724⟩,⟨Z2681,Z7796,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4251 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1098 u30 30),(R (R Z5354 u90 90) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1867 u104 104),Z6916,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z522 76),(R (R Z4731 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1235,(R Z5552 u107 107),Z1235,Z1235⟩,⟨Z2207,(R Z7254 u28 28),Z2207,Z2207⟩,Z3373⟩,⟨⟨(R u7 Z710 7),(R Z5061 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1530 126),(R (R Z5798 u107 107) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2535 121),Z7587,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3860,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z926,(R Z5218 u117 117),Z926,Z926⟩,⟨Z1757,(R Z6808 u28 28),Z1757,Z1757⟩,Z2740⟩,⟨⟨(R u7 Z335 7),Z4326,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1121,(R Z5406 u90 90),Z1121,Z1121⟩,⟨(R u40 Z1935 40),Z7012,(R u40 Z1935 40),(R u40 Z1935 40)⟩,Z3071⟩,⟨⟨(R u76 Z585 76),(R Z4937 u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1358,Z5601,Z1358,Z1358⟩,⟨(R u106 (R u76 Z2283 76) 106),Z7400,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3424⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1581,(R (R Z5856 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2605,Z7630,Z2605,Z2605⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z801 76),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1640,(R Z6409 u28 28),Z1640,Z1640⟩,⟨Z2645,Z7708,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3971 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z980,(R Z5280 u107 107),Z980,Z980⟩,⟨Z1820,Z6852,Z1820,Z1820⟩,(R u56 Z2828 56)⟩,⟨⟨(R u1 Z395 1),Z4494,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1163 71),(R Z5455 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R Z7130 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3203 126)⟩,⟨⟨Z631,Z4979,Z631,Z631⟩,⟨Z1388,(R Z5674 u107 107),Z1388,Z1388⟩,⟨(R (R Z2425 u45 45) u63 63),Z7473,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨(R u65 Z854 65),(R Z5172 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1668 1),Z6731,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2666,(R Z7753 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z296,(R (R Z4175 u84 84) u117 117),Z296,Z296⟩,⟨(R Z1072 u117 117),(R Z5314 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1846,Z6889,Z1846,Z1846⟩,(R u56 (R u40 Z2897 40) 56)⟩,⟨⟨(R u106 Z473 106),Z4674,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1199,(R (R Z5502 u63 63) u127 127),Z1199,Z1199⟩,⟨(R (R Z2105 u42 42) u45 45),Z7220,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,Z3328⟩,⟨⟨(R Z677 u30 30),Z5037,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1470 u30 30),Z5732,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2490,(R Z7525 u28 28),Z2490,Z2490⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z887,(R Z5197 u90 90),Z887,Z887⟩,⟨(R Z1738 u42 42),Z6780,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2694,Z7813,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4278 u90 90) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R (R Z5364 u90 90) u107 107),Z1103,Z1103⟩,⟨Z1871,(R Z6961 u28 28),Z1871,Z1871⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u76 Z573 76),(R Z4906 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1248 57),(R Z5568 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z7261,Z2242,Z2242⟩,Z3382⟩,⟨⟨(R u7 Z719 7),(R (R Z5069 u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1542 126),(R (R Z5807 u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),(R Z7591 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3606⟩⟩,⟨⟨⟨Z160,Z3864,Z160,Z160⟩,⟨Z941,Z5240,Z941,Z941⟩,⟨Z1773,(R Z6819 u28 28),Z1773,Z1773⟩,Z2772⟩,⟨⟨(R u7 Z339 7),Z4346,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1126,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1126,Z1126⟩,⟨Z1957,Z7021,Z1957,Z1957⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u76 Z589 76),(R (R Z4943 u90 90) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1368,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1368,Z1368⟩,⟨(R u76 Z2287 76),Z7416,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3430⟩,⟨⟨Z774,(R Z5095 u84 84),Z774,Z774⟩,⟨Z1591,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1591,Z1591⟩,⟨(R Z2611 u122 122),Z7641,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z783 u12 12),(R Z5103 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1604 u127 127),Z5987,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2623,(R Z7689 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R Z166 u12 12),Z3875,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z961,Z5247,Z961,Z961⟩,⟨Z1791,Z6835,Z1791,Z1791⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4419 u63 63) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1135 7),(R (R Z5430 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u110 110),Z7075,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3118 u122 122)⟩,⟨⟨(R u76 Z594 76),Z4953,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1374,(R (R Z5642 u63 63) u127 127),Z1374,Z1374⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z7442,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3729,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R (R Z5134 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1649,Z6519,Z1649,Z1649⟩,⟨Z2651,Z7729,Z2651,Z2651⟩⟩,⟨⟨Z269,(R (R Z4126 u84 84) u90 90),Z269,Z269⟩,⟨(R Z992 u28 28),Z5296,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1826,Z6865,Z1826,Z1826⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨(R u65 Z421 65),(R Z4594 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5474 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z7151,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3306 126)⟩,⟨⟨Z646,Z4991,Z646,Z646⟩,⟨Z1393,Z5691,Z1393,Z1393⟩,⟨Z2454,Z7497,Z2454,Z2454⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z873,(R (R Z5179 u84 84) u117 117),Z873,Z873⟩,⟨(R u65 Z1698 65),Z6744,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2672 56),(R Z7766 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1077,Z1077⟩,⟨Z1854,Z6894,Z1854,Z1854⟩,(R u57 Z2942 57)⟩,⟨⟨Z506,(R (R Z4692 u63 63) u127 127),Z506,Z506⟩,⟨Z1222,Z5527,Z1222,Z1222⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z7241,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3351⟩,⟨⟨(R Z700 u110 110),(R (R Z5050 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1487,(R Z5739 u117 117),Z1487,Z1487⟩,⟨(R (R Z2506 u104 104) u110 110),Z7561,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3550⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,⟨(R Z913 u84 84),(R (R (R Z5207 u63 63) u90 90) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u106 Z1749 106),Z6793,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7830,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4306 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R (R Z5383 u90 90) u107 107),Z1108,Z1108⟩,⟨(R u109 Z1902 109),Z6988,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z578 76),(R Z4915 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2264 u12 12) u42 42),Z7276,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3390⟩,⟨⟨(R u71 Z733 71),(R (R Z5076 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1556,(R Z5839 u117 117),Z1556,Z1556⟩,⟨Z2582,Z7598,Z2582,Z2582⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z790 76),(R (R Z5111 u84 84) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6031,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2633,(R Z7694 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R Z190 u84 84),Z3881,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z968 u84 84),(R (R Z5257 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1813 u107 107),(R Z6841 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z365 71),Z4443,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7097 u28 28),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u76 Z598 76),Z4960,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1378,Z5656,Z1378,Z1378⟩,⟨(R u62 Z2364 62),(R Z7450 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R (R Z5144 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1654,(R Z6555 u28 28),Z1654,Z1654⟩,⟨Z2657,(R Z7741 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z289,(R Z4142 u84 84),Z289,Z289⟩,⟨Z1032,Z5301,Z1032,Z1032⟩,⟨(R u40 Z1830 40),Z6879,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R Z436 u105 105),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1183,Z5488,Z1183,Z1183⟩,⟨(R u40 Z2041 40),Z7189,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3319⟩,⟨⟨Z656,Z5006,Z656,Z656⟩,⟨(R u76 Z1439 76),(R (R Z5697 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u40 Z2463 40),Z7513,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z878,(R Z5185 u84 84),Z878,Z878⟩,⟨Z1712,Z6753,Z1712,Z1712⟩,⟨(R u56 Z2678 56),Z7780,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z315 7),Z4231,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R Z5346 u90 90),Z1088,Z1088⟩,⟨Z1864,Z6899,Z1864,Z1864⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1232 u120 120),Z5536,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2198,Z7247,Z2198,Z2198⟩,Z3357⟩,⟨⟨(R Z704 u110 110),(R Z5058 u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1497 u125 125),(R (R (R Z5749 u63 63) u117 117) u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2515 57),Z7581,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z5215,Z917,Z917⟩,⟨Z1754,Z6802,Z1754,Z1754⟩,⟨Z2729,Z7852,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z332 71),Z4318,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1114,Z1114⟩,⟨(R u40 Z1926 40),(R Z6994 u28 28),(R u40 Z1926 40),(R u40 Z1926 40)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z582 76),Z4922,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1312 u28 28),Z5591,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u106 Z2280 106),(R Z7322 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3417⟩,⟨⟨(R u71 Z742 71),(R (R Z5082 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1578 u63 63),(R (R Z5852 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2596,Z7614,Z2596,Z2596⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z796 76),(R Z5121 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1635,(R Z6363 u28 28),Z1635,Z1635⟩,⟨Z2642,Z7701,Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3923,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z974,Z5266,Z974,Z974⟩,⟨(R Z1817 u107 107),(R Z6846 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z2818 126)⟩,⟨⟨Z387,(R Z4478 u107 107),Z387,Z387⟩,⟨(R u7 Z1149 7),Z5449,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z7121,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z623 u45 45),Z4972,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1385,Z5661,Z1385,Z1385⟩,⟨Z2406,Z7464,Z2406,Z2406⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R (R Z5159 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,Z6720,Z1659,Z1659⟩,⟨Z2661,(R Z7750 u28 28),Z2661,Z2661⟩⟩,⟨⟨Z293,(R Z4165 u84 84),Z293,Z293⟩,⟨Z1050,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1050,Z1050⟩,⟨(R u40 Z1836 40),Z6886,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u56 (R u40 Z2888 40) 56)⟩,⟨⟨(R Z461 u12 12),(R (R Z4670 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1193,Z5494,Z1193,Z1193⟩,⟨(R u40 Z2052 40),Z7204,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z3324⟩,⟨⟨Z667,(R Z5023 u107 107),Z667,Z667⟩,⟨Z1461,(R Z5719 u107 107),Z1461,Z1461⟩,⟨(R Z2477 u64 64),Z7520,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3824,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R (R (R Z5192 u63 63) u84 84) u127 127),Z882,Z882⟩,⟨(R Z1734 u42 42),Z6768,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u56 Z2683 56),Z7799,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4254 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1100 u30 30),(R Z5356 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1868,Z6935,Z1868,Z1868⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z525 76),(R (R Z4732 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1239 57),(R (R Z5555 u107 107) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,(R Z7255 u28 28),Z2210,Z2210⟩,Z3375⟩,⟨⟨(R u7 Z713 7),(R Z5066 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1535 126),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2541 121),(R Z7588 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z5220,Z935,Z935⟩,⟨(R u106 Z1758 106),Z6811,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2741⟩,⟨⟨(R u7 Z336 7),Z4327,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1123,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1123,Z1123⟩,⟨(R u40 Z1937 40),Z7015,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u76 Z586 76),(R Z4939 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1363 u28 28),(R Z5604 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z7401 u28 28),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3425⟩,⟨⟨(R u71 Z749 71),(R Z5090 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1582,(R Z5858 u117 117),Z1582,Z1582⟩,⟨(R Z2607 u122 122),Z7631,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z802 76),(R (R Z5129 u84 84) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1641,(R Z6411 u28 28),Z1641,Z1641⟩,⟨Z2646,Z7714,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4062,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,(R (R (R Z5284 u63 63) u107 107) u127 127),Z982,Z982⟩,⟨Z1822,Z6853,Z1822,Z1822⟩,(R u56 Z2831 56)⟩,⟨⟨(R u1 Z396 1),Z4506,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),Z5457,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),(R Z7135 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u109 Z632 109),Z4980,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1389,(R (R Z5676 u107 107) u117 117),Z1389,Z1389⟩,⟨(R Z2426 u63 63),Z7485,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z5173 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),Z6733,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2667 56),(R Z7757 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z298,(R (R Z4176 u84 84) u117 117),Z298,Z298⟩,⟨(R Z1073 u117 117),(R Z5316 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1847,Z6890,Z1847,Z1847⟩,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4679 u117 117),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u56 Z1200 56),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u106 Z2177 106),Z7223,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3333⟩,⟨⟨(R Z678 u30 30),(R Z5038 u117 117),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1472 u30 30),(R Z5734 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7527 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,(R Z5201 u90 90),Z897,Z897⟩,⟨(R u106 Z1740 106),(R Z6783 u28 28),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2695,Z7817,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z324 71),(R Z4289 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1104,(R Z5366 u90 90),Z1104,Z1104⟩,⟨(R Z1893 u45 45),Z6969,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u76 Z574 76),(R Z4907 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z1274 121),(R (R Z5571 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,Z7262,Z2247,Z2247⟩,Z3384⟩,⟨⟨(R u7 Z720 7),(R Z5071 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1546 126),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,(R Z7593 u28 28),Z2560,Z2560⟩,Z3609⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3866,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z942,Z5241,Z942,Z942⟩,⟨Z1787,(R Z6829 u28 28),Z1787,Z1787⟩,(R u62 (R u56 Z2774 56) 62)⟩,⟨⟨(R u7 Z340 7),(R Z4355 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1127,Z5420,Z1127,Z1127⟩,⟨Z1969,Z7036,Z1969,Z1969⟩,Z3104⟩,⟨⟨(R u76 Z590 76),(R Z4945 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1369,Z5632,Z1369,Z1369⟩,⟨(R u76 Z2288 76),(R Z7434 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3441⟩,⟨⟨(R Z779 u12 12),(R Z5096 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1600,(R (R Z5868 u63 63) u127 127),Z1600,Z1600⟩,⟨(R Z2612 u122 122),(R Z7650 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z784 u12 12),(R (R Z5106 u84 84) u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1605 u127 127),(R Z5991 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2625,(R Z7690 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u76 Z178 76),Z3876,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z964 u84 84),Z5251,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1792,Z6837,Z1792,Z1792⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R u71 Z361 71),Z4422,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z5432,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z7081,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u76 Z595 76),Z4954,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1375,(R (R Z5646 u63 63) u127 127),Z1375,Z1375⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7444 u28 28),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z5136 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1650,Z6527,Z1650,Z1650⟩,⟨Z2652,(R Z7737 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z270,(R Z4130 u84 84),Z270,Z270⟩,⟨(R Z995 u28 28),(R (R Z5297 u63 63) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1827,Z6866,Z1827,Z1827⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨(R u65 Z424 65),(R Z4598 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5475 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z7154,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z652,Z4995,Z652,Z652⟩,⟨(R u76 Z1426 76),(R (R Z5692 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u40 Z2456 40),Z7499,(R u40 Z2456 40),(R u40 Z2456 40)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z875,(R Z5181 u84 84),Z875,Z875⟩,⟨(R u65 Z1701 65),Z6745,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2673 56),(R Z7768 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4191 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1079,Z1079⟩,⟨Z1858,Z6895,Z1858,Z1858⟩,(R u57 Z2944 57)⟩,⟨⟨Z512,(R (R Z4706 u63 63) u127 127),Z512,Z512⟩,⟨(R Z1229 u84 84),(R (R Z5531 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z7242,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3352⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1490,(R (R Z5742 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2507,(R Z7568 u28 28),Z2507,Z2507⟩,Z3563⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,⟨(R (R Z914 u84 84) u90 90),Z5208,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1750,Z6795,Z1750,Z1750⟩,⟨(R (R Z2715 u84 84) u120 120),Z7831,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4310 u63 63) u90 90) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1109,(R (R Z5384 u90 90) u107 107),Z1109,Z1109⟩,⟨(R Z1920 u117 117),Z6990,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z579 76),(R (R Z4917 u84 84) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1282 u90 90),(R (R Z5586 u63 63) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2266 u12 12) u42 42),Z7277,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3412⟩,⟨⟨(R u71 Z736 71),(R (R Z5077 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1564,(R (R Z5842 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2584,Z7602,Z2584,Z2584⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z791 76),(R Z5113 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6155,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2634,(R Z7695 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3899,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5261,Z969,Z969⟩,⟨Z1814,(R Z6842 u28 28),Z1814,Z1814⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z366 71),Z4450,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z5443,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z7100,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z599,(R Z4962 u117 117),Z599,Z599⟩,⟨Z1379,Z5657,Z1379,Z1379⟩,⟨(R u62 Z2368 62),(R Z7451 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z5146 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1655,(R Z6559 u28 28),Z1655,Z1655⟩,⟨Z2658,(R Z7744 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z290,(R Z4146 u84 84),Z290,Z290⟩,⟨Z1044,(R (R Z5302 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u40 Z1831 40),Z6883,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u56 (R u40 Z2881 40) 56)⟩,⟨⟨Z440,Z4650,Z440,Z440⟩,⟨Z1187,Z5489,Z1187,Z1187⟩,⟨(R u56 (R u40 Z2042 40) 56),Z7191,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,Z3321⟩,⟨⟨Z657,Z5007,Z657,Z657⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5701 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u40 Z2465 40),Z7514,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z879,(R (R (R Z5186 u63 63) u84 84) u127 127),Z879,Z879⟩,⟨Z1715,(R Z6754 u28 28),Z1715,Z1715⟩,⟨(R u56 Z2679 56),Z7781,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4239 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1089,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1089,Z1089⟩,⟨(R Z1865 u104 104),Z6900,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5540,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2200,(R Z7250 u28 28),Z2200,Z2200⟩,Z3359⟩,⟨⟨Z705,(R Z5059 u84 84),Z705,Z705⟩,⟨(R Z1498 u125 125),(R (R Z5752 u63 63) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2516 57),Z7584,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z5216,Z919,Z919⟩,⟨(R u106 Z1755 106),Z6804,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2735⟩,⟨⟨(R u71 Z333 71),Z4322,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1115,(R Z5403 u90 90),Z1115,Z1115⟩,⟨(R u40 Z1928 40),(R Z6997 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z583 76),Z4925,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5594 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z7353 u28 28),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3420⟩,⟨⟨(R u71 Z745 71),(R (R Z5083 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1579 u63 63),(R Z5853 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2598,Z7615,Z2598,Z2598⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),(R (R Z5123 u84 84) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1637,Z6395,Z1637,Z1637⟩,⟨Z2643,Z7703,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3939 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R (R Z5267 u63 63) u127 127),Z976,Z976⟩,⟨Z1818,(R Z6847 u28 28),Z1818,Z1818⟩,Z2825⟩,⟨⟨(R u1 Z389 1),Z4486,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5450 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z7126,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R Z625 u45 45),Z4973,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1386,(R (R Z5662 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2408,Z7467,Z2408,Z2408⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R (R Z5160 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),Z6724,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R Z7751 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z294,(R Z4166 u84 84),Z294,Z294⟩,⟨Z1054,(R (R Z5312 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u40 Z1837 40),Z6887,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u56 (R u40 Z2890 40) 56)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4671 u63 63) u127 127),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u56 Z1195 56),(R Z5495 u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u57 Z2097 57),Z7216,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3326⟩,⟨⟨Z670,(R (R (R Z5028 u63 63) u107 107) u127 127),Z670,Z670⟩,⟨Z1464,(R (R Z5721 u107 107) u117 117),Z1464,Z1464⟩,⟨Z2486,Z7521,Z2486,Z2486⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3825,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z884,(R Z5193 u90 90),Z884,Z884⟩,⟨Z1735,Z6772,Z1735,Z1735⟩,⟨(R u56 Z2684 56),Z7802,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4262 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1101 u30 30),(R Z5358 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1869 u104 104),Z6945,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z531,(R Z4904 u84 84),Z531,Z531⟩,⟨(R u57 Z1242 57),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R Z7256 u28 28),Z2212,Z2212⟩,Z3376⟩,⟨⟨(R u7 Z714 7),(R Z5067 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1536 126),(R (R Z5803 u107 107) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2542 121),(R Z7589 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R (R Z5221 u63 63) u127 127),Z938,Z938⟩,⟨Z1761,Z6814,Z1761,Z1761⟩,Z2743⟩,⟨⟨(R u7 Z337 7),(R Z4334 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1124,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1124,Z1124⟩,⟨(R u40 Z1939 40),Z7018,(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u76 Z587 76),(R Z4940 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1364 u28 28),(R (R Z5607 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,Z7408,Z2285,Z2285⟩,Z3427⟩,⟨⟨(R u71 Z751 71),(R Z5091 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1585,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1585,Z1585⟩,⟨(R Z2608 u122 122),(R Z7633 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z803 76),(R Z5131 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1642,(R Z6495 u28 28),Z1642,Z1642⟩,⟨Z2647,Z7716,Z2647,Z2647⟩⟩,⟨⟨Z247,Z4079,Z247,Z247⟩,⟨Z983,Z5292,Z983,Z983⟩,⟨(R u40 Z1823 40),Z6856,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u56 Z2832 56)⟩,⟨⟨(R u1 Z398 1),(R (R Z4510 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5458,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z7138,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u109 Z635 109),Z4984,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1390,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1390,Z1390⟩,⟨(R u109 Z2429 109),Z7490,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R Z5176 u84 84),Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z6738 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R Z7763 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z304 7),(R Z4182 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1074 u117 117),(R (R Z5318 u90 90) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1848,(R Z6891 u28 28),Z1848,Z1848⟩,(R u57 Z2938 57)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4686,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u56 Z1202 56),(R (R Z5508 u63 63) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R Z7238 u28 28),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122)⟩,Z3335⟩,⟨⟨Z679,(R (R Z5041 u63 63) u127 127),Z679,Z679⟩,⟨Z1475,Z5736,Z1475,Z1475⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7529 u28 28),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R Z5202 u90 90),Z909,Z909⟩,⟨(R u106 Z1743 106),Z6786,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2700,Z7827,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z325 71),(R Z4290 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R Z5367 u90 90),Z1105,Z1105⟩,⟨Z1894,(R Z6982 u28 28),Z1894,Z1894⟩,Z3018⟩,⟨⟨(R u76 Z575 76),(R Z4909 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u121 Z1276 121),(R Z5573 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,Z7264,Z2248,Z2248⟩,Z3385⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1553,Z1553⟩,⟨Z2570,(R Z7594 u28 28),Z2570,Z2570⟩,Z3610⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3868,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z943,(R Z5243 u117 117),Z943,Z943⟩,⟨Z1788,Z6831,Z1788,Z1788⟩,(R u62 Z2777 62)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4366 u63 63) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1128,Z5424,Z1128,Z1128⟩,⟨(R (R Z1971 u104 104) u110 110),Z7042,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z3106⟩,⟨⟨(R u76 Z591 76),(R Z4946 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1370,(R Z5634 u117 117),Z1370,Z1370⟩,⟨(R u109 Z2336 109),Z7435,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3443⟩,⟨⟨(R Z780 u12 12),(R Z5097 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1601 u127 127),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2613,Z7665,Z2613,Z2613⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31761 ok31761)
