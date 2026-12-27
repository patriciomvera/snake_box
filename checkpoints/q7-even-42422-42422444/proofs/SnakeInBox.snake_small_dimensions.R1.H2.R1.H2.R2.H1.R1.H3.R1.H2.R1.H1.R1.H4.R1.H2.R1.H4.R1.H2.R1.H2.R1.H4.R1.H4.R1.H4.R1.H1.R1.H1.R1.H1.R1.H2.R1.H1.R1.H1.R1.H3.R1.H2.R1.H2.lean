import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s32571 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 1044946176573243466) (lf 90117)) (node (lf 14966579351) (lf 105563317338136) (lf 14966579351) (lf 14966579351)) (node (lf 46734143692867) (lf 8634085149367948017748) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076843046387410583718) (lf 8560036929110215540756) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7379382255801213173892) (lf 981868290979348504) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6912598055) (lf 9150566931048665137180) (lf 6912598055) (lf 6912598055)) (node (lf 981897982089117834) (lf 6493884492663606050824) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 7674737329858134196246) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 119852807651339) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 9150539918246993887276) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 127552476479496) (lf 6107586579) (lf 6107586579)) (node (lf 3514795) (lf 909828290536620064) (lf 3514795) (lf 3514795))) (node (node (lf 88520954912905) (lf 14630469643) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104749883086422042) (lf 128655343566906) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114603743) (lf 12349177868) (lf 17114603743) (lf 17114603743)) (node (lf 3440941) (lf 12349390886) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335435) (lf 3342703) (lf 8191264200311683235902) (lf 1335435)) (node (lf 87046201075363972919787536) (lf 9150566928849641881624) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630151012419) (lf 136354072559706) (lf 56630151012419) (lf 56630151012419)) (node (lf 59930564976683) (lf 7453340371076686266388) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 42333143932933) (lf 954848888546885643) (lf 42333143932933) (lf 42333143932933)) (node (lf 10920940892388331929636) (lf 864793387331960872) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12249124497688531386380) (lf 8781316786604770230280) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523800679) (lf 828750302701420570) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 1008908580441292858) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 1116994970222805044) (lf 16040583343) (lf 16040583343)) (node (lf 14967005383) (lf 7231799293808627335180) (lf 14967005383) (lf 14967005383)) (node (lf 3244303) (lf 8191264183819008819232) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 15435874315) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341807) (lf 119859653066816) (lf 4228341807) (lf 4228341807)) (node (lf 123710025113761) (lf 8781695091172493295628) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424567) (lf 127554489745446) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 8560226107782356140102) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 8633850931400998748188) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 40136939708425) (lf 139654620758136) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315497005) (lf 114359142055956) (lf 7315497005) (lf 7315497005))) (node (node (lf 647185) (lf 5100601355) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 15033172008) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 7453223270889304653832) (lf 14966989007) (lf 14966989007)) (node (lf 136905708339384) (lf 7453277323980437848090) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 46732801122309) (lf 1144019866924613643) (lf 46732801122309) (lf 46732801122309)) (node (lf 105564995960976) (lf 1117009263874179124) (lf 105564995960976) (lf 105564995960976)) (node (lf 50033349713947) (lf 6051252709085342334988) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 7305703376888051138596) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 17046790270) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019321196232862) (lf 9150566955237920948296) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15772442819) (lf 7453178241490100633620) (lf 15772442819) (lf 15772442819)) (node (lf 3522881) (lf 936849889374634032) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 83571943604235) (lf 1237127) (lf 1237127)) (node (lf 15235080355) (lf 8633941003393546321948) (lf 15235080355) (lf 15235080355)) (node (lf 128106595131529) (lf 111063023394890) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452463) (lf 7453223278585886048278) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695903) (lf 981879286095626284) (lf 1695903) (lf 1695903)) (node (lf 59926672416781) (lf 105564659515436) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750363153) (lf 882806691161735176) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773386943) (lf 7305649331493499338784) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256524826167014998022) (lf 128652189450316) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7986470935) (lf 864793388137316410) (lf 7986470935) (lf 7986470935)) (node (lf 1794205) (lf 7674593209172499939340) (lf 1794205) (lf 1794205)) (node (lf 3309861) (lf 111061680865316) (lf 3309861) (lf 3309861))) (node (node (lf 2214846491) (lf 10200875032) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1053965465221333068) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 8560009907512451268628) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375445) (lf 909831590682116158) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3408231) (lf 1071971072872398928) (lf 286731)) (node (lf 35736342749213) (lf 1035911484024651800) (lf 35736342749213) (lf 35736342749213)) (node (lf 117111478853827) (lf 128657088397396) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500755017) (lf 7453250299084138692628) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1138699) (lf 1116976279532273688) (lf 1138699) (lf 1138699)) (node (lf 126455045701766) (lf 9150593952646429409308) (lf 126455045701766) (lf 126455045701766)) (node (lf 8634058124478159274122) (lf 5682263782215928414216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 111060741341206) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 1105972) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 9150566939844758159404) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 6124985642184786214924) (lf 1794259) (lf 1794259)) (node (lf 3211529) (lf 7453340377673756033056) (lf 3211529) (lf 3211529))) (node (node (lf 6789122479188201341064) (lf 1117012563684425818) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 102816351084699) (lf 8633977051981774651456) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070879) (lf 7453367388276404027404) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 7305793449980110340134) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3424627) (lf 8560226103384309628990) (lf 1597603)) (node (lf 123708011454623) (lf 126454038577176) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736546106338197510) (lf 128657893703776) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261609002) (lf 7453367392674450538516) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 81000834017446539126980612) (lf 1035913685531148316) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 1053947873035026472) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 5903651732698609958920) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 7453205266386399789082) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1116994971229945914) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 1008916274136809524) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966907031) (lf 6051225687487578062860) (lf 14966907031) (lf 14966907031)) (node (lf 3178773) (lf 8560226086891635212320) (lf 3178773) (lf 3178773))) (node (node (lf 102814874558611) (lf 1144040758518464614) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 9371954901322555981888) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181492323) (lf 6272568606372032331796) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 7453277332776530870314) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 8781695123058330501190) (lf 10000375941)) (node (lf 1335331) (lf 1035913683047710748) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 747674512212148236) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 130851816718356) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187979) (lf 116557561364520) (lf 1187979) (lf 1187979)) (node (lf 8633913991695816810634) (lf 16643981352) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714443) (lf 7010510420318724866056) (lf 16040714443) (lf 16040714443)) (node (lf 1007723) (lf 12349292570) (lf 1007723) (lf 1007723))) (node (node (lf 117108257235091) (lf 13422878792) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 14630469684) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 7010483400919983849484) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3391773) (lf 855785095276511268) (lf 3391773) (lf 3391773))) (node (node (lf 1279038238836817932) (lf 6346382606463792283672) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028256) (lf 128656283091016) (lf 175926223028256) (lf 175926223028256)) (node (lf 15235326117) (lf 8781343814799604269076) (lf 15235326117) (lf 15235326117)) (node (lf 3211591) (lf 1071957878195994672) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666164741) (lf 83571943735320) (lf 22541666164741) (lf 22541666164741)) (node (lf 1351717) (lf 900805692481929244) (lf 1351717) (lf 1351717)) (node (lf 1044945627757707400) (lf 909831586588475454) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1144045712696787118) (lf 7453250300183650320406) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1140957193) (lf 1116987274648551468) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 109962706092076) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 12349145096) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203706269886) (lf 7453232291282698944544) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1253401) (lf 136348502523980) (lf 1253401) (lf 1253401)) (node (lf 136902151184537) (lf 109963645616186) (lf 136902151184537) (lf 136902151184537)) (node (lf 123159933780124) (lf 7010528436916257636364) (lf 123159933780124) (lf 123159933780124)) (node (lf 3260711) (lf 6494019617145101828134) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 8043555118842196099096) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 15435874380) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118569510) (lf 7010501419716539875348) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3490133) (lf 891820490707484740) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1071984267011932264) (lf 1138821)) (node (lf 35736342732817) (lf 8486457120597125791768) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111478853765) (lf 9372062998708729348180) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712016103) (lf 96766955749396) (lf 16712016103) (lf 16712016103))) (node (node (lf 614411) (lf 85764591550475) (lf 614411) (lf 614411)) (node (lf 22542605918217) (lf 136349911810076) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 6493920521460625080328) (lf 59928551710789) (lf 59928551710789)) (node (lf 135255098540210) (lf 114359276273686) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7674638256168252833928) (lf 136348770959412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 126455380754476) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685304900) (lf 7231790286609372577804) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3178765) (lf 7453367399271520305184) (lf 3178765) (lf 3178765))) (node (node (lf 828750302635278472) (lf 15033491552) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 102816283967642) (lf 1035933474257207360) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 8560181039900245147660) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 108862791794726) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 111063828348996) (lf 1409359877)) (node (lf 106113677893777) (lf 139648178307096) (lf 106113677893777) (lf 106113677893777)) (node (lf 13893181639) (lf 9372063005305799114848) (lf 13893181639) (lf 13893181639)) (node (lf 131407411765419) (lf 7453376399873705295892) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 10470121500) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 622632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 7453178234893030866952) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 6272631660065350516762) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 981890277923356683) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 128649974612020) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122059885166742) (lf 7010456379322219577356) (lf 122059885166742) (lf 122059885166742)) (node (lf 3211543) (lf 828753601907441700) (lf 3211543) (lf 3211543))) (node (node (lf 6862900449933387776138) (lf 1117021359777448042) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200686117023) (lf 139650862661696) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181459491) (lf 8781325800401094754324) (lf 7181459491) (lf 7181459491)) (node (lf 3211583) (lf 909828291207708714) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 127556905664586) (lf 13221666949)) (node (lf 3422871587) (lf 1144000075715215388) (lf 3422871587) (lf 3422871587)) (node (lf 114912455614661) (lf 909811794976522266) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438291535) (lf 6272586621870053474326) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695889) (lf 1105960) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 954857684640104492) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 91268592222216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 208915397509228) (lf 7674755346455666966554) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 702645114753925252) (lf 1117002667811340360) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12550824083) (lf 15435874356) (lf 12550824083) (lf 12550824083)) (node (lf 14698569883) (lf 7674566187574735667212) (lf 14698569883) (lf 14698569883)) (node (lf 3522845) (lf 999900283352629284) (lf 3522845) (lf 3522845))) (node (node (lf 10537361557) (lf 85772107743256) (lf 10537361557) (lf 10537361557)) (node (lf 106115691323553) (lf 9372062992111659581512) (lf 106115691323553) (lf 106115691323553)) (node (lf 127558517031076) (lf 6493974571253223391252) (lf 127558517031076) (lf 127558517031076)) (node (lf 3457353) (lf 7674737344151785357360) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79790579942186610048679940) (lf 83572212269080) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10773096719422698307588) (lf 10469605404) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 50033081294923) (lf 13959651408) (lf 50033081294923) (lf 50033081294923)) (node (lf 958547) (lf 936849887629803542) (lf 958547) (lf 958547))) (node (node (lf 2214731785) (lf 105557411659787) (lf 2214731785) (lf 2214731785)) (node (lf 96768634470564) (lf 1053936877918847020) (lf 96768634470564) (lf 96768634470564)) (node (lf 123159329751184) (lf 107761266884616) (lf 123159329751184) (lf 123159329751184)) (node (lf 3195139) (lf 7305676353091263610912) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 1053958870097805396) (lf 18143619751945) (lf 18143619751945)) (node (lf 136352328261784) (lf 116560715481146) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332690034719) (lf 828759097855049740) (lf 53332690034719) (lf 53332690034719)) (node (lf 3457321) (lf 7305703377987562766374) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 1035911484024455192) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1144042956669141068) (lf 13624729795) (lf 13624729795)) (node (lf 135805726957799) (lf 8781388850795878055956) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440987) (lf 909835988728627270) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 7674737351848366751806) (lf 1204359)) (node (lf 53330676293649) (lf 9371900836136794882072) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 126458467762266) (lf 1630279) (lf 1630279)) (node (lf 136355080093896) (lf 936849887495585812) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1663115) (lf 85771235524636) (lf 1663115) (lf 1663115)) (node (lf 57727112241161) (lf 1116987273641295912) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 7453151213295266594824) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023543) (lf 8781695096670051434518) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 954865384644313146) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 9371999926323713490988) (lf 12819226795) (lf 12819226795)) (node (lf 14295916741) (lf 81373255860236) (lf 14295916741) (lf 14295916741)) (node (lf 3293453) (lf 108862389141536) (lf 3293453) (lf 3293453))) (node (node (lf 50031738724379) (lf 1117015862219309152) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244527) (lf 8634031095177303195712) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457250336) (lf 8560199054298754662412) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3506485) (lf 8781559997477323096102) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 111063962566726) (lf 2483134469)) (node (lf 123708011454617) (lf 1116978477548240924) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503843527) (lf 139653412798566) (lf 15503843527) (lf 15503843527)) (node (lf 129207784521898) (lf 111060607123476) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 774704907278172292) (lf 1144000075715018763) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 129204361732267) (lf 1117009263874179112) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 87970057289736) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161204) (lf 7453232287984164061210) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 29139004497941) (lf 12885426187) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766673) (lf 1008922871206674484) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568218308758) (lf 7674539165976971395084) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3408153) (lf 7010528450110397169700) (lf 3408153) (lf 3408153))) (node (node (lf 8043618172539877081226) (lf 16643981323) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019871287689390) (lf 116561655005256) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1859747) (lf 828747003763834900) (lf 1859747) (lf 1859747)) (node (lf 3375425) (lf 111062083518506) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3441023) (lf 127557308317776) (lf 188423)) (node (lf 12013838499) (lf 102265050841116) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 936839990213214246) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411994799) (lf 7674566193072293806102) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302663) (lf 136348770959400) (lf 1302663) (lf 1302663)) (node (lf 59926403964965) (lf 8633913990591875072044) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 828759097586614280) (lf 53331750412361) (lf 53331750412361)) (node (lf 14093884496544902529086) (lf 8560226083593100328986) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 954848893111279748) (lf 116557561364556) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11363716796102272647188) (lf 1144042956669141044) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 120410684874907) (lf 7674584201973245181964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277089) (lf 7453367401470543560740) (lf 3277089) (lf 3277089))) (node (node (lf 10805813389) (lf 837753097467265048) (lf 10805813389) (lf 10805813389)) (node (lf 106115624206496) (lf 1117009263874179148) (lf 106115624206496) (lf 106115624206496)) (node (lf 57731273482279) (lf 7305631310497920057364) (lf 57731273482279) (lf 57731273482279)) (node (lf 3457357) (lf 114361021104176) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605869320014209030) (lf 83572212465688) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 2751782947) (lf 116558702215196) (lf 2751782947) (lf 2751782947)) (node (lf 99739700883462732043010058) (lf 5682227753418909384712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007699) (lf 104463671476246) (lf 1007699) (lf 1007699))) (node (node (lf 5436088337) (lf 116557292929076) (lf 5436088337) (lf 5436088337)) (node (lf 96768634421388) (lf 8043735273822407524396) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107603027) (lf 111059801817096) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 96767761055776) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462613) (lf 1144030862645379156) (lf 101715094462613) (lf 101715094462613)) (node (lf 32439015923739) (lf 119859250413626) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357382577569822) (lf 855785093665898508) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260715) (lf 855785095410728998) (lf 3260715) (lf 3260715))) (node (node (lf 10671579287) (lf 1143997876691959832) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8634058127770183745620) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 7305658332095684329492) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244383) (lf 1071965575314260038) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 13960151120) (lf 155653)) (node (lf 14966841503) (lf 9150449835259330035736) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128323) (lf 123159530176596) (lf 46734412128323) (lf 46734412128323)) (node (lf 9076870068535266164902) (lf 8781397857995132813332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900799099506311300) (lf 1008889888475185176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88859811084653856798556166) (lf 8486511165991677591580) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 7453115184498247565320) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 111830139851395718072385586) (lf 108861718052886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940557) (lf 119856096297012) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 9371900847131911159852) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 130851011411976) (lf 1745107) (lf 1745107)) (node (lf 3547567) (lf 936849888300892192) (lf 3547567) (lf 3547567))) (node (node (lf 101715631349909) (lf 1117012562409111559) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911276715) (lf 136351925076026) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862863) (lf 1044936278015803404) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457325) (lf 1044936279760633894) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597579) (lf 3482023) (lf 8560199081786545356862) (lf 1597579)) (node (lf 88521357631641) (lf 8634085116382599184408) (lf 88521357631641) (lf 88521357631641)) (node (lf 12027628456416746422278) (lf 139652607492186) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076801099) (lf 104463537258516) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 42334217805837) (lf 954848892238331932) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940888539839889416) (lf 1053944574500093992) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 12249124496039062568972) (lf 6272568599774962565128) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1040503) (lf 7010483408616565243930) (lf 1040503) (lf 1040503))) (node (node (lf 14161191059) (lf 1035930177937129530) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 105558217064500) (lf 1450033) (lf 1450033)) (node (lf 14967005335) (lf 7453160222693544607756) (lf 14967005335) (lf 14967005335)) (node (lf 3260687) (lf 8560199065293870940192) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 15436177510) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341791) (lf 8634085138372831739968) (lf 4228341791) (lf 4228341791)) (node (lf 15101206689) (lf 5682272796012252938260) (lf 15101206689) (lf 15101206689)) (node (lf 3522871) (lf 130853024677926) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 8781587036667273412678) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 94568469331996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874311) (lf 630578722877046792) (lf 57729796874311) (lf 57729796874311)) (node (lf 1639370194860736556) (lf 8781587009179482718228) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 385035) (lf 9328754728) (lf 385035) (lf 385035)) (node (lf 129205167022243) (lf 15435874344) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 90169080578056) (lf 16040730831) (lf 16040730831)) (node (lf 16712122552) (lf 855785094605422618) (lf 16712122552) (lf 16712122552))) (node (node (lf 83417800140907063963435012) (lf 1144019867797536832) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105564995944592) (lf 1144030862041055284) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844703002698) (lf 6125039685380314759180) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277083) (lf 7453277329477995986980) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 1144050653854679160) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 7674539170375017906196) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 12349472816) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 9060319243) (lf 1368199) (lf 1368199)) (node (lf 12013887651) (lf 105563585773596) (lf 12013887651) (lf 12013887651)) (node (lf 128107132035209) (lf 111063023444042) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983758) (lf 91269531746326) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1695919) (lf 11543085063) (lf 1695919) (lf 1695919)) (node (lf 11068262641749675245580) (lf 9371810775139363586092) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 101553310987325458780586000) (lf 891813890416492552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140204243271902) (lf 7453223284083444187168) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10268893331) (lf 1105996) (lf 10268893331) (lf 10268893331)) (node (lf 1396180759832051750) (lf 7822284280641524072506) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1843413) (lf 91268860657676) (lf 1843413) (lf 1843413)) (node (lf 3162407) (lf 114360215797796) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 774702702281457688) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 15033172044) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 6125057704176870785044) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 12752191550) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 15570763880) (lf 286739)) (node (lf 53330676293663) (lf 1053925882802569240) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490495683) (lf 9150639019429028773972) (lf 13490495683) (lf 13490495683)) (node (lf 66527500754985) (lf 93468420816916) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 106507) (lf 1143997877296545816) (lf 106507) (lf 106507)) (node (lf 126455515504774) (lf 126454307012636) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535388921925) (lf 5903624711100845686792) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 8191264178321450680342) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 425995) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 8634085127377715462188) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 6272559594774731063308) (lf 1728707) (lf 1728707)) (node (lf 3227913) (lf 7674701306558673305632) (lf 3227913) (lf 3227913))) (node (node (lf 720660063086346376) (lf 1144034160575987723) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466155454634) (lf 109964048269376) (lf 104466155454634) (lf 104466155454634)) (node (lf 17114587343) (lf 107761535320076) (lf 17114587343) (lf 17114587343)) (node (lf 3211569) (lf 107763280150566) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3473779) (lf 130854635290686) (lf 7158066364012550996100)) (node (lf 88521223381137) (lf 128653061865496) (lf 88521223381137) (lf 88521223381137)) (node (lf 113812943986883) (lf 9150639026026098540640) (lf 113812943986883) (lf 113812943986883)) (node (lf 109412288167125515646877738) (lf 7674728321559367811092) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 81000834017453136398098442) (lf 1053928084040663068) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827831894059) (lf 12885426216) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 6051225685288554807304) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 7674566195271317061658) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 1144016568389681163) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605737) (lf 13422362676) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577716375) (lf 6125012663782550487052) (lf 16577716375) (lf 16577716375)) (node (lf 3195157) (lf 127554087092256) (lf 3195157) (lf 3195157))) (node (node (lf 120409073885339) (lf 15704342535) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 126456722931776) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913024067) (lf 7010438369321756573716) (lf 6913024067) (lf 6913024067)) (node (lf 3473723) (lf 96768432144426) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 114362765934666) (lf 11074117765)) (node (lf 2617548835) (lf 1053928081825628188) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 936825696562053132) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076833839) (lf 8560289130689348747284) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187975) (lf 119856096297000) (lf 1187975) (lf 1187975)) (node (lf 8633913990596238000266) (lf 17046683688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972615) (lf 7305658325498614562824) (lf 14966972615) (lf 14966972615)) (node (lf 1007707) (lf 1044936278955327514) (lf 1007707) (lf 1007707))) (node (node (lf 86321931657349) (lf 13422362635) (lf 86321931657349) (lf 86321931657349)) (node (lf 483379) (lf 1117012562409111604) (lf 483379) (lf 483379)) (node (lf 14967070923) (lf 7231844329804901122060) (lf 14967070923) (lf 14967070923)) (node (lf 3440925) (lf 909828290805055524) (lf 3440925) (lf 3440925))) (node (node (lf 1279039888305586188) (lf 7379400274593406222360) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926222913568) (lf 9150639012831959007304) (lf 175926222913568) (lf 175926222913568)) (node (lf 15637979301) (lf 6051252713483388846100) (lf 15637979301) (lf 15637979301)) (node (lf 3227975) (lf 7305793455477668479024) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40134925950981) (lf 83572212170776) (lf 40134925950981) (lf 40134925950981)) (node (lf 29139809902627) (lf 7822320292945868685340) (lf 29139809902627) (lf 29139809902627)) (node (lf 1044949476249747592) (lf 936853184352747582) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1144045712428351662) (lf 93468555034646) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 9150485875051465343020) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159329751240) (lf 1044936277747367944) (lf 123159329751240) (lf 123159329751240)) (node (lf 1148553160883421374) (lf 7674593220167616217120) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143619768341) (lf 136348770959436) (lf 18143619768341) (lf 18143619768341)) (node (lf 12886417560) (lf 9371846811632964010042) (lf 12886417560) (lf 12886417560)) (node (lf 1826911) (lf 7453250294686092181516) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7010528451209908797478) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 8633850929201975492632) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1117019159478976588) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 7453223277486374420500) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3539285) (lf 909834889216999492) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 7453367415764194721854) (lf 1204357)) (node (lf 53330676293661) (lf 8634031073187070640152) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490495621) (lf 8634085152666482901082) (lf 13490495621) (lf 13490495621)) (node (lf 15638257865) (lf 8560081965106489327636) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155211) (lf 85771235426332) (lf 1155211) (lf 1155211)) (node (lf 57727112241189) (lf 139648446742556) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 7010429355525432049672) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 8560226081394077073430) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 139647037456436) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 9150620983040286703660) (lf 12819243183) (lf 12819243183)) (node (lf 1531287650685304852) (lf 7305577262904345001996) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3195149) (lf 107762877497376) (lf 3195149) (lf 3195149))) (node (node (lf 828750302635262088) (lf 15033171979) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 855786745484361882) (lf 1053947873035124800) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332689952801) (lf 7674755338759085572108) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 8560181054193896308774) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 114362363281476) (lf 2483101701)) (node (lf 123708011454621) (lf 1008892084880736284) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503794375) (lf 128658296356966) (lf 15503794375) (lf 15503794375)) (node (lf 130857656139978) (lf 7674737328758622568468) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 6346382602072256233604) (lf 1116978478555529244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267570048622602) (lf 136347495530536) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989323) (lf 84671522357256) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 6493992588950267789338) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496403) (lf 981890281211904064) (lf 15944596496403) (lf 15944596496403)) (node (lf 11215841098488869093392) (lf 622644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135254830104726) (lf 7231817308207136849932) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227927) (lf 7305658340891777351716) (lf 3227927) (lf 3227927))) (node (node (lf 8043492070650799079562) (lf 1144042957541720170) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551866543) (lf 9372062987713613070400) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 6051225691885624573972) (lf 1892579) (lf 1892579)) (node (lf 3277119) (lf 12349423658) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 130855440597066) (lf 13221798021)) (node (lf 6644097059) (lf 7084387479601361141788) (lf 6644097059) (lf 6644097059)) (node (lf 128106595147973) (lf 909811795379175450) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438291503) (lf 7453178242589612261398) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302667) (lf 327691) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 1053936877918650412) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 6494019600652427411464) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 111061009776666) (lf 2089087) (lf 2089087))) (node (node (lf 954848893111279762) (lf 1117002666804314123) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 102266595197074) (lf 1144040757645852724) (lf 102266595197074) (lf 102266595197074)) (node (lf 122610245066955) (lf 87970325725196) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 1044936279626416164) (lf 3178785) (lf 3178785))) (node (node (lf 10537361549) (lf 9150287705672744402968) (lf 10537361549) (lf 10537361549)) (node (lf 106115288670369) (lf 1008922871206674508) (lf 106115288670369) (lf 106115288670369)) (node (lf 15168209060) (lf 828750302298767380) (lf 15168209060) (lf 15168209060)) (node (lf 3195211) (lf 108863462883376) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760533807327459983364) (lf 837753102903230488) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611185315) (lf 1116978477548535836) (lf 11611185315) (lf 11611185315)) (node (lf 58829174317131) (lf 1044949471014486096) (lf 58829174317131) (lf 58829174317131)) (node (lf 1007735) (lf 12349259798) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 109960223064116) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 11543347244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322158224) (lf 7453376393276635529224) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3227907) (lf 828759099197227040) (lf 3227907) (lf 3227907))) (node (node (lf 1261025489527668744) (lf 14227767307) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 136352328261784) (lf 9150539925943575281722) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825498701903) (lf 7453277316283856453644) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 7453277330577507614758) (lf 3162411) (lf 3162411))) (node (node (lf 10805829783) (lf 1053925882802372632) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 16643981388) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 6494001592850987663380) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473755) (lf 936857586492899398) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 108864402407486) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 8486484142194890063896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 43435608825923) (lf 128657491050586) (lf 43435608825923) (lf 43435608825923)) (node (lf 1925227) (lf 12349243412) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 837755301926486044) (lf 1155085) (lf 1155085)) (node (lf 26940786647049) (lf 128649974415400) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 7674512142180183867400) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523817079) (lf 6051252716781923729434) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570256915) (lf 954865384912748602) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 136350985551916) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 6051207673089068548108) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326221) (lf 8560181050895361425440) (lf 3326221) (lf 3326221))) (node (node (lf 32437673615379) (lf 1144037459110920203) (lf 32437673615379) (lf 32437673615379)) (node (lf 69823350956091) (lf 116561118134336) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556703776) (lf 8781559983183671934988) (lf 193520556703776) (lf 193520556703776)) (node (lf 3522869) (lf 114360350015526) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 8560199086184591867974) (lf 4630618117)) (node (lf 123708011454609) (lf 774704901304713244) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486430125394151096454) (lf 136355146301546) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071985919098699946) (lf 8191264177221939052564) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 139275) (lf 1144000076588236828) (lf 139275) (lf 139275)) (node (lf 102815948431523) (lf 1144030862041055272) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 6272631650169745866760) (lf 7449862223) (lf 7449862223)) (node (lf 206716307144808) (lf 8560036932408750424090) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 46731190542357) (lf 12886040640) (lf 46731190542357) (lf 46731190542357)) (node (lf 864788446912544912) (lf 1035944469373550644) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 84671790792716) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 93469494558756) (lf 3522841) (lf 3522841))) (node (node (lf 1286173) (lf 16644137080) (lf 1286173) (lf 1286173)) (node (lf 1144019871287689374) (lf 9150539933640156676168) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15772475619) (lf 7010456383720266088468) (lf 15772475619) (lf 15772475619)) (node (lf 3408193) (lf 114360618450986) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3473791) (lf 8560289163674697580624) (lf 319495)) (node (lf 15235063971) (lf 9150422815860589019164) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147913) (lf 11141079078) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773485263) (lf 87970996813846) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433735) (lf 94561490010123) (lf 1433735) (lf 1433735)) (node (lf 59926403964941) (lf 102266124582956) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 7453277314084833198088) (lf 53331750395977) (lf 53331750395977)) (node (lf 14093884496544902398014) (lf 130852219371546) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1237015) (lf 119855827861580) (lf 1237015) (lf 1237015)) (node (lf 1387172460461588500) (lf 16643981364) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999919527894007962) (lf 90169349013516) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293473) (lf 7453376408669798318116) (lf 3293473) (lf 3293473))) (node (node (lf 10537312397) (lf 864774695634141208) (lf 10537312397) (lf 10537312397)) (node (lf 869299194036617376) (lf 1053962166686400588) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029942616135) (lf 7453205263087864905748) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490125) (lf 127555160834096) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110511187370117) (lf 954846692946640920) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154452519) (lf 9150539909450900865052) (lf 3154452519) (lf 3154452519)) (node (lf 129206509461699) (lf 5903588682303826657288) (lf 129206509461699) (lf 129206509461699)) (node (lf 1007667) (lf 7453367393773962166294) (lf 1007667) (lf 1007667))) (node (node (lf 5436219409) (lf 116553870114827) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 8486457131592242069548) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 8191264170624869285896) (lf 5704933443) (lf 5704933443)) (node (lf 3318163) (lf 855785095008075808) (lf 3318163) (lf 3318163))) (node (node (lf 88520954929289) (lf 1144030862041055243) (lf 88520954929289) (lf 88520954929289)) (node (lf 11585104751532957909034) (lf 123157785346106) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321435) (lf 882806691430170636) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 8633913979596758794264) (lf 12819095707) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 119860995244116) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 7453232284685629177876) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3318163) (lf 936859785516154954) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 999913478834339920) (lf 286725)) (node (lf 8191210140627843104918) (lf 7822320290746845429784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 9150593983432754987092) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 6494019607249497178132) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 900803497552822404) (lf 1035911486239457304) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95668720124038) (lf 8634085118581622439964) (lf 95668720124038) (lf 95668720124038)) (node (lf 1053962173398212746) (lf 76974940848136) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023651) (lf 8560181045397803286550) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 128652189450292) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 8634058105779951190060) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 5534689831825006821388) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 12349341728) (lf 3383707) (lf 3383707))) (node (node (lf 101715094446217) (lf 1117012563415990362) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015911276699) (lf 139650460008506) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862815) (lf 7453340366678639755276) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506477) (lf 1071957877524906022) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335443) (lf 3359091) (lf 8781560010671462629438) (lf 1335443)) (node (lf 106113677910173) (lf 123155503644696) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 9372063002007264231514) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 8781505944386189901844) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 981870486713761803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10920940892388331929608) (lf 12482723880) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 12249124497688531337228) (lf 7453160220494521352200) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974951) (lf 7231844337501482516506) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 12482723851) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365801) (lf 12885426228) (lf 26941189365801) (lf 26941189365801)) (node (lf 14161600663) (lf 7674521151578461880332) (lf 14161600663) (lf 14161600663)) (node (lf 3293455) (lf 8781559994178788212768) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 1117019159478976519) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8523341883) (lf 123158187999296) (lf 8523341883) (lf 8523341883)) (node (lf 123709957996704) (lf 5903633724897170210836) (lf 123709957996704) (lf 123709957996704)) (node (lf 3359035) (lf 8781695105466144456742) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 122059079008326) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 900805692213329948) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 44535120453641) (lf 909801899371872264) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 122055723565076) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 116557292929064) (lf 647199) (lf 647199)) (node (lf 6862972516324592599178) (lf 15704342568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 6272640657369000624136) (lf 13893198023) (lf 13893198023)) (node (lf 136905708339384) (lf 909828290133966874) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 83418980732527781374738436) (lf 109960491532360) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 1008926169741606964) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002650) (lf 6272613637970259607564) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293467) (lf 96768029491236) (lf 3293467) (lf 3293467))) (node (node (lf 1279039888305635348) (lf 1144050654123114616) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356162593) (lf 9150593976835685220424) (lf 35738356162593) (lf 35738356162593)) (node (lf 15638225093) (lf 84672327663636) (lf 15638225093) (lf 15638225093)) (node (lf 3457347) (lf 999900284157935664) (lf 3457347) (lf 3457347)))) (node (node (node (lf 1630343) (lf 702645113813434392) (lf 1630343) (lf 1630343)) (node (lf 15235113123) (lf 9150449837458353291292) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249747652) (lf 1507451) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1144045712696983726) (lf 8560036930209727168534) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7600842271574581133446) (lf 11543085067) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068532857727317475340) (lf 900814488574951468) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396576851988690042896) (lf 909828288926007304) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140204243271870) (lf 828753601639006240) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10671562903) (lf 622603) (lf 10671562903) (lf 10671562903)) (node (lf 1396180759832051734) (lf 105565599039546) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1843357) (lf 8560036924712169029644) (lf 1843357) (lf 1843357)) (node (lf 3211559) (lf 127554355527716) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 7084324427007554584600) (lf 4228128799) (lf 4228128799)) (node (lf 5570617411) (lf 1117015860944044108) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798886) (lf 6272631656766815633428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 1044939579503476798) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 15973417070) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 10201169944) (lf 35736342732825) (lf 35736342732825)) (node (lf 14295802051) (lf 136353669906516) (lf 14295802051) (lf 14295802051)) (node (lf 57731273269289) (lf 8560054943508725055508) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 221195) (lf 1143997876691730443) (lf 221195) (lf 221195)) (node (lf 1035923583015338118) (lf 128653330300956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162635) (lf 6051198663690790535176) (lf 59928820162635) (lf 59928820162635)) (node (lf 1859763) (lf 8560199059796312801302) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 1138740) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 123156845821996) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 828743704692031500) (lf 1728659) (lf 1728659)) (node (lf 3260681) (lf 104464342564896) (lf 3260681) (lf 3260681))) (node (node (lf 828750302635278484) (lf 1144034161448697946) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 104466155454618) (lf 9371846814931498893376) (lf 104466155454618) (lf 104466155454618)) (node (lf 17114587295) (lf 7453376395475658784780) (lf 17114587295) (lf 17114587295)) (node (lf 3244337) (lf 7453376409769309945894) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3506547) (lf 108864805060676) (lf 1089541)) (node (lf 106113677893785) (lf 9150638986443679940632) (lf 106113677893785) (lf 106113677893785)) (node (lf 13490512067) (lf 136354475212896) (lf 13490512067) (lf 13490512067)) (node (lf 131407411962059) (lf 107762072190996) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95117487743109) (lf 10469212167) (lf 95117487743109) (lf 95117487743109)) (node (lf 58827831861283) (lf 1144019866924613672) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 6125012661583527231496) (lf 6376005711) (lf 6376005711)) (node (lf 17114783975) (lf 87971265249306) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161240211) (lf 1144016569262653498) (lf 14161240211) (lf 14161240211)) (node (lf 26941055115281) (lf 1117002666804314164) (lf 26941055115281) (lf 26941055115281)) (node (lf 16577519767) (lf 6272586616372495335436) (lf 16577519767) (lf 16577519767)) (node (lf 3227925) (lf 8781695102167609573408) (lf 3227925) (lf 3227925))) (node (node (lf 102815008776339) (lf 15704342539) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200686117051) (lf 128655746220096) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913024035) (lf 7453160227091591118868) (lf 6913024035) (lf 6913024035)) (node (lf 3506491) (lf 8560081977201117233194) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 8560226109981379395658) (lf 13221601413)) (node (lf 2885984291) (lf 10469408796) (lf 2885984291) (lf 2885984291)) (node (lf 12101532530700077023300) (lf 101165002874900) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 69826438324303) (lf 8781650059574266019860) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 123154362794024) (lf 1302673) (lf 1302673)) (node (lf 8633913991695749628042) (lf 1144050653250650152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 7453232278088559411208) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 7453340374375221149722) (lf 1007675) (lf 1007675))) (node (node (lf 117108525703317) (lf 13422911560) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840803) (lf 15033172020) (lf 3959840803) (lf 3959840803)) (node (lf 14967070875) (lf 7305631306099873546252) (lf 14967070875) (lf 14967070875)) (node (lf 3473693) (lf 936849888569327652) (lf 3473693) (lf 3473693))) (node (node (lf 88521223397517) (lf 8486204919017992585240) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 136352864600136) (lf 106115691389105) (lf 106115691389105)) (node (lf 15571108036) (lf 6125039689778361270292) (lf 15571108036) (lf 15571108036)) (node (lf 3293511) (lf 7674728336952530599984) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926016521) (lf 774702708119928856) (lf 40134926016521) (lf 40134926016521)) (node (lf 29140078338083) (lf 109961632350236) (lf 29140078338083) (lf 29140078338083)) (node (lf 1044949476249731208) (lf 936859781019861066) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9372022478413690945710) (lf 96767089967126) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288473613) (lf 102263641554996) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 954857684640301100) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 7453340364479616499720) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3162371) (lf 91270202834976) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 981901276328181844) (lf 13745439023113) (lf 13745439023113)) (node (lf 16644571321) (lf 12482871354) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034767) (lf 93467883945996) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326247) (lf 7453250308979743342630) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 94568200896536) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 15704342604) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777123) (lf 7674584206371291693076) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359067) (lf 936856486981271620) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 107764890763326) (lf 1335429)) (node (lf 35736342700049) (lf 116558433779736) (lf 35736342700049) (lf 35736342700049)) (node (lf 14295801989) (lf 123159932829786) (lf 14295801989) (lf 14295801989)) (node (lf 136904835915977) (lf 855785094202769428) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269899) (lf 774704907143184412) (lf 1269899) (lf 1269899)) (node (lf 26940786663433) (lf 1053936877918584872) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 7231790284410349322248) (lf 59928551710733) (lf 59928551710733)) (node (lf 958549) (lf 127553416003606) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 139646432870411) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 128654404042796) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 7453151215494289850380) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3244301) (lf 7453376406470775062560) (lf 3244301) (lf 3244301))) (node (node (lf 1269787) (lf 1117015860944044039) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 12885524544) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 111060070252556) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424565) (lf 111061815083046) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 122058944790596) (lf 4630585349)) (node (lf 106113677861009) (lf 1053928081825529884) (lf 106113677861009) (lf 106113677861009)) (node (lf 13893165251) (lf 9371999958209550696550) (lf 13893165251) (lf 13893165251)) (node (lf 130857656139946) (lf 108861583835156) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 702640716170477700) (lf 1116978478823964700) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 90068884532267569981440010) (lf 1053958868151468072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 828750301493461000) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583272) (lf 7453223280784909303834) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46730922074131) (lf 1008911876090232843) (lf 46730922074131) (lf 46730922074131)) (node (lf 11215908654132681310224) (lf 136347495530548) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135254024700054) (lf 7305604284502109274124) (lf 135254024700054) (lf 135254024700054)) (node (lf 3277079) (lf 91270471270436) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539944263818) (lf 16643981319) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551866527) (lf 1053952271081635912) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925347) (lf 6125012668180596998164) (lf 1925347) (lf 1925347)) (node (lf 3309887) (lf 1044936280029069354) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 3383707) (lf 8781650089261079969866) (lf 1105927)) (node (lf 11208532131) (lf 837755297698627612) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 909817292534661156) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 7305631311597431685142) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433739) (lf 1138728) (lf 1433739) (lf 1433739)) (node (lf 59926672416811) (lf 11543150636) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523156041) (lf 7010528434717234380808) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438225983) (lf 8560199061995336056858) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954846693886673028) (lf 116557292929100) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1387172460461703204) (lf 15704342580) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066907) (lf 6272631652368769122316) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211553) (lf 7453340379872779288612) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 9371648634557661675544) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272048) (lf 1053958868151468108) (lf 106115624272048) (lf 106115624272048)) (node (lf 15570862244) (lf 7010483405318030360596) (lf 15570862244) (lf 15570862244)) (node (lf 3375437) (lf 8560181059691454447664) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760605864921497911300) (lf 900803497418096664) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611185285) (lf 8486457122796149047324) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 15570264168) (lf 50032947060803) (lf 50032947060803)) (node (lf 974931) (lf 1044936278686892054) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 5100699659) (lf 5435957257) (lf 5435957257)) (node (lf 96768634470540) (lf 1116987273641558060) (lf 96768634470540) (lf 96768634470540)) (node (lf 123159329702032) (lf 108860778528776) (lf 123159329702032) (lf 123159329702032)) (node (lf 3252619) (lf 7305703374689027883040) (lf 3252619) (lf 3252619))) (node (node (lf 88520954929301) (lf 1117009264881107028) (lf 88520954929301) (lf 88520954929301)) (node (lf 1531963) (lf 9371900854828492554298) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 96766418878476) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 7674638259462424887334) (lf 3195179) (lf 3195179))) (node (node (lf 12819112095) (lf 10200973336) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 17046683724) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777063) (lf 7010510426915794632724) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 13289062470) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 7674755366246876266558) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 8634058094784834912280) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 56629748359235) (lf 9150639022727563657306) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030211084363) (lf 999900282278887444) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 42333143965709) (lf 864776894657298443) (lf 42333143965709) (lf 42333143965709)) (node (lf 57727649128485) (lf 426024) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124497688531386436) (lf 81372987424776) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121147495) (lf 6125039693076896153626) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 981886979388424203) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 139649520484396) (lf 12819226791) (lf 12819226791)) (node (lf 14295802005) (lf 6272568601973985820684) (lf 14295802005) (lf 14295802005)) (node (lf 3162383) (lf 7674755349754201849888) (lf 3162383) (lf 3162383))) (node (node (lf 50031738740763) (lf 1144037459983581280) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592287) (lf 9371900858127027437632) (lf 4362592287) (lf 4362592287)) (node (lf 15101321425) (lf 114358605185036) (lf 15101321425) (lf 15101321425)) (node (lf 3359031) (lf 8560226090190170095654) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 8781560015069509140550) (lf 2483200005)) (node (lf 7084274890716363292816) (lf 7822194192156302082076) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1646665) (lf 139653681234026) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 8560199058696801173524) (lf 7315742797) (lf 7315742797))) (node (node (lf 253969) (lf 109960223064104) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 1053962166686400552) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 6493992579054663139336) (lf 14027448523) (lf 14027448523)) (node (lf 136905775456441) (lf 7010528444612839030810) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46732801155093) (lf 1116998269764829248) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995961004) (lf 1053958868151468084) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909905947) (lf 8191048000041778364428) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162395) (lf 8560054952304818077732) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 17046757502) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371810785588751483038) (lf 8634058121173113978952) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007363) (lf 7231817312605183361044) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 891813893100847152) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3506559) (lf 8781695128555888640080) (lf 581639)) (node (lf 11476983971) (lf 9371783744745506291740) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035269) (lf 909820591069544490) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773485231) (lf 6272631657866327261206) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695879) (lf 954857684640038923) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 9371783753541599313964) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388905489) (lf 96766150443016) (lf 44535388905489) (lf 44535388905489)) (node (lf 14093884496544365527102) (lf 6272631663363885400096) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1677910035) (lf 119856096297036) (lf 1677910035) (lf 1677910035)) (node (lf 4228276247) (lf 17046683700) (lf 4228276247) (lf 4228276247)) (node (lf 1843419) (lf 8560027917512914272268) (lf 1843419) (lf 1843419)) (node (lf 3195173) (lf 108862657576996) (lf 3195173) (lf 3195173))) (node (node (lf 720662262378037388) (lf 83567984312344) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115221553312) (lf 14630469708) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029942616103) (lf 7674566191972782178324) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 130853695766576) (lf 3178833) (lf 3178833)))) (node (node (node (lf 110511187435657) (lf 954846693215076376) (lf 110511187435657) (lf 110511187435657)) (node (lf 6912548903) (lf 9371900838335818137628) (lf 6912548903) (lf 6912548903)) (node (lf 129207314800843) (lf 6051162634893771505672) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 7674728322658879438870) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 116557561364532) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 8634031084182186917932) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 8781559980984648679432) (lf 5704933395) (lf 5704933395)) (node (lf 3350935) (lf 882806692772347936) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349911) (lf 1008926172627337306) (lf 101715631349911) (lf 101715631349911)) (node (lf 11585104751532957909018) (lf 9371954898024021098554) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195679) (lf 909828289194442764) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326251) (lf 909828290939273254) (lf 3326251) (lf 3326251))) (node (node (lf 14966579355) (lf 102264782405656) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 9150566961834990714964) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 7674593213570546450452) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408225) (lf 13557497930) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3359079) (lf 1044949475108126800) (lf 548869)) (node (lf 1318945) (lf 109961363914776) (lf 1318945) (lf 1318945)) (node (lf 46734412128261) (lf 126458065109076) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 7010528441314304147476) (lf 1908841) (lf 1908841))) (node (node (lf 900803498022609030) (lf 10201653272) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1035923583015338118) (lf 123155772080156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173196812426) (lf 5534689829625983565832) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023635) (lf 7674755344256643710998) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 425991) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 119858310889516) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 6051198665889813790732) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 7305766425083811184672) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349897) (lf 1117012562409111563) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911211163) (lf 9372062984415078187066) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587355) (lf 104463000387596) (lf 17114587355) (lf 17114587355)) (node (lf 3522861) (lf 8560145025396877279270) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3391859) (lf 114361960628286) (lf 1597587)) (node (lf 106113677910169) (lf 9150593950447406153752) (lf 106113677910169) (lf 106113677910169)) (node (lf 12027736546106405347334) (lf 126458870415456) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 109412288176133265261609034) (lf 7305793440084505690132) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 81000833945388945089052676) (lf 981870490002604060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 1144016568389681192) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 82472499068936) (lf 1695823) (lf 1695823)) (node (lf 17114800375) (lf 7305631313796454940698) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 12483387450) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 954873077803057204) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577716423) (lf 82472767504396) (lf 16577716423) (lf 16577716423)) (node (lf 3326223) (lf 114359947362336) (lf 3326223) (lf 3326223))) (node (node (lf 102815008792731) (lf 1144040758250029158) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251527134608856825886) (lf 9150593972437638709312) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1859683) (lf 6051207677487115059220) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7010555475006696325162) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 127556637229126) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 85767007666204) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 57729259986953) (lf 909801899774525448) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324327) (lf 127553281785876) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 116553870016523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 1117021358502264872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 828753600028393480) (lf 14966972619) (lf 14966972619)) (node (lf 1040507) (lf 936849887898239002) (lf 1040507) (lf 1040507))) (node (node (lf 86321931657363) (lf 13422362631) (lf 86321931657363) (lf 86321931657363)) (node (lf 434227) (lf 1053962166686400564) (lf 434227) (lf 434227)) (node (lf 12765696389844702937114) (lf 828750301761896460) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3375389) (lf 8560081973902582349860) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635340) (lf 702645107438092312) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926223028272) (lf 126457259802696) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638225061) (lf 8559982885914686996500) (lf 15638225061) (lf 15638225061)) (node (lf 3162439) (lf 1044936280431722544) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 702645114081869848) (lf 1122313) (lf 1122313)) (node (lf 8338730055520019054755) (lf 9371810766343270563868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 936859236700815496) (lf 909831586185822270) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1076488969238724782) (lf 6494019608349008805910) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187857) (lf 11543863340) (lf 1187857) (lf 1187857)) (node (lf 11068532859376786243596) (lf 8633977040986658373676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085573321) (lf 936849886690279432) (lf 123709085573321) (lf 123709085573321)) (node (lf 140204243140798) (lf 7305658338692754096160) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 711652314142883974) (lf 1138764) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1396180759026647062) (lf 9150449853951027707962) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 1745053) (lf 8781397853597086302220) (lf 1745053) (lf 1745053)) (node (lf 3227943) (lf 130852890460196) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 7822194189957278826520) (lf 6375612447) (lf 6375612447)) (node (lf 97322144410151951708749891) (lf 1144037459110920268) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108203214755541699262988326) (lf 6493992585651732906004) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473749) (lf 1071961177267748926) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3539303) (lf 1044957171689521246) (lf 1106053)) (node (lf 53328528777241) (lf 1116976278525280280) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295834821) (lf 139652204838996) (lf 14295834821) (lf 14295834821)) (node (lf 66527500509225) (lf 7453277320681902964756) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 352267) (lf 1143997877564981272) (lf 352267) (lf 352267)) (node (lf 26940786663461) (lf 9150638988642703196188) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 6124985639985762959368) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 8781559988681230073878) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 136348502523956) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 9150593961442522431532) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 7010429357724455305228) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 7305793446681575456800) (lf 3293449) (lf 3293449))) (node (node (lf 828746454143238280) (lf 15033171975) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 104466155389082) (lf 954868679756578880) (lf 104466155389082) (lf 104466155389082)) (node (lf 9371954918371161129118) (lf 108861046964236) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 7674737338654227218470) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3539315) (lf 7674755369545411149892) (lf 872488965)) (node (lf 123705863938201) (lf 136349643374616) (lf 123705863938201) (lf 123705863938201)) (node (lf 127007083520195) (lf 139653010145376) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411962027) (lf 8781532965983954173972) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293082253) (lf 10469212171) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 13422362664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 6493947543058389352456) (lf 7449747535) (lf 7449747535)) (node (lf 2089207) (lf 6125057707475405668378) (lf 2089207) (lf 2089207))) (node (node (lf 7748434236364146507923) (lf 954868679756480523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416572945) (lf 123151745384500) (lf 35737416572945) (lf 35737416572945)) (node (lf 135254830104774) (lf 828747003226963980) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162391) (lf 6272640672762163413028) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 15704612970) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117039) (lf 136352327729216) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181459523) (lf 82473304375316) (lf 7181459523) (lf 7181459523)) (node (lf 3522875) (lf 855785095679164458) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 122059347443786) (lf 11074183301)) (node (lf 2886000675) (lf 1116978477548339228) (lf 2886000675) (lf 2886000675)) (node (lf 12101532530700077006856) (lf 936831194120192022) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 69826438324271) (lf 8781695095570539806740) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433745) (lf 327687) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 94563100688428) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 7674593206973476683784) (lf 16040845519) (lf 16040845519)) (node (lf 1007725) (lf 7453376403172240179226) (lf 1007725) (lf 1007725))) (node (node (lf 117108257235077) (lf 1117002666804314119) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824099) (lf 1117015860944044084) (lf 12550824099) (lf 12550824099)) (node (lf 14698569931) (lf 7453205258689818394636) (lf 14698569931) (lf 14698569931)) (node (lf 3490077) (lf 12349374500) (lf 3490077) (lf 3490077))) (node (node (lf 10805813403) (lf 8633778871607937433624) (lf 10805813403) (lf 10805813403)) (node (lf 106115691389089) (lf 139651399532616) (lf 106115691389089) (lf 106115691389089)) (node (lf 15571108004) (lf 6272613642368306118676) (lf 15571108004) (lf 15571108004)) (node (lf 3342663) (lf 107763951239216) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926082057) (lf 83571943833624) (lf 40134926082057) (lf 40134926082057)) (node (lf 29140078370853) (lf 1053928081825824796) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 936859781422514250) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 909828289865531414) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 102263909990452) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 1008900880974053420) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791167120) (lf 104462731952136) (lf 114912791167120) (lf 114912791167120)) (node (lf 3187075) (lf 8560036935707285307424) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 1035944471588290644) (lf 18143619768329) (lf 18143619768329)) (node (lf 16644513944) (lf 1116994970222952506) (lf 16644513944) (lf 16644513944)) (node (lf 69825498701915) (lf 8560054939110678544396) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424553) (lf 828759099599880230) (lf 3424553) (lf 3424553))) (node (node (lf 4228112407) (lf 900803493190074392) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 1117021358502264908) (lf 15235326147) (lf 15235326147)) (node (lf 128108608643271) (lf 90169885884436) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 13154844740) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 7453376422963449479230) (lf 1597573)) (node (lf 53330676293657) (lf 9150539907251877609496) (lf 53330676293657) (lf 53330676293657)) (node (lf 954873085387358340) (lf 9150593986731289870426) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16712016073) (lf 909828289731313684) (lf 16712016073) (lf 16712016073))) (node (node (lf 1400971) (lf 85765396856843) (lf 1400971) (lf 1400971)) (node (lf 57727649128487) (lf 11543085096) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 7305577260705321746440) (lf 44535388872717) (lf 44535388872717)) (node (lf 958517) (lf 130851950936086) (lf 958517) (lf 958517))) (node (node (lf 1812111379) (lf 102263641702458) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 9150638997438796218412) (lf 11745452199) (lf 11745452199)) (node (lf 1531287650685190164) (lf 7674512144379207122956) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3260685) (lf 7674737335355692335136) (lf 3260685) (lf 3260685))) (node (node (lf 32437673631771) (lf 1117015860944044043) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 1116998268757835840) (lf 4362592315) (lf 4362592315)) (node (lf 193520556818464) (lf 8191264172823892541452) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473717) (lf 8560199068592405823526) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 127556503011396) (lf 1409392645)) (node (lf 123705863905425) (lf 10469310492) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503777987) (lf 136354877866086) (lf 15503777987) (lf 15503777987)) (node (lf 130857655943338) (lf 7674755343157132083220) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 774698310208405636) (lf 1144000076319801372) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816082665643) (lf 14227767336) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 7453205256490795139080) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 6272640667264605274138) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46732801122323) (lf 12886007872) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751783085) (lf 139646433067060) (lf 106114751783085) (lf 106114751783085)) (node (lf 135254830006422) (lf 7453178237092054122508) (lf 135254830006422) (lf 135254830006422)) (node (lf 3326231) (lf 6494019616045590200356) (lf 3326231) (lf 3326231))) (node (node (lf 8043618171440365453450) (lf 16644104312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144299262110) (lf 13422395464) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859779) (lf 6272586620770541846548) (lf 1859779) (lf 1859779)) (node (lf 3350935) (lf 104465013653546) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3408255) (lf 8781695125257353756746) (lf 73735)) (node (lf 11476967587) (lf 7822257242551085383708) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035271) (lf 909817292937314340) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773485287) (lf 7453205264187376533526) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695883) (lf 136348502523944) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 93467615510536) (lf 53331750412365) (lf 53331750412365)) (node (lf 14093884496544902529118) (lf 114359544709146) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 954848892909928580) (lf 116553870311435) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387172460461703188) (lf 1117021358502264884) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245001371) (lf 7453223273088327909388) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 104464611000356) (lf 3244321) (lf 3244321))) (node (node (lf 10805813397) (lf 774702701744554008) (lf 10805813397) (lf 10805813397)) (node (lf 106115624272032) (lf 14227767372) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892455) (lf 7231844334202947633172) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 111062486171696) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79791760605869319544422404) (lf 83571944030232) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 94569074278532) (lf 8634031075386093895708) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 5460866824533992112136) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 7453340372176197894166) (lf 974899) (lf 974899))) (node (node (lf 3288604689) (lf 9328754740) (lf 3288604689) (lf 3288604689)) (node (lf 95119165653132) (lf 1144008871808434220) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 7674755336560062316552) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 7453277327278972731424) (lf 3260675) (lf 3260675))) (node (node (lf 84122774184073) (lf 1117009265149542484) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576050203) (lf 8634058113476532584506) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 8560081960708442816524) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 96768163708966) (lf 3244331) (lf 3244331))) (node (node (lf 14966595743) (lf 1116976278525083672) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 1144050653250650188) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288199) (lf 7231871355800711905300) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539291) (lf 1044943977549987910) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204363) (lf 3309935) (lf 111063425695806) (lf 1204363)) (node (lf 87046201075363972919820304) (lf 119856968712216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630151028807) (lf 9371999951612480929882) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930565173323) (lf 1071957876316946452) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 42334217707533) (lf 864776899690758172) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727649128457) (lf 136347495333928) (lf 57727649128457) (lf 57727649128457)) (node (lf 12248998395249496195084) (lf 8559955857719852957704) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 991351) (lf 6272613645666841002010) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 981886982677020730) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 12482723892) (lf 16040452263) (lf 16040452263)) (node (lf 117112082825364) (lf 6493929530858903093260) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211535) (lf 111061412429856) (lf 3211535) (lf 3211535))) (node (node (lf 50031738707987) (lf 15436144742) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523358271) (lf 8634058116775067467840) (lf 8523358271) (lf 8523358271)) (node (lf 15101321377) (lf 8560226075896518934540) (lf 15101321377) (lf 15101321377)) (node (lf 3408183) (lf 8781587019075087368230) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 114362497499206) (lf 4630683653)) (node (lf 8264866511433774596240) (lf 8486276978811053899804) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535120453701) (lf 9372063010803357253738) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 8781559987581718446100) (lf 7315742765) (lf 7315742765))) (node (node (lf 385041) (lf 9060319272) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 14630469672) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 828752500516749320) (lf 14027448519) (lf 14027448519)) (node (lf 16712122600) (lf 7453250302382673575962) (lf 16712122600) (lf 16712122600))) (node (node (lf 46732801187861) (lf 1116998270033264704) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318457409680) (lf 14227767348) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909840411) (lf 8781343810401557757964) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 828759099465662500) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 17046683659) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287591070) (lf 119860189937736) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504007331) (lf 7305604288900155785236) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 909828291610361904) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3539327) (lf 130857453863016) (lf 1122439)) (node (lf 12013854883) (lf 7822284264148849655836) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 909820591472197674) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773452495) (lf 6493992586751244533782) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433759) (lf 954857688331354156) (lf 1433759) (lf 1433759)) (node (lf 59926672416805) (lf 8633941012189639344172) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750395921) (lf 855785093397463048) (lf 53331750395921) (lf 53331750395921)) (node (lf 140204310388927) (lf 828752502127362080) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2080579607) (lf 123154362794060) (lf 2080579607) (lf 2080579607)) (node (lf 4228177943) (lf 7379562422871689527354) (lf 4228177943) (lf 4228177943)) (node (lf 1794261) (lf 7453232280287582666764) (lf 1794261) (lf 1794261)) (node (lf 3227941) (lf 7674755351953225105444) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 1053925882802274328) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1117012562409111628) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 87970862596116) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 8781695110963702595632) (lf 3342673) (lf 3342673)))) (node (node (node (lf 684626317392527492) (lf 981868290710913048) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3154436131) (lf 119857237147676) (lf 3154436131) (lf 3154436131)) (node (lf 129207314768067) (lf 6272523563778688778248) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 107762206408726) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 119855827861556) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 116559775957036) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 114358336749576) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 891813892027105312) (lf 3449251) (lf 3449251))) (node (node (lf 101715094462601) (lf 14630838362) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751532957843482) (lf 126456320278586) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321423) (lf 936849886958714892) (lf 15101321423) (lf 15101321423)) (node (lf 3375405) (lf 936849888703545382) (lf 3375405) (lf 3375405))) (node (node (lf 12819095703) (lf 8633941001194523066392) (lf 12819095703) (lf 12819095703)) (node (lf 42336097181763) (lf 9371927890719907987540) (lf 42336097181763) (lf 42336097181763)) (node (lf 8781695141208057757862) (lf 91269397528596) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440993) (lf 999910180299456586) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p32571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c0b7816086c3033406f833e86bb0d841ae87048e3b1c7406351c7859e0cca897d12f0505209e42488270d05471602b8291006601c2896d12d00f1452e8a58706866b0f1419a51c387860d023d9c81d0f65470606f8340a37f0f0c8dec2cf067545368a6833aa3770f4c8dcc2ef068546de1f084ab2283003406391410de146d63fd877aa287025c8a151b384ae0bd28d8c11d23011f3e3db87ce8dfb1bf406351af80960bb48d6c25704ed46ae38f80c6a35306ec10d5171a2e2086a8d3c05701d2029403991a5a2de1c52892c06322490abe04782aea3131a4c8c451a386560f2a879d0f30edd4686098818aa33f215c3d3c8490f4d467640e87788fbf03341a0471b8fbe1edc38d519b814a46663bd87fb0e312cf6073834094ef0404177833a8f9b024c08082ef0f99292e41b87bc93e729dc4f98b3d0276292a53bd199027204f453b5199942604fc4e751978b1e132c29a519585de0cfa142c31105091ade35b91938da220d44248846a3230a848c7c7970ee3208c3b8478f819a03643c7518d82f205d41eb46b98d2613e435c5125862244928c5c4f50b2d462634d86b68deb1bd43bb510590ae1fbe42487ee8f4b44143d24837907220da392c725018d1f8e42487e2a30f1a5c1a48356a16b1dcc85a8330a30b0d241aa515986960e941be511581fe4562429c85510a644528c1c10502f601fa37dc0fd0df544ae06680d3225545ae34b916aa30301840ff8166a2ff061c1e781050479446e0c3911aa2d70d248b5517d856245ee06391410ee945e64208772a2ef03f403f517587860cd28b9c8310ecd45c63ab916f90621c2a83bc05b052a41da8b6c05902c145ae1aa90ef06f945a642a87a4a2cf03841e051658eea456c1995077806201c2389c8430e251e263c483328e0b1a0c368907710491b6e38286da8f9b012c0594765811e016c127916305621d943b5c8430ee91c9e02d91628dfb1c7442087108df7024c02080b28ddf1f3c06386fd0e4d001e3b1876b0dde1bec38387cd000d1c8639080c6800f001c03a47cb90621f2a8b1c24f050528c65148a310c8e28aa8b0c1f50781457e0229096a2bb0294198871322b7210c3c5478f808601fa399c8310e65109637d878e800f001c212515981260754895472f90821cba8abc16900fd4556038912d818e44b43835153863a45460318284a29f20743a1514d8786086a8a5c6ef0e5e05828a4c8410ec5451e02f807ea28b210c39f514384ae0b323e3c8410f8d4506421871ea27f1d4c10e513d8786129c10d80c7225a1d4a0dac095036944ee1e0831307b944e606387210deb1bd43998160a26f04740b3472b90861caa853c099214d44d637d876aa267010403f513190ae204e4248812a25f1dac06386fb0e4906e604a812503711e260638789225b210438e512b809202ca894c0cd019e0f02893c063063a449612a8284a247017c0425121802e00a413b5085808e421288fc6a1223b1b64382c8530e0a211642286d0a237041403f506d812a06e23d1c4190a690eee34d906c87730eec06f83b88e071c0c3d150efa1de1e9288cc25f04c21a42380c6150d7d1ae628987e90d721c0441e51178332071288ac69b21e9437e86f87a4a22720d43c9c8490f251bfe41b86ff0f7a0f1a888c323078d443e0868242a1f31b442cc90f9108d443640087010f7e0f22885d0a90055442635186daa20f085c1e451058e0a1ee41e4510387920d94880c7b90f3b21543ce50ff84fa3e6a87ec59521f71f8c87cc8490ff943de10983c8a1eb1b1c36d47958f2a0f24879c6ff0f7943c642990ef90aa1e42876c35721571b448558794a1d71a4c35c50e9868e09f41b1482990521a0a3f2c8390fc91fb63f688550e8d439e35386e4a1cb04341ee50e38fea200c3d650e190aa1fb286fc8551065437637f87a106c9436e1c6838f069e0b1a86cc74b21af20e43ca50d584ca0c6c16350d386320b12868c317058d433e2ca84f5906e20e43ff44eb89d6034427a50cd8d460e7c1b150cb8026009c20b50c984b2095c1c850c7871a0e4404b825706320b1a862c3ad0719430e02f810700fd43062b18241047e07d41ea50bf8242054229bc3f10a6d42f604c84c507e2122285dc175217304740a850b799fe110c67a50b590821e22859c0cd01a2163c35785348d8b1aac36250b181a2038411f50af80ca1ac421d4735903a1cd22fbc43b0bdf17bc2fb8690a15b035c06e802aa15720e442550a984b2096c34850a7898e1222852c6ab0d7d428e08281f302f608f2850c4cf01c9427e342868b0a65427635486c4a13715bc2cc5099820a017c0c3807e848f032c06c82428483091c0668240a12f017c2318082a12b1a9c3615093898213ca848c34101be090a847c05f020e020a846c05f08c2020a845c10b07a60d02844c3150cd514de04c84c5090114c629b86870a61421e0fb859f047d420604c83eb2101421602f810908be020a841c05f0212117c0405081897a120283fc6d1078e211c42487baa0fb1b2c23b863d20f7150c83cc6d10fda41de42a8844a0eb097416250738da21e0c411884ca0e31b2c23b8548a0df139c27480e4a0db1adc36c883320d721544295069825a06ca833c6930c1e1aea832c6930d3e1ae2283c5050a0e00aa831c6cd06960e5c1bd428d84ba0c5c146506184fa0a8235ac6930d69) (ReplayFast.packedGroup 6 0x22c169824f0562456c90b40c78566031c7dc4331a2e201c2063c05b03d60234180806106ee093c19a9229056a059c3bb87750ef60334070883110861fec385871f0e320e7407980c709aa0cc46ca44d5852a03cc02d808d1b2a00bc16981bf00ea473421e84d509de3c723b3c05b00e200b40a8439d860232dc9168c8286630b4c91242b3811a0c047b68ccd1dd2357c1bb80f3037e00bc169919a82673ee47be81f30602018404782b31b823ae46588d370062093c079829505a60ac43bb87750ef620c442187fb0e161e2c38c8f73066202940b48133073a059c0138ef68567023c7be81f3060201840f583770566093c15a877710621d9c0b3816902fa3ea23b3c301011e0ddc12782b50eea210c38f877710621d9c38586f300b607ac0138113239e37ec0798295018e458c25385d71c620704018800d00ea108421e843b1b1938c62eb84a71a2a00bc0068075084210f421d8e309bf732640e08c828567023c6af8dfb05a6045c0e082b3233a06827bec1f300c205d489b40b5816a3f5a3d8c08d022e06f40d0478f80c207cc0be81670026044c70740b5816a3ee23c1c5c100551d163cb88230f0502d603f920b0f1e02d43d8833519623aa43a28dc102f23b1219ac24f011e0c04030837724620ad43ba88430f163df40bc8f0119ca47fc07883349efb0c048ef47b18602333475c8ee901e607ac1bb83c522ee37ec0bc8f7c816b3e5405a8cb11d521d146e0811d03b648123a2c29501e60c040b890770e1620c43c68334816b093c02d808f060201840f58377056a1ddc3ba877b1062210c3fd87670e3e1e2c3d887452462488c08e8167040202d40798295018e458c82a83c51e3d41562eb80e101be07ac18083a706621b4c32882cf225619ac0dd90550aee069205ac201019a01240f58301012632dc67d80f7078a031c1d38577016a0692918c301011e093c1bb82b50eea210c38f877710621d9c38586f303d6016c08b91cf037a32dc07982950062031c8b1800d00ea129c2eb83df083a10f421d8f14a4470c04047824f06ee0ad43ba88430f16477e64c8ddb01e60a5419a517782e206f46b9c73f04351e3e047830100fe482c6b9824f0f1e05a40be81751f5220c43bb82b506ee3b127d4c70b19ca385c7b9c0f320ed3bde127805b011e1ddc3ba883110861bcc38587670e3e003403a9163018e107421e85d7094e10ec7674e0f81fe024c8e780b5837602d26b9d20b0f1e05f47be478f83e601840b3801303b21d0e07f821f812602d203fd20b00c201fc7608f731f5202340f583770616093c15a877b0ff61d143a18d730f1e3efc77b81bf239e045c7078177043d3efe03081f302f6059a3c7c08d022604740d081c11c1d1d0e8bb8fbe80ff482c3a1807f1f71087e3c78166810b07744e3407f80b60c04030808f049e477c10f92231a6e3aa407682d303ca0ac43ba88430e3e1e2c0639217051e0a5c7628eb51daa05fc022807f010a48be084845b1da212ac7675223849e0c049118d7d1e0248b607682d3037e4892915c2d31af9488e180824f245201840bf9223051e059c066878f00fe489c02291cf022e37aa914c113023a473c913d227037e06f468a52279a9e07046ed52238602023c1278377056a1dd4421878b24460b4c6a780f70669488e0bf8301011e0ddc15a877510861e2c90b8d4f01da48940e092230086376a912c08f06ee0ad43bd87fb0e32473c00180a4a42f0c0490b52238376353c0e090b91bb5087e10f91771d89087e127808f00b60c040f58377056a1dd43bd88430ff61c7c3aa87452446473c0d28113022e45dc18080611c2e3c040bb80f7078a087c0b380c7040215b47ff522381fa01848bb91dd243b3c040de8e16a42f03dc1e28330a3bf01840f9817b23bd480e16982d11aad473e04781eb06ee480c0d0474386023db475c808f03d60ddc3a18ee901ee473c6af82d3037e0acc3bd87fb0e321d1490b51cfa2ee3df239fc08f0eb21d5440e88430ef21cfc8e75177808201848bb515ba2b61dd23a1c08f00c207cc0bd8167003e004c089811d1bf61d0c6af80ed05a600dc0e0919ba3360aca3a1c105016a041404781bb03421d0c40e8779243a0aca910c04101fa487e049921d859e02da90dcf55008a486684c8fe0a42f029400181a0a42b0f0c1b5521386d63c028abc04101fa017c8ab511b8082017c88d8ec4a4230464907c0590de9482e905901ea29704640f480f300b6452c83b520d8032009c21d520b9f2a0d7c7445209811a06ec0ea81a1240f045c6d6520580920542901c2b5233b46743a15201821a13ba3dac7fb0f6947fe7df829519c947f67be91fb86be39ba861c0452185477602191dca3f3210439e51f785ee47d60808340a3e709548f8c31f22a147be0f980e4a3db10cc29a517ba2f60ad2841c047210547ae02f8045010547a62a08704a3cf010484c47238e46031a8bbc17f22ed47960229098a3c7043c25f80e4a3c3043c26080e48dfb1bf40544a53873e294a8efc1670026460a8eec17700fd476e18a8340a3b30f1410d47c78f8e1c1a3e9c7c910861f4a242c0990909475e085823ea3ab0c4c1e04489813212228e9cac3158a191c56544e38892138a8e8c0d101c60cfa8e7c2b5001606828e1d1c3074d473601780a8a39703441a047dda2de1dda272c7dd09c94726167833e82c3)) (q (ReplayFast.packedGroup 6 0xbf403f8093239a32dc78e805f23363b8c8f187270ed21db439a87b70caa3c9419084c301ca07fc91c8e56a3c70e7479185df2409466e12782fd05a20ac43bb8f010e663bdc0c2817f1bb6466c72b51cd81ce3e5403f91cd2482012c91682cf23c548b603f8f95239a03ec67b80bd01ce093c17e82b10eee1ccc67281f5079e215464c8117245a490e2d18244a483093c92088551931490617e8cc105a20ac43bb8733017a045c6729133245b05f48b68ca4a39b039c02091cd03aa087a8e6d1cd245a3e5291fc6af0dc548b612782fd05621ddc39980bd1dee05ec0c38e171cde466e08b916ca30b3e5412782fd011e01fc8c2919b1a9e32dc16982b1066a46d41e18719244a48b4909523d823a059a912cd4f244e48946ed519b849e0bf48cd8c8305a60ac43bb91b50e661c6491b8f7d194a48ee0f49239823245b291bcc831bf6489464c522b8f821b428cdd077020a48d48f2919b246e48ac127808f066a0f0c919519b82f635f4169824f05fa466a91bd1e5020a07d4127808f047a0f0c9158334a46b093c90191cea46707d4918c5650489466e15887770e66466a912c037014946167ca807f230a489465b8ef7245b06147805225849e023c0fa80ff222a07541678335078608f40c0818319c946167ca824f230a32dc07e80412447487c8e7521784ee482e12d8638a40b3c5422c91eaa25f093c17e82d1225d46167ca918501fe477416782d11982012c8f1c1d90165477e3708321077d477612791cf85fa44ba8c2d185239b0b3c0ec86faa34f0c8407251859f2a093c17e82b10eee1ccc8f380411c2e045c71891851cdd466e70b8e6f022e46160f4916ca307114c2fb517f8096040c10f51778ee605442e381230d221af41b7471782320784388871723f21d640d0821b06ea0f0c1db5171a1c215b42a1516b83c206f4018833082c31cbc0b05165a42a0cd23eec24d00660ac43ee8070a2c7136410e484d85a60bf4047884d000a0cd28afc2f513ad457601c824d22b702948cc82b0a2b3483c15851378e6645b2899c3cf06d544be8b282b0a2571b443e083c887df0fbc1f68690a213076486ac04b0e85434e8c0812707220edc1dc832121a31abc2c086e2a1831c1c85fc72f22d942d61b190918f3a1e42847c75f0eed41de082818120eb010c8a350698382214282ac82f100216527d4c7db105d3db62d184f290ab01240ea874290a3045c42446f583e21bd219ac2fd0669213e1839224909b022c8ae46fd81161bf2425c05b225d1b6e36386da8bef01942fb400780ba001a424c307239d138e07a84e2908f022c8d343bb8d8e0eea421c5672181210608590909073041c899483180ca478a0b0c1e302c120b604591cc8ecb0c143b248298d9a45aa411c6cd22b120860278276903f1b1c884407580ae01d2038c05700e101de02b807680e7015c039407980ae01e2315c6c90c5518a636486288c4f1b2431345478d96151a2a1c6cb0a85068604681a08153022c05442b1811e0ac20d1c08d0345029604580a488470174211442980ba10a2213c05d084d069604681a48507016c1414479812211e2053c08b014d02ae04580aa86b31a5c1ac43578d2e0d5a1adc69706b5145e34a85168a2b1a5428a45138d2a144a1aac69706a90ad604782b48daf1b1c36b437b8d9a0dea2a4c6cb0a911516365854487031b341c0437f8d9a0dfa1bec6cd06f91aee34986ba8a231a5428846d98d8e1b6236ec6c70db9205e03091dc901720e441448039072202a3d0c8390f411dbe41c876e8faf212441647c390921f5a3a4c8490e911bce41886f28ebf20c43af472d90621cb238ec8410e391bb642086ec8f831f0c3e047af8f861eba3cdc7c30f351e1e3e187868ea31f0c3a8473b8f861cea400c80310011fd640187f48fd3200c3f447db90061f6a3a7c8030e9d0f9e41183e69023208c40b480d904620323ecc8230fb11f4641187d08f8b21543e2480790aa20423fdc855100d1ede3db88208df31fec37c481d8ff6207a3b0c7fb0ec11d6640e87588de3210c378475d90861d72368c8510da120be42786d0905b211c368482b909a1b42412c84b0da11a0e4178682903720b4341481990561a0a3e2c8250d05190e40c86428df3206c32143e78f8a0f9a006c6f900191bde37b800c8de71bcc00646f18de20032376c6ed00190cc6078805706611ec60f087b09def03f40209146850b018c1424ee98d2e4612718c05f23051c060fa917e8d531aa43804ccd8d561b0a3c5c09721a91dee04b90d08eeb025c8694773809e42fa3b1c0532119120604c84808173024c05c40b7812602da241c0990905121e04c84868513018c144428780c60a1a145c06305150b3604b82cc858b025c16242c7812e0b1a164c09705911cf604b90748597025c165443b80ca10ea0b3c06102cd020602f8080810f017c04340b3812602ca041c05f01051c7e04a9068836702540d941b1812a06c20dbc095036d1c2e0bc91b089ab0114847439d8212457a146c063051901fe03f901e866b42d415842b3852a03dc0f0824f011a0bfc02d811702e206f401890770e0e2104376873d0ec61dcc00687b10346458c15885ab09fe0de435282d50e09031e0bf8fe0816b0184020918280ff482c03f80b5018e3f5a099c06103e605f40b340c7860204cc0638eb9196234dc75f8ea9052a) (ReplayFast.packedGroup 6 0x784073805b05fa023c62a8c6f22ea27743ad821d09ae136c896475b81ce1d6a8bac1bd1c7a277c2e3863898df039c06680cf05fa112c03c8c6d8e0e45d438747438e863aa23b4cf9508b6495c7698769234e05a47ca8e8d18da01240258c5498db03dc1279222856731b463782b31c6d469e0b48f95049e0bf422d807f072a1d0c6588ea92482060c0be8eb51b82394c8a5804b00623dcc08a82cf0e0e1c2405991790e5606ec8d347699f2a116c3b49257852a33e23b4cf95049e116c03f8395241e03dc92b8cb124b63704024870b1ca605bc92091cf1d6a0b3c3b4525b849e0bf40b880311ee6490438387091d6a45248bc872b00961c9c15882b50d4a0b3c414834b01660df40dd87a902861e8408a8364a4af483c7ca807f1d1a495c00980490096460462a817102de36b292bd2570e164774744c16f1d11477692d89df24b2477292dd2411ec1495e91081e101ee093c17e808f0126315443489df24ae0ac492cc2cf242d495e02d87770ed645bc8d58f731c7531569208c55037a37aa910c1711c71483e7ca824f05fa116c03f83950e8632c475481f5079e091411e88550376370486980311ca605b408a92411ee61c1c38491790e56469e15a88290285116e7eb8fb9008203f417e8f95049e116c8f38ea9228e05a40c2817f1b82488472981150562078c907445b9f2a116c02080fd00ce3a3414b808308c6414222dcfd708b63ee289fc71d227d139638e84e488b7010407e808f05fa469c75c8ed100b6093c07d8ef7010642640bf8ea91ca6078c91082b124ae1dac14b845aa4af03ec8e7445ba3563b54255845b1d9d469e17e808f008203f402f809300fe3e543b1805b049e03dc77b8169030a05fc74781e10eee1de43b58733229e1d648d391aaa3ff0c8433551dd81ee4772746d1ff1d1944be86482769d1b01fc7ca87631d1a0784897925702d21c2c65281190092492412782fd22b1495e03f8f950ec63a340ed807f1f2a1d8c746824f009203dc04780b3059e4592924c2cf23c7076c059512f80923c460c291469d1b078412782fd1e2205a474680fd193206f408b924923c53a36788816901ee0784127805b05fa023c7468c99037a045c8ce912f06ea33040258e8f249707843bb87790ed61ccc8a787592356068c10e821b0ada0f0c67d83b90dc233f425c916d19e648de2948ca49d1b05a4049824f05fa01040bf8e8d1d1f487c1584e8d80be03dc0f0805b05fa023c3bb87790ed61ccc8b9914f0eb246ac39384a7234e48dc0de8117043a068c2b6912f1d1a080c8b68e8a9d1b017c072832122da3984747839d0bba3a3291bd2391b59469e0f08e3b037a045c10e81a30ada469c101904ea34f129c0728321234e12bc82951a7a2da3a1a71dc4a71c6e12b42578e3b1c7e080c8d351ff81fa33e28f1c0cd019e03dc0f083b70786086c3adc0cd019e0bf43ad875322eb10948ba924ea2ef478c1db4f119dee33e23b4d21713bd1d8e7ca824f05fa01fc3a1828f052a0a5c3b187691a9e32dc7718f011e460b4c0768045056246d438c9225030a45dc89181bb08c2029401d8f108ed30a5c14a828f049e1da483b91ff079e46de0c1836a8ed30bf43b48d7d1c2e0b4c07681c1006e456a3b4c2fd236e0ac48da8719246e03ec07687691906355c1ce8d98a46f48dc84c91e50e0200b49258d56a36f0b4c90191e519051da667b91e51ebd1d8e14b8295051e093c02d82fd011e1da465b8ee31e023c8c07e80411dee020c0c2817f073a1d8c22d8ddb1cae3c747888f15022e07a48db47698ed203fc14b828f049e016c17e808f23fe3d2c800804120ee38c4041839d0ec6385c737845b1ff63fac08b81e91fe246de07d803f236d49560ea924d830608f291ac2450b4633da3b4d235030e1da2884d24d2339006e00d82768ed30a3c14a910919811d0e3a187691f2a093c6ca80f324a70b4c8e7525180e200bc6be524f849e45e415a924d86ea0eda8a5c24f05fa0ac43bb916f2295492e0dd80a48e871d0c78f524986ea46760d0919d0569491e78e84af095a3c943708f208e871da47ca807f0e863ff40b480ff03ea0f3c122823d03aa4916869922d9c72484e0b68e88a3371334631c3e908751d0e3a18c631ff944d60a192130289318e631804b030605f48cd91350e1e452a8cdd24101fe093c02d82fd011e1c9c352914b0e0e1c248bc872b05620ad416786cd06f202cc0dd922d022e00c40a186ed028a1a5c77485ab233548b6397923b1b59452e7b98e3898c749047a59241030605f46f5914b1cc11d0e91a924500964904127805b05fa023c6308c6310aa1d0c70b81bb2459491691a8f4b248303cc17e82d10fb948d607f81f5079e44ce1228c578aca08f262ac24f00b60bf4047913305a237ac62a8c57245b045c7b980310e0e1c248a491790dda1cac39382b50b56050c0a286a506f2484e774919b89f646163e28790a26703cc12782fd0fba0ac46f5877722de3dca3b4cf95049e023c03f876902d2466c8998d4f05a603b419a83c3242544ce0b4918501da44cc6be518582d2093c047922d19060b4c8c2522d82d2041491a9205808a451a8f1c3210dc5473682885df2071466e3b4915719f1461619a83c306d633923b4d18501da1da46a78c83233647946be519b81da0bcc9018d7d030e27b23b4d18501f6030405e80e71f2a))) (q (q (ReplayFast.packedGroup 6 0x45c69188171a2945764fd8f95008242648ae91ef23b94576020909913f63e548ae91ef83aa45d67f0824f1092045c70b49fb80fe3e540dd89fb23de45d46418cb7037a326490ac049043d45d690a91751b09485690781bb060a093c047805b0df60b3c158838f0ed646ac90a8340a43f017c0c28838a42b093c18281bb0df60b3c15887790f66483c1e18ef7242a3c240de8e21242f06147f05215894e0c141bb83a70da63d8431b8b80a3df27ec0dd8f95060a093c047805b23ba33b4641837703d6024c15a876b23560d7c2538ca500c247ba8eecf95060a093c047805b00be47746c2837703d60ad43b591ab06be129c69181f302f603941c78872a3bb0c14127808f00b61bec02082cf05621dac8ee90a32132480e8fd8fe0a3bb0104049805f1dee38c411380e5094e46ac8afc1eb03d239da4fdc1bb1f2a01fc18a915d22be33b465b8377037a32641c7863713f60d7c652817919c9457e9078315060a093c047805b22be47746c28d9b244e0ddc02182b50ed646ac1af84b91a4636340bb8459010147760dd91a6a2bf0c54182824f00b647748af8d92a3bb483c18a81bb060a093c047805b0df60b3c158838f0c6e1dac8d5920323b9483e0f581e11e11480e257902506ee2e028eed01d1e3a0d7c0de8e87102e38da8bad227102e45d28b2c1bb0df602cc65b8049037a32628aec07f062a037c182824f011e016c8b2824322ba16848ee8ced19fa33ec1bb81eb097645ea8eed0a3234e473e6c2917586be348a8aec0df047a01fc18a808f22ea457c8d38ced22ba33f28d3c041043d45d680e8cf72146061c8fe5165866e0f4c6be86fb19c9457e0478d851b3645761bb81eb095e45ea8adc3d31efa47f28acc31322970f441a048418b462102896c203076d434e02b871d0fba15b416c907a800b002c383807100060014424400b86ee0c1c8fc9179217e002c15a50c187a20c4c53b50bf86ee07ac0d050a186263d82847c3cd06260d02841c3ab01c940c6189820323c13f5e189810723293db61018e08849b0934158908f04e13d8633586690b7618e26b9c1e11ae53a361f084228eab1c4c3aa4331805e06fc1984e6987ce2062704c321214136662da863898df1cb438a407f80fe3ff2636d0530976413a62fc8171cdd01fe03f8fd698bb03ac386875920fe086a4e3c2d722b91d8e2e3869084b700bc074915a810b070408b802f01d2093c046830500b601c43838709229245e4376872b0e4e0ac415a86a50b560b5c1bc913480ff096c03f8f9500b60bfc3b180f7010a3afc69b808f049e0b4c15887770ed645bc4e38dc10e16394c0f191ab18ba32c414a802f02de01c262ec2ff1d7e34dc12789c71b820b4c04780f7008606148b28297228e448c9178ed4938f03dc0e1803718d9021604289c71ad631740b8816f1c121c2c7344c5d805e06fc62e8c5f052a078407b8395066201c4383870923f21c4c39580a505c21b443d78c6f1c121c2c734811920c60682637c1170f62050c4ebc34906f5271e17f824f1b2a00bc74643359dd243bc1bd40859f720cd4042484d8e16345219ac33519f200b40b48d95037e00ec4268297224641442309030909b03dc90a884c866b0bfc1278334810b093c0f0808d01ee0bfc02d8085052e0cd401689c713ae31bc16981bf006e00ec15887790ed646d43ac91ab0e32087405584d71b321c2c0c28e7b21063a1a6ccce371c7a042484b4c6f805a3664691817f0e16448c68a8461007e36224e3c2ff049e0cd400181e11b2a0b4c8ac43359d1a3652042c24f066a02144e389d79906329401b870b1931271e4e3870b030a348c169915e938f081c91381dd1ec200dc691817f138d021619a824f040e0bfc7468c831a4605fc385922701090cd612782ff00b631bc19a811903c2023407b8c8305a606fc158919d06ea492a19ac02d049e023407b8f6d030a0cd4179920313ad0cd60c283349edb093c7b080371b293d8607b92531a2931be127808d01ee0bfc7468c8318de093c02181851ec2355c19ac36b13be0f0c92c83349ec309a416882f313ad3a3607b81bf18d931be12780f7040e0bfc9138d9518db0b4c8ad47639f2a0bfc12d807f0ec63afc69b8ea9049e0b4c0768c6d19620a548e74c6da3ca1c0475a81bb22b91d8e3b18fb884b7096c7eb4729a17e1ca43a98143043631561aa87930f760f1a629d16d0e6b1cd437b4c5181fe3db212dc25b1f712a6e86091c493bb0f3c07f81f508b705f4869824484b7116c7ca925704b51d0e08181db043d096e12d81031f2a116c03f83950e862774658925b1b8201243858e5302de078c90f8a9a93bb096c08187431f2a01fc74689dd0e163a2402481e10206492454dc0f70206093c02d82fd011e0ac43bb876b22de46ac03c84a7087a13ba4eed22118aa012c8a582cf242e2b123b4c5d70c311d0e8d3920e84b73e5422d925704b50ace370866a84b71da407f80e71f2a093c22d807f072a1d0c1598c5118a632c44ee8dc10e16394c0b79241239e3ad4167882104b2096c31c90c7153620a455149dd849e0bf41ca81711ee61c1c8bc82b1056a0b541a5837d22d22112159c76901fe1d0c07380cd019e3e5417e807f1d1a0acc0b49241209631bc8288c6d00e200d481885cb1ec105860b0870685670acc3858e89056601248ee475b87d2105a159c2b32442) (ReplayFast.packedGroup 6 0x1c248a491790dda1cac39382b50b561a941bc8197028a13ec341870306c9001603f8f9500160214182824f011e016c0028035056a1b341bb837918ce361401780710e0e1c2438691490e3a1c4c39587590e4e129c35280791c423df478481bf014e08742c884d709e2407203cd1f91cd100d6182808f00b61ddc3b5916f22e646ac03880790e4e129c01a802f087a107c2eb8d8918c63632002c07f1f2a002c0428c5d1fc2317418287dd01563c246348c67000a056c19181a31c4205e44ed87671eaa208490589de8ecf0c1412791c50e0e45248bc8727056a1a941bc8365084344041e341a3860a093c047805b022e00c40de8071233a1c1c384870d06f247e48a486ed0e561d640d187270b56087427f86a521a644d2055c09300c20c14127808f00b607cc88a8e21022e00c4038870722921c743768727094e10840729017062a409429484bb204100161e180ab1eb200146c283311e110016182824f06ee001491482b50376489c3bb916f00e200bc6be81790ecd3d6680f8c5d860a093c047805b06ee001415a81bb0eee1dac3e6916f22e646ac8e2807100f21c9c2538035087a107c2eb8f5918c63d6a055c3d3015631747f04e69822e070437681a3014e05142d5842109fe100c7344c5d849e35f47be8a9ba0d2385a055c3d3015622ae177804b016d02ae7f08305049e0ddc15a8f4b0eee45bc8e24085860a093c0428e7706ee001415a81bb0eee45bc8e280711cc200bc4554085a2be0c14127832306be319c63480851e1202ac6c2802f037e01c412d82db18b902ae8af835f02322a6c7aa80ab237102168af835f1fc2046454d8f5518d2319c05591b91b0a02148b5d1b71c4102ae1e18305049e02ac73b8377000a0ad40dd91fb0eee0f4c8b78e57238a0cc473088ab8f9a348a055c3c3060a0d7c7f083d31e1245ac71083311b0a02ac3eec2cf05de1f747aa40ab8092478a005cf9500fe002c05588ab1961477632d86e29157041c18988ab068146fe8ac8ea8a2e33b148b2c107188922ae1e68ec481570c1412780ab019a041c080810b190632dc0df81e1115644f66528ce50e1627ec64c8375022e4672455c1e106260c141278119233a0dd41db83cd19c902ae05588aaa10b32946728fff83fe0f3438589fb19320dd415a8779229e1ec422d8cb69157423c672411b879a07d438081bb249a37ea063c11b067502ae18980c70136456405581ff1e223ffc40b81dd1156078478048ab860a017c127808f00b63c04842875304360f0c19d82cf1b320ac4455876b01ca129c8d55085a2f2311a7ffc6fb1e2305fc8c08013228d02ae8ac8305049e016c39f80ab1ff93a3e2da85cc8df706fc78040ab81360c4c04783cd188a0cec91382cf05621de43b591b50eb246ac38c9225014a02ac10e80370076135c71490851c6d1bd60dd81c1047a060470b40c7860a093c37d86f5018e353c0f08817244e345408b919d06ea35f44fdc1ff06260f341db40c783fe017c1898305049e023c02d8093244203942538f0103c2031c3928723037646d43ac821b237e0ac237ac305049e016c39f89fb1a4635f408c8313079a0cec16782b1188a489c8ce86f506ea44b46cb4c4580863c424fdc73f211e3114737809300be0c4c182824f00b604648ce837513f6080c7ff86f5188f472415849fb860a023c02d89fb1e013116847873f060a093c8b282cf05621ddc39992391cdd27ee072913d076d1bd608c86f48e7f07840f48e568df71bec05a8d7d02f6426400991808df71bec0dd87011a46010484c8e6e8e0307d41e88313060a093c0f4811922111bee0fa83130e0239bc182824f00b607a40638d7c82370b3c15840c780be023c04986fb01ca0b3c253917c80173e54182824f011e016c03f80c7020e0404085810f196233b465b8c83241e33dc1bb81bf0e7e467415a800b043a000c3b587112356135c05340c79f2a0c1403f80c71d9a32c408d8ea90e5234dc1af8e5313f6271c75a90c302fe3b124fdc1c3102e3702394c35f1ca64884762411b860a046c0dd911b1a6e0d7c4e38e531d6a05ec861411b86be394c85183d31d89031e7ca8305049e023c02d807f13f63a3c90791dd018e31146238ced196e0ddc424884f0e7e0ad408d82db043a1de43b5914f235621148b881a4818f0c144e3832323de3d5486180c7060a271c907824f1cee04648ce8379242e39dc08c8f09241e388401b8728a3df0c144e3824f20d20d7c8f788171c2e37ac0bf90c2a3df36b473090c3030a39ba8eec09b037e489c65b8f0906be205c72b4e8f849e05d47478ced20d20d7c64c8f7d19493a3e18289c72436093c834835f1d1e05ec86190771bd505d604d81bb038245746768dfb06be456c65281f302ea08f28aed15d1c42010c90c515d86be3a3c85183d322b6385a747d0771b5927ee7ca8305049e023c02d807f13f645749078e8f19da320c65b837706be024c39f82b5194a08743bc876b00c2453c8d581a5094e15b467d82010a5203946798315097233f2747cf95049e47747ca807f23de3a3c9108fe09d1f47bc73b8305049e483c02092111d1d47be127884906be045c8f79221102e385a910c05f02fe20e28f7cdad243e39ba8aec9fb1f2a093c03f915d19da320c424835f022e329464c81f302ea07548ad823ca2bb27ec7ca824f22ba47766c2884906be)) (q (ReplayFast.packedGroup 6 0x116c418833108c60b3c15887770f9640e48e6842688b73c0407c8ffa8663010405b40b5879a0c4c59e4007800a3e5403f8007016a0cc43a9845b190603ac65b445ba2ca116a198c0071f2a001403f8cf9243e0cc222dc0e706be317a05ac00700fe3e5400280e7016a116c3b3d07719c9116e073916507a6060c64182db01de07cc91a40b58262026c0ea80b48663039c40b9202816b45741988ce4800f3e54127800501ce01fc05a81a5000e135c22d917489af135c08b88490ea736140758f0889af376c0758d1488b7488480f824f06be481c42440079f2a01fc00280e7016a001c8ba41a39fc2093c1bc40079f2a093c03f800501ce02d40d283d3000e061c0d181f32461069667688511931001e1e980e705b6479c8f28187010e001c8e780ef034a3d5480e829308c6408a0d2c24f06be02aa0d1c0e7030e05d61e991c10479001e00382f7067502d605a922703460d7c0d2825b2442487205ac1bb02ea0cc49018d7d016a3392198c19705b6479c8e742db99da0d7c652425b993206f465b41a59cae06f46d641a39c4206f478440c589f2150a03cc56702a9002e08088aa800b00147dc4007a2ca041c06f8315000e077431b8a34800f061c89940059f2a01fc0058005000e3b4a01ac10f0681001e189803503c2001c780810b2295001e01a81e103d2001c14880c506260c1412783cd0346353c03c876683470f3401a81e103d2001c14880c503be0c4c085833b059e116c12783051a461f7412d81c11b5903160d18f4b21823c02003c03503da07840ef8313060a093c00380c50e7e353c790802f00e21c1c8a491790e4e0ad41ba83c10dc23c942f185291e29031600381a5006a077c189830507a21d4a003c1a5006a0b6c26b8101012607b40f080c503be0c4c182873f1e4201844ed8e092062132c7928f1d1e2a178c22280070e4d0b6e0f081df06260c148e28707249e0f4478041a5806a07a40f081df06260c141e6924f0e0e4714038802f0062068c4268d2283470f341898a771cc227747714035860a093c02d81a3006a0a4414c82db1afa3d2c80083310216043c7808ffb037e06942e58fea8e1b114c21d433186260d0418983d11e0206fc8e4825a85b70b6c1e68313011e1c948da870d05610b6e847810f01a20f3418982db066206fc3b3c25b0e1b0b3c19e4331821e042c06883131e463c7492384af09563c9478a85f30cd50b6e6c984af095a366c6cb86e1214100d60d18767049e0c1401a82b10e1a0ad41ca86cd064635f4780833105b6318483f476783461c34189830507a207d43a9d24f0e0e4942386c24f060a00d415882cf056a0dd418983cd06761bee06683b683470c4c37d87530e1a1d640d1829123ea0f0c1e68f4b1e0246a43e641a3860a1d4c383824f22f20ac416782b50d9a1c343ac87671e02317470b8c61034531761898101009202cc0dd914c93b701840ff80e48ecf1d4c3838305049e45e415882cf02020c4c1e6833a8ea7040418991c523ea0f348ca8f4a8df70f4418991f489af43047a54005800a3b4a042c6af0b021b9a002c00b1f2a01fc00281010216043c042901e834b00bc224849700e646940534085a41e0c14127808f00b60ddc15a87770ef21dac01a916f229e1d643d991ab05220d7c03c90bf034a044c001811700e6021437d84d70786317478091631ff51bee72b91631d0d02166ed91631c6d01e691386fb1a4606fc72b400580163e54182824f00fe0014148807903d6483c8af8f551fc20f4c0cb91bb0376276c6c2407980163e54002829905220c14127808f00b601fc03c87671eaa408c7f08d85005e31a478481bf04b60b3c2e59013010a1d5c3a9916f0e3a01cc253843d089213bc80e4c6987a645ac54dc1c113b7096c16783428ecf01fc7ca800b000a0a4403c8305049e023c02d8377056a1ddc3bc876b236a45bc8a787590f6646ac38c835f094e1d9c4ed8a9b023a1bec85f81a50006135c03983c3087a31746be8f01014e087426d859109da3fea62ec17906d51bee0dd8c5d18ce1bec6be4c67809e318e08e817902a131766ab81bf1dc52a6e2538d231cae00bc0df821d00e6164426c843d09da3a1a4edd227217e000c08b80731a2a376c21e80a7043a136c2c884ed1c6d1d9e7ca824f06be01fc0058005052201e43b3915b1efa1f768db8e6e8ecf02ac0f9837907a605f4341d231032d0de654d8d7c832f07cc0cb419b9aae41a46f540ab9a4641a46d6407980f222ac7aa4079860a093c047805b06ee0ad43bb87790ed645bc8a787590f6646ac1af80ab03360de485f81a50226000c08b807300f2135c1e191b9087a129c771821d0b2213642798f5e89af0ddc6b983a71e0215dc0bc8f2107cf08040b340799bb637ac10d82ef00f10de60dd87cd1dc606f490a8dea83370184253809303e6039418a819b037642fc001811700e610f40ea84a71c7e12bc6288e36833707cc3e68f4b032f0f4c0be823c81570ddc73087cd05de06ec9048e57010b086c03cc3c3068500160058f95060a093c047805b00fe02140ad800503d6483c6338c6900f2361401780710e0e1c248a491790e261cac39382b505621a941bc819703360b5c7be80a70dda3d5471085ab028a13ec201881920260f9c2ef85cb204501e60f58c6918ce483c182824f011e016c3ee91151c42045c01880710e0e) (q (ReplayFast.packedGroup 6 0x4704085816903ad031e1e883d322b63f82055c10b02d202ac06381a303e6096c1e8924284b7031c0b48fe1049e096c1bc40c78156042c0b483d3018e07d49228244818f0f4c0858169248607cc9098e2106be36b2055c10b02d202ac1e880c68347068c73740ab8156093c7f0837902d202ac7f0825b849e0c148fd8e1703e6059c08b80131c1d068e0b68e168157042c0b483d30156031e0fa913281570f4c0858305049e031c0558e2115363612055c3d3021605a40d180ab03bf07cc34141a382da38e2063c3d3021605a40638013034638840b68e7703e6059a0d1c305049e05a41bb81eb03460ad406f8779047a453c1af83312411031e1e9810b060a093c02d80c7203e068e182824f00b605a41bb81eb00ee0ad42538779229e0d7c0d181f303ee3a1c2568e8a8347024c11e80e500c24822063c315203e07ac03b8e0f022e38dc2578e3e800f3e54182824f000a01fc0638007196232dc0cd8ce51962068c08781df211e33b20efc1a3021e0c140f0824f00b605a41bb807706be0ad46528779023a1ecc0ef825b190606fc8e4884e84b70c1408e81df00c2129c087809301ca080467d84bb19fa3d8436991c283bf037c0b341a399ca33dc0d18ced06260c140f0824f079a1c2c6528119211e03340808c83037e44220d1c1e1049e016c03b84ad095633ec679835f246d066e65b81e11932096c0b5913d0349001e7ca8305000a01fc003819b22e2077a0cdc169020e41d40b490c3060a093c0d181692186041c02f8839228e021c913801108b2066c3808f11206214c2003c07f000a001c7ca402d82d241d2003c02d02d2001a016c305005a077e0b490c31d52370475a816b1ca63b149108d370386271a016c16921860c14127805b005a068e8ab92270e8500b60b490c3020e017c0478839228e489c008802d03361c0418983cd1e220cec39f82cf05621dac8da91ab0e3238ec91280a502d6348a063cf95000a05a403f810b018e068c83b878f03ae07d40f982da834733e418281692186068c75a81df0376271c88d8d3683bf05a40ba8ec4834705a4861810b060a093c0d181bb03be45d41e881f52485077e08591e722b21ca20d1c10b02ea077c11e81f5234e068a0efc3d11dee068a063c07f02163e54127805b000a05a40ef9077196233dc063878f03af075c11e478f87a2456c67647439afa271c7a541df80fe3e5400281df19ca01fc0028f9503be3b1403f800502d23e540ef810b0e861e3c0d183d124651e3e8ab80048e8705a4085915703460f440fa823c83bf0c140b481df1962430c8f381751d6a34dc0dd89c683bf0c1412781690e8633e2063c1df03ea07dc67680c719f51d0e08590c323ce45640ba81bb0e53066c380cd85138e3d520cdc8490336045c4e38d1482eb042c0ba43f3849e33dc7688e371ff6042c8f391591b2641a480e430787ea0fcc34840c7895a01de047830706ee45ea003c10720e900167dc8ed3000a001c07480f501e2039c7ca807f00ee353c6c980c70e5236146be81f507a21c2c0c18d23047a06ec380472986be3df469140c79a2a045c0638d8507a2065e1898034818f093c42481bb06be02ac0cb837880ef001400380f501e2039c7ca807f00ee1d0c063872907a21bd47fe474385221d0c88a81d505de3d2c7af83d31081031e03b8005000e03d40788f9500fe031c784837706be395c7808179071e2762063c1d51efa031c3a98765a3fa3f823a9c3d30306168c12040c7a03a0d7c7434077800a001c03f80c700ed1d0e0058ee2818f03d407880c70e533c74393cf0107bf0c4c126c3cd0069031e0739158817f0fbc20b4077800a001c07a80f11f2a093c05d80bd017e016c03f80c71e12376c78e8377022e00c415a919d0eee06ec8b791730de61f341ef8ee3052201dc393843d083a175c08d8f14818f001c7ca824f000a02f405f80e700fe031c148824d1fc2385c7a58377022e1f340dd919c849b093408b872900163d52394c24f06be21240dd87cd032e3982126c00b1bd5031e002800701ea02ec05f80e71f2a01fc063824d1c2e045c0188fe1049e016c1bb82b50eee45bc8b986f300ee1c9c1ef843d083a175c08d8ff08663093c3c7424d81ce03d406383d301ce168c1a0817b81c613c208dc4bf0875031e127901d1c6e045c42481bb06be3a1c0cb8ffa800f00140738f9500fe001c65880c71d9a046c69b80eb237d046e8b880c71d9a3f5c75a804101ce446c75480f91da2046c14990971da9046e0638ecd1fae3ad46e0803d1d8a3f5c75a8313017e039c1e6833b059e0932063c0e70e5234dc07780eb1da23aa476280b5a3ca061c0438eb508b2118c16b8ecf1daa177c1498764800f00140738f9500fe001c05a80c702f6320c0758cb719ca1c2c08d8ca482f7459483b8330818f02d40bd8ce50e16329408c8313079a093c05e80c68deb07d492a417b81ce456490f8f0101f23fec060c0490e8502d612780bf01ce030405a8dfb190603ac65b8701210902d605a817b0661109e21380eb01f2364a213cd4f01de3c72198cd7d01d63c020bdc0b501ce0f440fa833102f648c4851433183ea0f440738d7d0dea1c0473740c18182326467280e7017e02f408b824f06260f347ff8ca5018f44dc05f80e70eee031a060c0930626093c06080bf01ce01048ac80b51dee020c21e818d03fe) (ReplayFast.packedGroup 6 0x229c496893292ef15bc2a24407924e007c069816712ee35e4203801f01a6059c2b3892702b603540498095072a0edc11681dd0262158434986cd0132025c1a5869f1d9223f447b890309f2144c3f087e90f8a3c442d3863912093c46366863d105d3b2634f834b06ae42441b24d79812e02547648fb306ee3f8a672c69f06960e5c8814977812602540be817903b9101e00f80d302ce159c49386cd01aa02640498407040e08b409983b7199a25ac4bb893f0d2a0e5c6bc8fe1079212549154407803e034c0b38567037605a4049809503ba04c40bc81770ac233344b5898912ee244427c80990126025c8c387990fd2145420284071b3226c423b8d7d19ca3ec415488469a73070c0de8d389df70354064833e9dc713e43a9c753104920c641885109d9b20fc35a4dbb9b76070c6984d0f837a06fc6874d538382354a70acec31af2070470a492d81263b3476a839712593b566bc81bf1df524b61cf892d010a24841098f049d9b02547508ec304260e5c1cf8921010a24b2762c04d016d3a5e363863f0c8e447a131c26304ca1a42159c4cf05653a2e12a82869d13043c2784e7780b6092c376470d87d21c32737c09109661c72735c1fb070e06c2734c6a10db139860fa80e49caf042c729c1f701c93926187833e9c770c3c1748e3984ae0b12710c1f506260f441db4e0f820a4812429c8531065149e285852707ea1a426abc0611aad382664c80e5012a0e42688c48f091634426fdcd8906e137ae3498ddba32641926d6d22d1b5a05b474b86251cd536b670586251c9136360b68e6c9b131aac6b9c36b0d85355e03285309a9f13343714cfb85a633ea67ec04f02a933ee0529199055d33de18983b699e713e483e4ced900220ba65bc5a109d932962548c689933025c18c80e4990704ac8364c6d8b3e07641214c6980b244e2630c2d3049e0aba62fc1e9226e1d040d0484f898a213a62ec1fb070e0c641db4c47870e1dd21a1c629072a0a9c1c5433d8686033c19e4b3da1ae1ef254dc27d1ef129de400885c93bb1f9442c415382b2004c0a949d98c2e42924e3c319077d22ae34a882a90a30da4361484f87e210ea426c103016d2126026884187d6105a41cc3470f360d52418c7e9105d20662b7859686ff0e6c1bf47ff881e1f76281851e8f930d1c1cf83648f6720ac408862a87db1a2c2e785cd00a60fb420b478f8f52435c8c34783857e0e423bcc5b50c651dae20785cc8ecf15bc2a347558fd220f487547538fca144a3a1c68107011cfe34d90ea8e5320d487547278ffa1ffc3f188370a2619d487547018b7216dc01546fd840e134c2cd46f594960f22341c3210ccd14b609f81c889af1abc37344b9902220aa25bc3950791116e8b48746884f0afc31a43f38da219cc8754379908a0d248b483808677161c3734331857e0e2a16dc34907010ad637386e507160c6c267866684b7464c875424d811a022c11ec213038d085627c8548840b004c13b41df8bca203440c41d784361d5405241d5809a087a0d2c7130f91068e3978710833716ec319419781da124c01d86fc82eb3f4c2208fce818f366c2f18d8c817b0c542618666816b07e409281b08157155438f40a98d5e1b9203fc0a50eaa087203bc107005b011c846400781de00ec24b80a8800b3ee4002807f1f2a001c01680f101ea03a478f904b1ffa3b4c03b8d9503aa1d4a03bd22d1b2a0c144ee8331203d00b6003800502d201fc055802d19623aa402f80eb107234da016c0ab000e3e54002807f00ee02d405e8ce5000e039c0168004817b02f4182824f02d2459465b8215018e3294385811d19da0ddc15a87790f660e9c369816701be03841008cfb0daa3d8467e40c7a2ca0d7c1ef8cec816b0c14127819b1ffa05a402f80e71072489c84784d680ef02ac003800502d201fc03b845b084e031c91080f919ed02ae7fe80071f2a02ac0738cb123ce34dc07780b51da102ae03f83d3000e039c002816903be01dc00380e71f2a093c002807f07a602ac83b8ca5032e0692055c0ab1b5a068c8ac90691ced02ae0b48119015621248ac901e815706ec0ba4077800e00140b4807f00ee081c07c8427015633da03bc007000a05a403f80c700ee001c7ca81d700fd01de003800502d201fc06380071f2a001403f807719ca455c102407781ce0f4c8e080e722b201da0ebc1d70ecd08167fd80ef1af9075e073916507a6329467b80ef19061bd40d2c35f19d9068e65291e71a45031e65b84270157017c41c407781ce093c0b483f301de0f4c11e81bb034a479c68a88511b09001e76980ab000e3e54002807f0346096c03b82db06261c9c0b7824d1cdd01de0028f95000e02ac063901f0346075c06f80e1040a483c127805b00ee413c63684b7207214b43738f6083af05a491e81d6818f02ac03f80051f2a001c12d80c70402075a0f9c5c30f05031e9078305049e016c0b481f30a52407c81c8077018e12e482983150069096e12d81a303e60b6e3858ffc84b7068c182824f00b6023c907825b01be03340eb820105b6407481084ad0e4a46d462342db849e016c03b904b095a413a0ebc1d71d120d7c72b425b82d248f40f9ce891e3d075e784816f1ced068e71c81711e3d031e0308077094e059c00f8013022648a442481010376039419b80b281573b4c03f80051f2a001c05580c70216))))) (q (q (q (ReplayFast.packedGroup 6 0x220604b8943110206fc0e08dce9103250c04980971a1606f46a2486b8126025c6aa81bf1db9188604c80970c7e18822a0c093012a0dbc11681dd026205342b08541230e1e643cd87e910d6256445d895c90d71b34349888e8a831b3434988f711fa240c3208ee280f30acc06a802122a21504486836900f20f3c1e9856710d521ce23b862690e33ce472e835f1e5d21ae049801f0022025c01081550ac20bd413b886b119625b444088e1027a21c2435c34710d621cc48d887d827a0d5c43cc61d117521ae1a3887910d521b609e88ba90d7461c1aa887d027a21ac137886c90fb232413788de90f31b2c34b879b10fa21e409e8959111e237a43cc79b0d9621e4436888f8c821b4243ec7990fd222ec46488df10e309bc4908da68a83008400f835306d20acc2a0801f0022054406b802310cf140c35587dd0a6a460c35f454186d21504433888f10e204fc43e488f827604e447e486790ce226409e88a28a83150400f83690022054406a802122a20acc06980c91236228c447823f0aba24b2447c8c906d221f40648011228e024c04a893f11de05bc64e4541803e0da4008815101aa00848a880c9228e0acc0698097012a223c44d88671132224c1a583570f221e643ce87e9115223bc4888c8f190e0d7c6498513078213e42a088a692230d2c0b7891106ca19d428948ef9b9a322c6d2835f052a37541e68dd091530da400f801102a2025c04a83cf124224ea447c01f06d200440a8888f11de0d1c1ab87990fd2247c45449219c460d7c6ff491f8aba247c45dc4f90a2522a643980d30192248411f88a8911f007c1b4801102a20354010915101920acc069888f117624b411f8f1f033222a44be493f9b4634140df8da4925b0acc06a802122a21aac06b80230d7e24b404290d10b020f3c29885a50be6115c21d492d856603540698097012a0f04496893b922236aa496c0951c460d7c4c681991b6924466d483771b4522ee1a5809510e222041ab81990f22368c6da916906be0df2447c369003e00440a880d30192157411f888f0a82035406983c111762672447c0d501a622a42a083c1111e22ee1d28ce49153083c6ef48958a261fae1ab861d8f361faa03cc093003e004404a807903b91236116836e880f0044179c02104ed0ace06a80d30126007c04b8167124e101c159861d091a22541e08541115227ec1b488d9122222d44c48199105209a413782f311d522a61598ccd1375227e0ad8364912b007c0698167112a333445a8093012a343c7618f7d1da922561b4889f1169123630e82b3080e249c00f80d302ce056c06a80c90126025c01083b70696123444f88b511260d4c44c88a906ca1e7c3c9835504d209bc44a834105e522a635586a30d4a22ec45490e70dce1afc29185ed8bda1a42246cccd125a24fc45a834b0d9a034c0648099012a27143d7837d03322624284855d1276156c121899912d6215c42e856b04261f5c4008599091a3c224e2c09510be24ec4c481991d8524ee04c80950a1215042ad89c50ad6207a496c6971221227e0be817919c918761598407124e007c069816701920e5449d861d113e06646db892d010a090c70a8ccd02f23c7a70ac397127d1eae40887aa9b6f034c00f816712660acc4dd489f916a0e5c499889e9277007c06981670a8224b449983a5138924ce1b48ccc8c3b26241cb8ccd06d224ca159c927056618746db8397127536de069801f072a059c06a80c9067e26ce1ea817d07b1250e0498097012a34b474f81c31b6d24b61cb83a51285187604b89270566035c06a8099125a3d8431b8e1513660254769861d1db53b4e04c80951da5187634986cd0c3a189436887af1d930d2c1c049b3874a26ca70ac0d3003e249c20382b311620e540b38dbb231a35224c6c3a51319258617a80d512c136ee06a809701260bd44b0c0c9068124b635782b3072a1b943738523012e035c06a8099003e00846cc866706a616cc34844b9897218a2159c4071162249c0ad82b302623b2448646219b322582159c92705660d2c0ad86930d9a1f5c3cf892c8a83026404a85090b0e156a16ac6cd0fad0ace16a89271b76056c06a80990126025c04a862105ea3c8431c85bb0c6e1a2c2d382b30ab6035401091510132025404b8e15000a1a7c1a586930d9a24b4486879f0f261e9c413835506fa0dec2a082d911c13c864d78e158c7e239a310c92705aa36ec1a5815b01aa032404c8093012e27ec1e8833f05ee09a46cc892d1e4a1e7c91387930f4e0d541bd8621120936ee00f80d302ce463400f8ce50266343e04980951c2924b634f836485ab1a4c20389270d9a056c049809706961a7c496889f06ca1e7c3d087a70fae1ef483183c706460b5417a8894925b034c06a83b7080e249c00f81670192024c790892d0aba090c67281791daa02547614ce5812602546878dba925b24b46724f218d3e0d2c0ad8f209a93024c04b83771ada07047054d0f9a1e37540e08d4899cb249c20388a70d3e0d2c0ad80d501a6024c1db8933072e33941b28d0f06fa3d2e3d3879e9d47437442c4dbb9b763a8a766c79b1d993c7e04980951e3e3712792c093012a3a8469781c31b713c8e381883e9e4306641be90dd0f513c7e75681c31a753c5600f801102ad3c4627c85130fd220f48324d79869243b2496cf7d003e034c0b38179080e) (ReplayFast.packedGroup 6 0x3cde2b384169e67094c0dd81c300ca3ccc6c7416182c23dca799c0cb001e087a769c43d1d3f03740658e9f09e5332e769806519960a447a0401b801e006a797c55d03653c860e18f209e4b023c12786f09e4303ac0534f1f803a003c2b1841698df00dc0758c6e9e2b019403186b10c011e2617f87889e1320fc35d4ee38f360d6a76ec68f1db71a2429c4ed58426166a129c2531d8715ac6ab4eb78d6a444c1ab4eb180ca3ac4753cff5088a400a301c60300ca017c85b8d008c071114223905884a710f412986031d4e3b0c22284411d6e40d42ce90329d87094c7538ec300ca10f481f84491d6e40b2761c6030b3a3b0a769c323052a332a761c06520893a9e129806500be3a9c67a805f087a33fc21f8eb719e13af642991889d6f0074007851d082d3ac602f8ce89d4f180c74fc59d1aad39f635386be9ca33b344354e4781b6032c19f4e279e06111477f4e079c0e3d8a301c603132138561af90189bdb01940318f909ba340fc225904684a7019471a8253088e391c1298603087a37444be8441088a38ac70a85cb1bd938560318dfd1c0f0a444664dd1887a094c2208dd09bab15940d94dd18ac6007400784171c59094e02f8c9c84a3094c12887c48c0716443014dab8f2e1dc415146038c0610f406e80cb09e636aa6e7c5b30b9d212e10c884a9b6f1a2c34285349b57258c02f8cfe9b5318646d2c5b30ba5180e301860712c6368c6d284410c06258c21e8cfb01ba032c03184f31f3640cc2e58f630522235a6d2c963087a36926d3c6b11a09369606e80cb00ca3692301c963087a037406580650c063696279903e8c07111c4b1843d01ba032c27990588bff180c34285fe9b47433c35d4d699fe635562208fec9a9310f44be4c6f838631ba69acd351d4e07046a64d35838606f469a4d4582de36ba654c06500c239540b68dd899171a6c36b4c8980be019467a496389b6258a23cc3e308f131ee3578d0498f320d43c9835498ef31e46458c77037e322263ccc7918f607046544c79838606f463c4c6f814e31bc0a24d259a1e338a360c6a70d81348613e88bc992f11142248e26992b325c21f8c949a1f11142248fe8834b06940534d0d827a145a683c35f19dd33ee67d86ab0d7e234403280631a1a343c2228d071f21343e031805f1a0e3342686c617129131561a38c549a0f18446834ccb80ca018c02f8ccb1e660a6c7b84d0784fa267a67dc6ab0d7e33ec30b8d069a170a3c1488cdc9a0f037406d80cb00c6017c1a084f319fe3e6c7ec829511a1339606e80d900ca0184672858e9a0b019403085030a6933ee02f8d0519f633fa682cccd06d201940308019001e33ec74886ab0a6a140c0aa8e4102da221a67dc0dd019613c24fdc9fb10d13396284853499ab00640078154998b0e7c40f8ca3878e31163e0885e93f709f444249c581b6032c1a049c1875a0f624cece1319220a646f949998c3a461a4c6c29505223cfa4bec0dd019613ca4b6c2ff109507ae0f481eb220525760aa856702a1020602080fd01012566856843a8f6f133421d477d8b7618ea3b6c3eb090115562aa906c8e4b44648a842fd85fa33ea32ac50b07f21a42196c0fd01050a0e0488625049e0cb414186550ed90cb619682b185621df432ac7b70ca90cb619687250ca9250e10b86f50d7518b6264862d07f2120a3f9c8110fe524fe40387908fdb018402f82390315071e3f681c692771ab4371492d8086448a44ac6750cee2252465c5b3119521062e785cd00a62102490c5b5057218d248fc6410146246e41587d9094924462b7854291fb102c209802a8ecb0e7c1e44669809a02e2310c669124e1d94310488f8d2e223a3b2c8d5134609f4049809705ea0bdc486832304d24644774466980f2181c33487650d8223544d1860b13751d9633488d51346182c35589ba8cd3249c03c82b301aa034c47e86ad07820354010915101ae026404b89c10eca0e947d78d99135e19a43128fe691fb181c06a802122a201e436089bb11aa183c4a688ef8b6610cc30048e7904a435c1aa48e1881e11a2310c621124d232e30985cc91531a942d487048c43188445489ba9187230c692848b1a41230e24784931cf922a603c8ccc914f33b42cb481b90361fa4288462191ce1a7c34986cd04b61904310489b9ba636e40df8d0c8a83125c2458d7c80f301e44dd8541124e226c473489391260d5a451c7270b2d226e04980970d3e0bdc134890d1dd2224e3cd883f21d52206049809705e921c61a3813906ad21ae1a383568a831504493481d8d6247b2392c81d0e4911d66e581bf1a0d11c623884752281150603c89bb0566024c04b80950a82226c435889310e2220478a855f1196230c0cc80a31a5921c644980d50042454400883d3079e426445481991196157c78a8d49114521ae01082cf002209dc45380d5004245440088097012a3ac4797887110d63cda438c09701aa00848a883cd10e1229e06a802122a20b3c064809704de23844538cc505360cfc7b448a7812e0a444538ca3079a0d7c66a48e18192004484c8c4511022262435c2951976426443548df8d260e941dd489b8552026404b889a919320d483248a981aa00848a88097012a394475b835f1d79229e148828f19a5228e04980971c0e3e9c7b58d6919aa070414a8892913736644d7488fa1563ba2435c86b1161)) (q (ReplayFast.packedGroup 6 0x9fa0a2c1fd028903a62b180e890c300dc790482d873e207a212c20323bd0cb60fe84248083010419640ab83fa02aa3c5c62f0f151cf618b873c8f9f19f42a447cb8d1e0e423bdc08d011e0b6a3bbc4cf0ebb0c6c07247378e6e330414a8f428e6f0a3c1488cda8e5f0e1c1ec472b8d120e2a38cc6110d7d1c5612a91508e130eb4372431186220a2a383c255051119962408d988cc716d42e7460389920c6c31886668bf7133c10186e10b1d15ee35785090b0e14ba2aac04f02ad06260c48d531d591376083834088530e4417490c6884b04b42aa441f81fa469a1f0c5bf00550d362f987b685ff09743bd42af825a1564836427f898e155c2c742538d6217ea127c66301c619920f8c2bf05e107a61f084ab000e1c543e5842280630d1c382401b80c200c400d81e9087a111474f8e9083d3018402f8ca683af070c12741cf89f214420e6c6ff0d750586676859a828b155c0d940a7806e01b60e1805581d6075a018c43d00da006c0538445088200c478f9032806301b412980a702da006c2208031022a04c4031806100be01540a2818b10c23b0c0b085630b0215ec43d888b10fe1a5427c86c70a221f8487085430a8a12c41f181e922da1cc439b91450de21f3c21486a10b5a09443e28eed069a1ec20c4c1c3037a34ea0b0c43d0036110478f9034828b0514036c01b02c210f4053844104a605b4222806d0262018402f8cfb1112062c6a490330312018c7cd83d31fb20a5446b418981b2032c00e800f1e6e090a0b0c43d01ba032c27980a70036111c222844100ca018430190330a6215ac6d1816081d30184032853101ba0364074416180c63e6c2e58e0681d3157c63d858e814f094c00d8131087a018402f80a701d2062c0b084ab083e12c467f888519f2369c212887b19e2101443b4161814e017c129813100c203a40c588611972018c668806d06be33bc0b0805f04a604c4030818b003610f467f843f12c633c478f888282c3078c031805f19a204541ef8cdd05fe03dc63440e980be058467f801b01d210f421f8f1f19e103a6036801b02c207c41298115014e017c67f84ab01d2036406582430312073463480d900be01b407480cb048607a40e78cb283e3018c02f8cd101b60bfc8458cdc839b138426e895e8313022c0468c85039a32ca074c06300be062466840a780be006c129843d02d632e40748cf1087e029c67f40e980be094c0b58cb902d2018c668806d01b2032c074824503130f3c68340e9887a3c7a036c25300be01b4074816d19d103a60308e7280db017c0368ce880e300dc045811503c63c8407587150e2207c4379406d80e203c407980e90036111421e806d1f8235c41578ef280db10f406e80cb09de019400d844500e203a46bf80f11c4e01b406d80cb001e21a41a0822d043d01c600d8447088a019403180711da635a47bf9007238a172c7a640719d6201c40b087070e12094c018801b026210f4031806100be01540c488610e323c147398f81084a078c08a8ffd09620f8c13f471984a60184383872f003611147818e710b43078c182c11522d909fe37881f184fe1c72038c01b08823fba00dcc8900ca01c400d843d1d4e029e0a2897c80e3006c03280711fa610f4053801b04a632240188f3902da04540f88ded1ee61c2439580cb003a003c10f841703763d020f8cf39087a01941828dd1084a05b407980dd0196019403180551f2240e417f8f730e0e32dc0f89044884b007400790810abe105a182cf3902da00c40328ded052a3dcc384875d0b963d746c7824b05ba09c20f8c1f11cdd0abe06e8c50849f0b7405240a78036322403280a702c335240a2c5a11aad029e8168449207d01c61e989c480373224129806500c6058477f8ee7084a3bd400d8e4705de3b8414880cb001e087c032843d01ba22fc2b284ed119a136c78b401b80ca018472a811500c63b9c0988ca9006210f402a801d001e353404580e9049e01c438a80a5014e0b3c00d8ee1238a092c38486f10e560ffc0a28f0f0a1e105a038c0651a9a03a40308e5500c63b9c0988ca9006245bc03891c506be0a647708f071e36172c1ef8f0f08923c5a127c0651a9a018472a811500c63b9c0988ca9006206ec69a824f06be3c1a127c01901b206c41ba80db019601941e68e6b1de246f403180651dce093c18280e9011601541578777236a45bc379871900e2471441682991dc20ffc78d85cb1e1d1096129806500c2058472a80631dce04c46448ca901b200647b982ff0e0e45e41af8f0710c606ec2128d4d1a6a39ac0d88ef106ea3182212c253191205840328863037604c465480631dce3dcc387842505fe0a5407980cb001e471c059486380ca018472a8115026232a40318ee71ee61c1c384872b0e2603cc018843d00aa05142878ccb1e1e101420080a71e4a353477891af1dc2218c73b4ccb803a003c20b416180ca01847698f331c2a05840f18e8282c33224129817100ca018c0308ccb1f1e3a047e8811502c1332e644825302e203c4018806500c611242258963043a1d5c8b7807119963d547b98f890b963e4a7aac0651f96172c7ea4f418a1e051270ace1512c632242248f3304a605c40788031087a019400e800f1e7204540f1821d0eae1cb40a2850f082e40b279cc06500c23a0a70aced300ca018c0308ff31f1e3a044e283cd1c29) (ReplayFast.packedGroup 6 0x127433e84fb09fa050404f84b30aea0d5413682d70de618a432787208c471a5c422906b105e1fd4660862322262f445988bca8c471a5c5f78bf710561a8c2b7834723d2188c36b4af78cee445457b90470d361d5627c8697068e43ac41a87930fc6209c1aa81cf0b4e39aa251c567110606ec57784a28e0b1d540e744a38cee1a5c1ba882f0fb61fa43fa911517ca2f146188997132a436c60b8c2b22120d1c20286a320fa1c1423b84a321a607b42d885af006e04dc37bc1a1229e1bda441c6770d2e2f4c8638c1117fe220c5fe4c11a18e3042867d0cf21d5304634b911518162f645f88c10a22b19dc81250c7a18e190431e8afca18f2f5431f8aec97a719dc34b8c0517a6376a598c4771ae12b4e80b90c70ba52b3e5678b3115a5444e2028fcaa223159c59f510997ca436c60b9071185533064bb821517ee11dc61f4c1f89f241c2163ccc1058e304e00a8029082d2ef63f187d70d9619e43648bbd0a21300636586c918252f8680b90c70b9d19de3648c1e84b70fcc3cd83550cf619dc12d497789f225da577cbe10c7a18fc5774be197c219045854bd397a618f46004bbd97b610145de4bf98d961b245fc5103839e2d22877c34f071543b61a3869f06c5405e34685b9202d2d4e34e8b52a1bb0cac1e350db982e13e460250d38a2a301243ac01b10e94306845838aa17f121485ec4c709923e4a85bc195212d2d1e36586c9168d2d665ac8690a1472a743078b2aa143182c5a848698d2621a2598c641166142661c6838f012e422a84bc56b1ea9423e04a8097071d42362818f0ea1170d3c1a8802aa0e70e3c1c680970d1241ca842c69721d941e685e84851dfe14e27aacf5520a519ce34b835720f2435c3398824a0f31a5c1ab889321ae209483bc6cb0d9230721f9c83f07e541ce1d690db071e41a618d86e48f170e2c3c58690a0a70eb43734bf188ee20aa58cc34f0b721a4257bcb190c7a18fc57b4b19963219045f85021a04218f431f8af2a09f136c5df504ba09618f431f8af4a0972c5c3208beea08f408431e8bdca08b08c41ec4ca399461b6281cc26f06a917467ac85d09fe33b841cf8ca290571b2442290e1105620442b787671222065433e86750c561b6c1538ff0a06b3d642e950238d2e408a60fc6c70d96307a563cac7206309bc7be50258d3e3d0a7e5c6cb1f95408e3eb87bb079540865f6864116293ec62818e1492fb25f47d8501d8d2e1d2c3a890d70da219ec1ab50198ade3f4280bc391071a0c641635013868e224a7ffc69304b53fd626d85948d6f1a4c35b4ff1872a0e3a525c21314953fbe346838a9fd3462c8754f7185760bda41cc697107139a63238f71226239a2660ccc1058d1bfe37f86b498ab0e7c62a4fe79ee244c47e84fe187ee14ba038c05b00e13f5e09e8512998316e46604fd58d2a41e27e8c6470d421b5a7e5c4f910611ca61a388270e513ee61098e469f67009416349f9827627e2473c69711cd3ec61d68eda8fd71fac28b47c5868e1a943e24faf872a44422acc5590d2120c634a8830939704f44e54fa798f241927cac09b03953e4e35386e29ee719143134afb8d922bb47b98afa9f13012c05c4f738c7a3dca7bec34706a93b8e77186d09acf09f46b34f73905620447b8c5a90c8e189a567c63f0c7a2b3a41cc8390da13dae83982e49ed304fc3954f5f8096087a45fc2132255225619182f08e57225445f42fd85fa14bc1df872a9ebb1b247adc69504b5391e1cf8e469eb309a41aa4f558d1243127a1c69704b5368e31e8da29e830fc426284829e731194023846a9db71cac37342fd85fa07ec0ff8edb07210bf61c5838f0d120bf279bc391071607ec0d94c79868e31e2799c5b31e4b1ac43484f2181c20efa78fc213139d3c3e35786908deb0e5c37a4951803625426d4cda90ba93c1e3498697121d3bfe07081669deb0c3c1664ef3804e005c0aa4ef1827a0d5a773c50b00553b86351839f0db13b4e11180e49d630fe42444ead8d5a16cc3024d79a1de275a3e7c6cd0d2e35e23d9d18722264622338c7b30cde19c431587f30a911ece42287b321c21f3a753c6ad0c093a7e1fc83eb0b9932ce65988589d03058c0154e77868e46144354e718d161a142974e6f83f204940d948bfa1d620d43c987e3117d39ae1348e5587fa174a723c79510d525f61d6897c9c8b04fc10981ca9c4f06541ca880b068a0e3270ac6ab0a5d381e3238bc69bdb191c6034dd1827e04f44ea4da78c8e2d426d1c5a90f6535c627c89109a9b04fc6a64d6980560d446a9c50d0d2135361098d4990d62cf41e54d3b87061b9a272c0fb09c9292e1e58a4b0d69341e86b87f099db0ce417c4cdb868e22a2665c2db21de3ba2429c85321d5330612b85d28deb1bd48324cb784ea174a659c837231132a6548813f1819322634986951681321686b886a98db014c17c47b38d921eca630c6c70fae20d48c448f3803623ca62fc6ab0d213146187834096b31ac430c49c5842607124bec6e90dce1ab43014963827e084c6ef495f8d4e1b9a46bc213175d23366ef8e410b26391245fc5130d020d5a1bcc6cd06f1222e36388838d36096a434d1930d750bf60fc853881d71b1c3648b5880ff03ac03f41d781ee075a076c0ed05f9218e346838c908f07dc63641198232317a017c02f108d0eee34983ba84bf097c144427f83fa))) (q (q (ReplayFast.packedGroup 6 0x214e34d885292ef15bc4bb9105103d282e2c586e28e531a7c394461d8c3a14522bac5750f21271e1a38ef0934b181c8524997905a26568788f7c900b1b2c3648b048e771cec40249878d961b2460d4983967a0d5a4a9c27d0bc9253e87384cf12bd246e21583fa9193162c2188530914f08543f9c7f30c4d222e23b849c9107465c299484b80920552415c34710f913b62e6805304ed00c62b0803088e7185c73e409f81c213b2018c5670062027c5a68b55167e2d248108b3308e627645954807863602a23fcc0e109e11d062858f0e8e33006c4a447058a1610b41fd46f78d26222a327c4c70909193625e84848aeb43842a241eda1fa073a018c09f214a027c01881ed0ac2159c30b84eb2042184434b85750d4e16c41d69053034e06a487389330ad6162c0b3866706360c5418f838b07b20d14103864d0c9e413c26d834310fa281a327d0f9189e31ac1af8c588c9b1a5c32686c9114d19365ed8bd510fa282a2bad0210d2e19dc3eb88570aea193434b864f177e2fc45e7464f89b61a5c368879b0fae1ff42ca864f080a3f2c4188b07157e1a0481c464f981e15bc5fd464d98122f248898c1a8aeb2fb45fa8bdd20322fa2018c56100610d0e26d8bb8806300c404f856703da39f430b861120421a5c1a186c90da21e6c2ba8b07068e1c622bac57517362e542398b8a8aeb1a5c36486d10f3615d423b86f70c9a2bfc3278ae88def301c5e3864f89f20582326c4770d2e1b244228807105e1fd4368879b0b52368c31386451f26439c2b583950a8641fc34082d106a915d6579903115610d0e1a186cb18350d0e81086970da21e6c58a9031158900c62b0803103da159c37b864d0bae16cc2ba86970cee408441787f50da21e6c60787f9032a0d0a2bac6772042193c34b87d710ae1eec3cf8b0713022e841a385751071193e34b9021105e1fd43eb88570e820654382464d8dee19dc0f685670c9a303c611902109f230e434b8cda8c9b1a5c33b90210fae215c326864e901723f42e6464f9832191c7708ba08c9b20ac2b784771fa220b45c845759dc220b4866876504de09b4327864d0aea212a3a0c82b12ee15bc23b882d171d1c1634b86d10f360d0e5f085cf058f0d147ac40318ac2027c81087050d92184430b81ed0d2e159c0dd83750da21e6c16383450e8202340188b1d20722b2a018c6c90d2e40843eb885706861a5c36486d10f3642144058af3160e238c35184f90061202e1aa86970e3209bc27c856f20fa2ac23a0c6c90d2e408441787f50e821fe460747418d2e1b2441787f50da21e6c3eb88570c220d0c3a089770e3340e455f43439bda3b845cd42c78686065416343438d92408441787f506861c643fccbf5183e308a38cc71916050d0e364882f0fea1fe41a187408ff31c6457d8aed08ee2be23e5c391138e0e323a0c977160d0d0e3648845100e20bc3fa834312ee306238ccc0f0d9221144038343180d1c162b086f7a04207b434b86770fae30f442b86f7105a2eb237bc56f183507b6577869718521b24368879b161a0d1c0f646738d561c622e8c7d710ae1b5a2d8c3ad20e5027e2b0809e8b5f1b1c3648c3e8947131c24142c787220e3418c82c6813f027c5ad809f094512862d985ae83db0d541378ac0813f027c25081ed1841100e8f8825285ff0d1c84241ed8b6213e434b9077209620bc3fa87e91f96144c09b81410ce607b41a3840315ea41c483e88a9032a15ac17f8b1288071a5c83b904b105e1fd427c83fd068e209486b81bb06ea22a42e89071080641f4046857103421d0446589a5123517465f585b30c2617420f6c3fd09f21a5c825856720ee209486b882f0fea06ec1ba8be5132e26545879109080641f40ca81ed15a606841a2835511061d02339c69720ee412c41290d7158e2c5a2d8c5671819128625090470eaa411c34b8b05068e0fcc3cd835504de2af2250c705094116be219825289fb15ac37342ffa02e184c21986b10c0214bc17f87ca86873a5c32385a9068512862b390c70ce5045e250857880631a5c365882521ae3df401e8347105e1fd401885b1022d1286054867d1ee5045e365907d101641c40f685af022e1bda04fc09f159e159c25084fd166a2cb45a08b4b08e62d5a3edc6af20a519c618783d88af3150c85b854889fb027c251c567159e2d1c6448dda89432cbc5948b4f167219c45a2447389f211dc0b0c40509b6144424e87d90fcd027e04f84a109461b4c34b88c9209641dc3eb882f0da21ff43ed87e90f36253c5e08c1d1306261c5848bdf080a136c418851702c2165424e84fb09fa05040f384730af2246c3fc494fa0961a5c368879b105e1fd43f481bb17e613e434b83750a263f2c09b8141080a100c4a9894f15d62f2c83e90710ae206843a0891b8de609b47be48c98d2e1c148238bbd1191220e13686f28eab1b2481247058d961a7c3aa46738d964092338c4050c471a7c38244a3985a300457790248943159c25190c70c462eec5808bd909b62ff434b8bf9105e2f6460584770fb6128404d83470da21e6c0b082071efa19cc16b81310ce206540ee4623a18e2fe481244a3a18e2fe434b8ddb1809027e2b38883013e128a259c57500a9027e33b869715ee412c41786d1108a1f6c3f488010f36201c3118bc1183a260c4c38b0917be309420284db068e20c428b891b0b2a) (ReplayFast.packedGroup 6 0x99431949238b6a18d2489cf8106be3f8a476c39509f923162dd8426916f084c2cc4003800622dc4628cfb01b6036435789c3077e0e7c1b68fe2918b1aac49e48b79d8622da07dc0fb07950a0614085e4916f000c49b89910d5e1a64875883d100220cc8358f3b01ba03640328061105a22dc29885610b1d2216237863290a704fc43547b386920df2074c34b06c5000e074800281e3157c2c740038d5e1aac34c899101ba0364030805f0032003c6ab856b0b1e000c487891301e221bc0aa81710e4f081c7f440f18d321a24030805f0032003c7f48853040e0e541d2818b0e4e23b2001c0dd0d5e03646ab858f0ad61ac434c86891322018402f8019001e03c486d8003134e22147f48853040e0e541d2818b12461c9e56781568007221c00d90f11aae15ac35783c30d321a24032806100be0064007818b0262055c0dd87b30e4e43ac0018595106a134c3f1851707fa119c69047b392f223143058ebd0f660e545678918a1e3355c103856b0d323fa286dc0dd0d5e03646ab858f0196018402f8019001e05a40aa81710ac208fa078c6ab136d000e031806100be398c6688eed01e2078c10d875722de1ccc039800322d9434e09f8516a18f1abc0328061216f14242c38538a1073b845e090cca0f30d2c1cb8362a0ef05a41b75073884e0afc7f750698d1e14d2825c40f1195075e01b81d68b4305ac2d0484781fe211a454c6c9115111c6048847083d707840f54a778b2a29dc87a504786720cdc07250198b02169280bc6a70dc60c844af4fab8d5a198437240bd817a1ba27d4c13f230d105e02884169ef3445c7b9d0d9230d2b4e372831b15a60e3c09581b2912704e44494e57862a395a7b2c3b1075e03924c1c98318493cee10985969e7330ec31e8bf29de3386c674816d1ce53b4e17c82f7066e0b3274bc56f103d3a0617483cd071d33b60578cec9cd7011c8914ddb809a01440ee473d8c6a1cf43024da38b6e10342e64d75856606426b9c4f90a292ece2dc82730b9d2e1e5c38bb29adb11dc6d14cdf9ef20a4466f4d5b805606a484c4d019eca34041488fa0927f0aa460b893f0c512f561378bd49aa70b441e34d458c8218fc5c94d078d62354a24ec095012e0e420b0c4db02c2127433c8fa89973026465c4ce584060e32671cce31f5635d416b8f4499c7338c16882dd1ad9338e6ad82d31e75336e18783150c69027e066809e980b16d42e78c0519b3014c2e64ccf8d1a09642764cc183f204940b34cbf83f641b2102c025040932e61f5802a99671204263853098c31a4c6304c89890e16dc1f585d282e305c46ef8d45193905c66448ca702e2396a644c16b02da32e263cc18b00c23a02635c31905990fde1fb8480825301840948ee685fb16d417e4c59872a1e563ca835495eb1a3c3468af4989f1a5c6444c3f99ca355a618c31d050d30ae265843a8f931a8c3e44b87872e2e1a612c39b07912f5686e8b3d1dd12f4e5ea8e2296cf0e7c5b342e78c820b9a556c1e318d125661f48958954f2a9c1cb8aac931b2f4c65f898d1e61307613782a0982f09bc7744c11840614c2225c0cf019a0ef2221c4430896338a602c5b50c7246b42e74c0181c210ea5f5c36d03252f4e5f58bd285fb0bf431a4aa1873e0e9455048bd803622f25ffc31f050d0a0e186828297fb085c5f84b67874a2d9a5f8c4db0b352fae14d828f198d0de634b837897ab2f5473c4be19fc63f0c1e28f0497b70e6c1bd4bd582da33ba5e9cf6f131a33625e8c35307dd2f2e028815496c70e945b146dd87360dec8cf86dc978b2f3c26d8bf497831e8442c4bbd8242048c3484bbb825a1a42115c22b1da52e4628583fa932b26547704b8f84fa433217ec5b505fa173431c856116a52d5e1cb8b8496a70fac58bc4c909010bf658b85b50c721324322856105f92d3e3488b45824e14d217ec5b50c7200bc240802707ee0bf2598cd071dd12c4e26d8b3085fb09cc30383530d221a64355826905fa2c4c7be4b3998f21ad2596c6b523122d4a58bc2f705e202bc8ed4b15852e0a7c6634b138f221e6c835883f0d6a31047708bae85fb2d6c58f88df16b900be2b085650b6a0afc31a8639099212041fb83eb0b9a181c2e9801d005214dc589809905fa197432b8b15162e454405782f5064613747448567165a185c344834507d606ec6b98169167209a41678b4f16ae00bc55890ff17d100be5a28b31155e2f1c13e8ccf005e35825a2cab7168a301a5abca9d21fe2d425a7cb47169e2ac45a28be8969f136c5e38b45155d2d1e59984db16552d16830918f06a92ce65608bc3184e2f8c601840504fa3e2a598c40520650bf62b285b5057e18d431c84c909020fdc00e85371626026459882f5062a0d0406682fc966302bc0e98391071e1a247b6852e965f32cc6454b2d88ce186258bc38b0dbe1a4217ec58f05f92c5632e80e5076a2c52589c5610aca0afc2da86390c6a13245848b130d121a3c04c85370902007458b8b29071e09fc2974b298752420a58bc65d075a039458ac1a7071d2c4e04c83910716069c0d583a901ca00742404b09815e0ce417a4b05862a1b92581c56500612bee29a83e70a5d2be62358f39228d2bde06780cd077d2bd61fd908a95db0eb40424aeb876a069c1c64ad3876641a41c545bd8c9e41e21f0c6b10d2216f41f04acf83560e32563c6810a89)) (q (ReplayFast.packedGroup 6 0x23c8be4a119422286468e5157840a15528a6d13d060d452e29a811d15f54406145831d0715099e1618266a1bf0d241ac50938d4e2142563cac70dcd3a3688083629cf70eb456390529ccf02a431a83951d19200e40189529cbb42941b645f58bea0c7a59dc6ad0b06197c3714ac787ae0f5472b86e490af215c3d387ef158e0df2524c8c31cf5284604d8a191cba0b7473349f19492284409d813f13e128465088139167541fe35686e6a0ab45dc3734fe58a6e3eb42334fb582f21c2c7988166971b0e5c1d28b8c9f5b12f42404f378916124482a4ee78192034c121412382463b9a3d5c2bf035e00bc79b437b8c521eac1bd4f1d823e06ca6c9cf1d1da206fc6c94f6ba09e2f727b0cb530c713d1e02291229e7b0afc17b4f258d2e41fa74dc3ad129d3a36153837a9ca7142c21b85349aef3f947da83771d951d4e09d87529adf009c00b81509abb357409d813d1499357653c8139167d0b4e04c84c71ca50b461698d771aba0b446b74e81952204e45ad4e6197fe18d267acadd089233d272fc10f212505be0b78f049c6f0d1c4494999827e266428b4dd18c82028c7b5474585c61d141aa476b8d0a1daa6e5c6451245371685590309b830e7c86e4db3857e18e261fc003187d0b5e1908e6085a70b4c7d682d71e8d0b4e16e82d31e79350e127866b099218e26a0c10105d639223b0c18b06d51c3e0679150896b15340d9424b84ba449417b40758522092c019807504e21d843874047808e451a187c30f0969347e2da85d296cf0fa45b34d1b871a0b3268bc6df0c5e1a42678c43f1d19304613182cc970f07fc6084b77851a0bda25ac2e9067d0c26183843a850712d414140f580be041c072407581ea01d2158c30905611e3e3c787b28bdb17c42f64b6788a60d32571d0dd167a40e256ecadd19e211148194add887e110467f4ad78d922dda44dc5030a651e363c6889a95a32b4456b83a515c52b461cf839715b928ee5b38b869433286416b82d11a3d286668d82d31cbd279e4fc8a1893c7278c4f38a3d027a28ea4f3c13902762b424f1c9e7139204fc4f14b778d961b345bb4d119a2238aa68acd151c6e124c68b4d15892e122c68a4c9f802e10ea5cec05102ad29d61c881fb071529264e68a75027a2922528c1fd0a9a06d24fccdd113f229424cec10321250a7e34883830c7106c64ce829f193e0a54700412b825606c214fc29f052e323a5bacb75072e2e724eec9dd039d34d602380829347041c04349058a964422300c5031e49114622885cc8bff241430389a30b66035401091510866035c06a8099012e18042ff86ad1ec1269604a8e8100f1268e4d288d50c16268a482c94d1a6a2692481c13f210923de83290df20c52266481889911ee241423b8d40831306246e24d418132024c04a92271a823aa40e18d369a8302640498095244e370269ac60f11a91d963b2882c8fe711dc31e87f30a850a7e14c829f1be5344e16b82d31bcd1df604c80970ef9334e05184a4997b3d8431b49838692260a4d2c9a5137511d623a8db29977350474d81c11b9532060e08d4298ff34d46894c7d98fe32ec63e82d1190132ee16982d719791c5638a8dce98ff31fc65d82dd19a54526284855a9b5736ac1ac513d8052009c1a94f978b663e5a89cc14902c6063a89bc6c90c7a1f5a397c72f05e906be2da8027057e0d442138d99072213240d78480a26b025c04c8d98996f105465b5133857e07c4898c2f7223f040410f511b8b0e48fa88cd0c307b92ce62188534901f1a7c59c41a58e06203a077c0ef127a123c0d2430583de0c12527ca7b027a293a7c1c5bb0c69254e35289529ceb3e0c73a835f1fc9445e8c78c1ca0f30d1c352827d207217943fd8790a07716ec32b8634912b0e5c83183c7054e225219ac34906693e5e12e86049f1b0eb41ea4f6f8c3611dc243902e9ea70aec1c84829833220a279fc4491f9d395e2678e569e631abc2c686e69e470e9434f860b01d23c8c8c44ce583fa33922fec6ad0cae17f2752c50907ed03a613e80e8991715bc6454dd58aba3752750c3a506960dea2acc559072134be0288150828b0afc1c7838b0d1a04ac0a286388f1b3a947508d2e86671e341994ea5838634ba695c1c3037a34aa6e6c24f0cce133c3734dbf86360b326dac6a504fa41e2149c2931ea63f1c1478f82852736d414e82931edd36d679f82971e6131167b286e68ecb31143b24d4b9a963e5c81d85e320ad352e6a58f8d0bb63e626a5c5df0bba40f2699cd33038206f46a54d339a66070c7524d139b7e344a684cdb51a11371668c8dc5037e377a6dfcdd9037e36fa6dacdb5037e3732697cd47037a34ba750c1c11d4101ce019807282df33a40b78e72a22b00940a851138b6a336c8f042c584c60b12884c4c70ed9441629d81b28eeb098c3ba50ff819a038427750fd86960df25e8c053081a00aa541c029004e2f42519ca3304fa2a0a18bc5b30c22173a12ec25d062e454285cc0432171128e1f584a2a1e312ec2578594a1c7016402d83668e6b0d9c87180590e690c7e18f828a8e531a5c39450e386c60d9c0f7916ca1b7131c2404fe98d1e1a242994ea38a1a14d2690d0e30a8904960309099024a00aa67dc5e30bba3fda567cac5138718f455849a78d463a8c40f42c185820adc0184979a2320a2249ec4b107c6108a132c2c9058a) (q (ReplayFast.packedGroup 6 0x194030805f0a62062c29a84b5026213dc34790c500323c4448c4019a30e1cac83e879b12e220fc90491a512dd003e1b7822f000600740b4806100be003c00c8d0510e90076117800300c6037400e8d05084621bc43d88891ed221942b08877090221fc36584f90a820f5c1ca90650e5220cc2d3879d21da27ec3098f148a8321fc4c8886f1ed2219410381d920ca20d441e87e31002073c2a0859a8847018c03086c5045a2d021d0cedf1ea2164c7a640d981b2006486381b30d5e018c032806120d2431213dc34b04f60e841b143e599e2108c1f28510848737cc64882911bcd08be117806306de1fb40988887136e090c41a879310d62422121c69f0d6a181c1214887845e0dbc03187ed001e00642b28156845f08bc4438063001e018402f8ef1003208bc0b7823302a11bf66c68e10884712ac21146158a761202123c3971aa6418a031c0630e31091636588248487019402f88e0832318f445440cb83161bf4233406393b20db445e88a30196018c43d40cb845e032c4c8824711460914032806100be14c436291ef0ad6081c09888f90d3e0d1c4358eb70f32181c400846b09a61662065c0d90196018402f91ef03220534121422f8ac608ba123c8a30c2a25d402f8061032247bc0a68563048d228e30a88f3121e23cc45e886f11462644287822e914723cc45e891311e622f4437806500c214c48f7856b0262228a489c2070d8a21ba479c8bd11e604c48f78886845f018402f822e91e7185439589b6845f08bc0c848bd82d2018402f8019001e21d4031cc7b01b603640318061077e244c739487582aa3bc2362c06100be0642117c22f16810916030805f048a06440b78874848b036406586c5048a158c030805f10ea335477846c5840e018402f818f026218544a8869f126e018c02f88f3068e3adc6a48b151179185638c909501b61b1430a893701b20efc03189bd133e23441cf8a9aa413019403185bb240f195c7535203853633428fec2c3072147ee3488389058939ee1d6908f1cf547e67b28ac6a3df017c030818ea3db18cc31c831b0589460e18c9182a3d3185c35f51e7963235a26eed09106cd32ee2dc82550b9d11d665d84749a5334a40e081bf1bb934a668c81bd1aa132ee65d81c3037a34a28f1c0a31a313c2e0ee803120d91c3e37183c084a7011412a82530e1d07be0f181ef1e1534de04580911a6d478634885538aa6131c1fb51df963a0cac5d851cf86562c6a8e4c3a516c9094e38391c904a547366db85cca393184c3834e87a172147a524cbaf072e2e0a129c2530b661732461c8c31492348c24b8e8681df00dc0e180eea07b2a3431e8a70895f12ac25784a92079094e23091f30e0e11542e482529e370fac49184829ddf3cb478d85e31ddd19662da865922b12e762aa8b9d0ba5471e6d984c9084d3b8e2e182bd0c69299e15f82f494bb1a5c09f8ee28eef025c3bb412b83f60e140954a5394a6299c52e42d787aa0f7411a82d6a38b17042e190b8a1fb0eb41c54e65a1fa427a02dc05900b63992387c70f0105470e0a381dc93a335744e8813f13e9139625784e49a27344c68c4e578dca395c37351c1a38207727e0c33d1f8147062b081b8a2d7043c27947d3a2d6310223cc4790fa624f28dfc2bf124546f613487949d1b3a341e44421872e10846da51bba31a3d2c6da51b983fa06d23d2c3970f4a46328dbc18b0106041c0848fd89d9b3b348c351b58d5e0fa46a7843aa3530fa46154b6b873e2daa8d3c1f51e6139562d38e54a34b1a7430586b4a33f184c6e747fd981218f45eb45978ffa1eec10b8597220d46767a78fc3051e3e028ccc6190cc5165e4768596a32f16a44a9519594c62c9409c8a0096870db40c64a7d86420ef24fcc63d1665279e4fc89e714fa04e45a15193804e005c0ab4b41801e006402f8b40a1fb30ac6db46598cb2066a405cbb31015114622b84508aeb06642ba91869a43348487e4f738a6e0fdc29a4a5394ce294a5a0c157031d299e1cb83a514cd293e8658b9c942f066409c8f730389135e2b584d693ef27dc527813b02722d024fbca1713a604fc4fb51918a1214ca740ce81145d463e3d38380a31b0e5c87e4c25842630923a9c1390ea61a048424a5996e2296409f8b1ea317058c6db4f1f8ba6114c2e74c85990a1d2a542c13f1f71288e78f8ba3150a08345115185873e2e9246bcc2d11ae2a428c1c6890d1e30426a7c58b1a9d45f61d2881ea17305240a7802a9f6b04747da4479896211e2678c4ab19e126762ce899c8bfb05dc85c41f98b7617f20dcc1f903712b4e1d98ad282c31a540b0481b8d2a206a0f4c43f03d1096e34b825a87e71a4c1f94fe187e23f82403c3af100d0a0e02d82828ebb18cc31c84cd0eb9442e07f81d4a14f013c8854c9983f6326225ac1fd023e074425a4cf58aae429a56ecadd19ea40b2692cd251fe50c7618e828a9e3f3c7c107821714c13c7e78f89fe9e6f13e44178fcb0fea3cdc2a1517b8f420d8a8bcc5f30ccd45de19183d8a2eb08c41ee40e98d4a03a28b9c69d1ffd29de2b78a76a2e3056c29c516f84261d92208c14f0822147a81fc2170b2d1d4e34a875299eb33d481f516d98460664549516b986e191c61d51658d6214d28b1c187010d457e32b819a8b7f16ec2df82cca2bb049c1a9515b8c821f5a8acc6390c66347618d866a9433) (ReplayFast.packedGroup 6 0x23f2305c3ad153502f630580bd1e2237aa305c60b0c0e373c1348fa71cc1182e30586c90d3e38247ff4d059ab62b2a619c20323a9182e562860b186533562c08085079e1692632cbdd0c7a306a3aac3ad20fd02f605e8f650eaa103c6328f650c0e11942198e5698cb3d943aa840f19aa38243038d5718c933566e587558eaa2d544fc869f1eba2cfa3aacd051eca3e9c134919e817b02f473d8cd52042355c8b987549cf733546e5d04b1ec9355e2af898699ab02f48108f4d19aa3d6c59f4cd5817a40848124c658d261b441a3879b1b960d5205ecf650bfe41bc63284e909ce335447e88770b46167405e83d899ab3d9463286070ac635f42018e571c120d1c73d8903146e182c545487789ce13a447e88770b0a3eac4444c65a0de3d9435986070806341463285030ffe0dbc3b5914b086233523aacb511bce1d54619470f8982130c3874d059aae3412341c0850d0643427a6c6c918123d345aa506fa0de1a7c3598e5706da3824594506f8c0e3d94201c433176616cc20188eea0d3080474ec1ff0dcd34ae01380131212231415b81ad01c9276e35780e513b616342994d0998fe177c640cd091a56320474e5047804e142c57d5013844a2e1c1ec4ff3802e02ca477c6b111dd3d6e34f8f5a9ecb3d943044fef80c640927f6c163187d3fae27c872898f731ec1784f6d827e1faa5dac34712052e16071915095cf03fc17a4ae5970a2b9431e8ae6970b18fc3208bb48eef45b45c2444783fa1dda221c44319ce111c7f94f658c0e428c2d980190b9d3c1e0188c29174a2c347838b7a9e2315844c346759e2219d27a8c1531a313d3634f902520261b2409f8a8c9e2b1e443ce90cc9e2319e42884f07855223da778c23300613b0e08092149d0f248c6cc865b090139ee55b860b180d39ce47f823b07b139864fc8b549caf428454e4e099bce182c5674de7986618f45f44dcb84d217526c6ca2b0c7e27b261ac6c70d9230d26bec6c70d9230f26bdcb3316aa11dc5a44d69a3a61b626adc60b1871354e0148d529aaf182c5458b511ed2301a6a9c027002e3262682cab7153a3da451b417b819e05ea304c609155e182c5e346098c1e18245614cf1987a18f45fa4cd59d1243942784ccf8406163a65cc28d1cc132662ff8607117a324638085cc98cb103c6324bff850e2ffc4904a7d83f629f204fc09f221d31ee7af82f498cb181c6d185ff0b9a1a2c2dc896898a317fc30385d50b9e10543804c458d1a333c2e74c3f8b6e39925e8cf3b11da43da05bc013016d09961328636971b158405a914896d70334068858e96bf34d40c54b418d3615bc86746618cc2197c0724b2998ca3d0a1bdc39506f50f8628583e090af0e9474b856f0332215a19ac2a704d20cd258ac4f90c3a461a36dc56f0db51d962b7876495eb04fc75b4ac7958e2e345af4ac7872e2daa0e3c1c70a910cee357833a9537373437249fb8d5a195c37549ef834e23fa4e5c58b01c911e629f847892930f444a44111822223f24dec9bd1396123c2458d7a93973fac24b8d7c937b35fc7fd84931fd926de2c286670dd1267e1b783dc932332fc798906c930b47dc178497f910e272a4bac6af06de25ba3bbc0ab03660d443c5400380061dda4b8c00323f125be0018e7a92d3000c74342d780060b5a4adc0032389255600191e692a3000c85349498006395a49dc00321711d76001875c9017000c405493780063262494c003158d0b4e00182d28247000c09143e180060f82380c0030e0124660018d68922f000c62249138006444a487c00317a1242600190c091ff000c82348fd80063d9247cc0031ab508ae001822a91e7000c57a48e9800632e2470c00316512346001908a918b000c84c48bd800623f2459c0031c11228e0018f6c81cb000c0724889800641ba015c0030055141e0018506910f04fc09d89ee90ff17043a0487b83e6109a418c06310d119d641886751ffd21de00186ad1676311243ac521058921ce1668dbf06321b9239ec5bb0e7921be0018ac7076247e4823917490cb066405181c88aa71a1c1fb855323b91fb634684250c691c9e15f8fef1b651c6605c86690096347a031c6c7179e018c3648bc881b71864420406381b6161c06d806301961424357857b22361b9c42787b707ea0a7a362c5c50d2101c624780708a831a440f9c00303e5108e32b88c4845f0ecc32e86e481bb160406540db8d962efa06cc2a71b95032e32b893a80cb161c4af40638d9a2da2030c5870a65017e886859a803b1b2c83d401b82163142001c01b12922764001401984d23e9a001c8d100061c62007c63d10e5000e1178c3f218e08bc00780031322341400c890f11f223fc8328835107a1f8c40088bb039e04c41fe806500c2017c0654019801e3c1c031806100be00644ba8985003a1e443cc90d721c21fa406c8131027e22cc116818a81b31b2c4ba84f90a2a355c2b58543104a12444b4401d80c600641a38975045e30fc06e80db2072214c47488b3003a461c1ac892904d20eb4054802f233e199a00ec01900c6003c4ba8853116608b4030805f23410066761801920ca256c117800f1d86006461f88350fc6036448b869f00390366031806100be03641168955031604c445d401d906a1e4c761899100c2017c8c381310e4e062a00cc97f001e018c1178569045a30fc0018f0700c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d623a8c7697d74344261868297a3238463549cd84fa2732594cc7f18ee11046998d19165206fc6de43e19a0e0f840154ba3909e1edc3bc4b9f8eda45625cccc971c5611047194b93992a326a5c4cd151a2238a2594cdd708823762585cc8d051e323a580c0e124792bc656084db156111d623a8291190128965788a2495fb09742fa892295df2bbc6634a35946a2f22578c4db14192bbe7bd84451efd2b966a18634850b0a148a983d895bf2b7c6858cc3052a3d1256fcf7724063cd237ecadf052a1bf256fcdff02da398a56ccf3f1fb12aee6688f8b08923e6a554caa919a12ad66688f91088a3e6a554cf8b08823e42537cc611575292e66b8d030c4a33e2221c4431495258669289611aaa339a530c109010d292e6759007088a3fda520c611213928d67038bce85530aa45804a1589b62fca4b0cd0f087e338239dc0e322cd188e18a86668c3f3fe47c285df2021147e3e98f6489eb1cec0b940578536015a256cbf109ea419a09ac61f16aa02f4407813504de1a7c1a38eb70c4612b451a813f156912b62b184ac826b187c5aa8347017a1a7c09a8eb70c4612b4520813f12c112b628f861f026a2d5434f80bd0d6a20d43c9883f0f8220cc3ce87a7095a2b7c8188aa88a3f187c09a8b550d3e02f435a8837068e3adc09888350f263df4134803114c220f44008ad90a3e190416f80bd15de292c537451f961629047b4821315fa147c50a8ae495b3187c09a8b550d3e02f435a88350f2600c44348ad920622bc4594861f026a2d5434f80bd0d6a20d43c9886915b240c451a4b2990a62ad2578c69f0c3e02f435a88350f262d5409a803110d22b6481886cb157b157c55e4ad9948220147b4855f15f929863498adf14c23da45cc8d45048a157c5cf49618ac62bf20c9c09312c1018628486af00c104d634f80bd0d6a20d43c9861f16aa04d40c98af110a61ff434f80bd0d6a20d43c98b5510a621a42ae8bf88327158c09ac0bd0c3e2d5434f86b5106a1e4c56c813515e2214c3fe41358c3e02f45aa869f0d6a20d43c9886b02621f745788c290d3e064c05e86b5106a187c5aa880f04d21e4c43581310c4604d43598a4b06460be457ac41f22162faa578c61f0c462a3228fc40f0ba61a2c28f41938326188c30f8a610d3e02f45aa83471d6e04fc2b18b988327187c5d186b30c4629845c9869f026a02f45aa86b5068e3da475b883b107a2e6409887d110021ffc3ee8b8907fa2fc426d844f040e0db403381928c472b64367861f017a2d54407826915e2188c2b08c1a95e3159c3fe4ad98d3e187c3598b5506da2ca2551c09701260bda50ec17f0a611bfe2d4864712a5187e34f80bd0d6a20d43c986ff0d92187c2b188690c7a28744fc4a45868e2bd237fca4520ca20f4400861f107e1f0405e86ff17c629c487b839f17ea1abc5e8461f8d921a7c05e861f13f21ada30fc0bd0ace2a8c37f880f04d21b2434f86b30ac2322435b861f1fd62f72551c0bd152b1b243fe8868948b1b2434f80bd148a1ada515c1dd07120bd2511c269112928763fe885314e11bfe36486fe9427010403b82f88c3f187c1b68ffc93ff053424e893b13d70d3c15d89df872229d478e49cf917a174a4a1c69f0e531b2435b46ff8c7a21a209ac135017a1a7c35a88350f26250c4ef87290dfe27aa394c13512861ca44e780bd0d3e1ad441a879313fe284c4298b5493ff158c05e869f0d6a20d43c986b306e204d44a189ff13be1ca45aa8f7d04d220fc3e08a2304822bc2394c56716aa284c05e869f0d6a20d43c98f7d04d2158450e86cb0c4713e43118e550e51250e4a18135017a1a7c35a88350f2628ac5aa44ad9efa02f454a84ad20622b6254aca95048e2a8a4a1c13516aa02f434f86b5106a1e4c09a89c70ace302237fd03116a904d609a80bd0d3e1ad441a8693226e2832300c5b30c011ae64c9824d115d04d605e81350d721acc1b8856302a6274470d46b98d660dc434f86b5106a1e4c6c682411e0a0a061068f60826b04d414044ad8d3e3df437f828f21d90a0636489f5141a18f481241358aca04d20d0d03115fd04d62b38ee51dea02f44a181bb0d3e1ad441e88011076203441a87ef167e2d344858907042e40fc37a859b095a15845a486b90ae204d45998bfd09be307c59581a10806453c5a882810e453c1e44a8aa49deb3b9459244038c26100a772c567017a1a7c35a88350f261b244e387fd1e85357617b8ef505f12bc61e58323051e0bc412e8ee4945728ac4388a8c942b2c2c5f88af093a327446ae8a149b1b2c948ca886a928700c4364869f017a3c1c35b863f1b1a250c56d4f65849e4032522c63d1729272e2c689ca92ff19042028674910f221c4bf8a4492870e5c4a142818b52192c1404f6194c6085c5434e37945638dc5464d2b803e34aa61fc5b3187d3d7634b91368943184c25048ef8c2623ba3b5c6170ed53d6e3578d4e9a6f023469b4f4d8706460a25cc6c909713c467b0863480af015c8aa44e58a763dba181c30309c92b4e06f8ad282c310140b04e378d3e38da3e2c6970f8904968478124911f1b344474e7b8d563f82489d13512252426847890895b30e5c56c451b817a2b5c43444178cbe25c21f7c69107de146c20b4e09817a1ada459c3b5076622ca6f5c0bd10d1372e21986b10a06452c3ee4d5b9c1e44626abc0a90b16) (ReplayFast.packedGroup 6 0x37a435d88350f4e3d7441845f19bd21aec41a87a70f26020c2f686b31b5210545ba825d054e0ff42b184eb058a099c16783c30c7a21ac7be883118e2447c6398bc90cc60afc30c8b691d42275c2f88bce98e700f435d883d100220ec3e884ad09b63fd422781e700de0a440368d6098e309745b0c2f900822b7a418c2a71852198c15f861916f63a844eb8c2f0be30e54226c65701510b1659986b30106158c27582c51bd21a7c35a883b0fa220d43d3844d106237a435a883d100220d426d8ff50ad61acc349886918c244dc6398b5d16aa032c30c444d93f22d5459585b51a3e198c57e84db196e0ff4537861916ea113458f82a708323a849038b5c858b158c5a6426781062a7413385630bda0b1419c8b61156237a42f88a3717e31a7c35a883d100220d43c9886b1062070c5f84b619bd21a7c35a883d100220d43c9886b1562270c2758a37155e2b145788bf11a3e070c0ea8d9c858b37a434f86b5153a158c041826705f20bc404d82a7058a2ac42f8cde90d3e1ad441a87c3106e1a4c7ae8831048a2bc474e83fd09490b1641a8793138621ac558883d100220d43d38a37155e2b145f881f1037a3b2455242678ac62b02041cde90ac6020c7318b6118e1020e04186b3204247442da8d1f0cc6336c2af84150c321db46cc86330be2099c28182c498e3158c36740839cc6158c6f480830d9e2d86275825b161a2ba4579886909b631c2041ce630d66408433186191a3e105457e8de915be1aec041883501a2157c3d3876d0ef236648af8267054e2d8212dc26f04b51b3e3498de90d7620d436787c3106221a43648b551a3e0ff45a68a4d15aa2ccc26d8cd28d9f1b3c56a915b16653a7668f8abc9cc7158c6f484eb1bae2abc5788c7110d1360659f88bb1691224e31e834714e2224c506494392862d52674ce9d1eca3d225b0ce630eef3a843bb8ec8844f089c11a8f2096b33c843bc4b45857e3c423c6c58501c917b609a8d1f0bda29bc33185b50d6627ec3c68509168a304c865835316b12d162af878c949f2b1c501844f09b623de5b08bf48f1b1acc1b681351a3e17b453789fb168a432c0db85b51e860d4c5278f11054e0ff433191351bd2186435d83e10d6220d402686910fc60be427b801b0a221e3447b4b45826a347c2f685b51e861acc4fd8663226a32dc206802b0a0618647a28601024e45923bac50d0ee929be899804d1e7927ee16786631a3e10f422e846106da2bf47a78f81200601d467447758d5e2d1478745ed826a347c3318d8113f62bf42f68775067a1acc1b683fd1bd2467435d88350fc6375c53749fb8abe17b23bad03b0d5a14242c38ea713f60e0c3ba45ed9b0204d4331833d15fa1acc1b685b51bd23d14903919d1ef5099e68f840d0cc616d489a88d104ce141c2f64f7b9bae31845654267869e099a7b7c26f101d29be33a8a6e831b34d4082818c9333145c0e78a5914fe26645a44f658c8229c47b48b329e932b548698a429b0304d43318d1f0d6619a47a4843d08ba11841b68afd067a400c6748f4f1b023e047e182dd00e93d26359919902693d162f985370ef137d65ba9215019e0b32133c66315fa099a6f4c6070cc602f2649cdf519260a446f44cdf99be3d22731ce6315b51fe606687f89e870af47884f059e0a2b2279fc09716e9154e2a98d989e4344d477a403582f600d2510ca2108ee283a78ec71f1cde14ca54cc0a3163528e651c8ab301462a62782d1cf175d3a9e2dd865703f217bc7534775a0761dd44fd4ef58cba196c0724c0b86220f62154c8130fae1a543378c0b055218a2772d021017a2b5c35b4e9d97ae190457f4e638c822db2715c5bb0d5a195c715915f0a6e181272ac26310e538ce1d78faa9c57195c12e8f829c530e0410a8e07854e37b62378d988f4b084c3d24de584263a326ecc28915fa32ea6ebca970c822ac25d4c79d01d112f62328469097a2ea2088c11107b136f63038e8f017926de06f80e1076226da6c6ccd71635201e4038e389aab1ab42dd80cb23c2457a6a2c2bf13bd34ce2848f0e9a4b405c3334d1589921b8a688c6390c66197471c4d0f9d0e0fac6cc4ce787ce339a685c3b71535341e65f832d0dd5340e86d86e299f30c64675c6350c6e17042404ce7a3021b9a670c1b503f607f43734cd78c822fca091c02b024604742994cc788f631f632d863296fb44cc0248f3c94bf11b421884f094af073c5eb48f794ae23dc52f4a899a263792374c48122121ba2532c4cf22b1289e2c386af00c23a7482a4a03a30a2df2106c20d1406085c5444a039406083453243bf871629d41df4a11909e466c319416d942205b463e49d3944e274a5cfc0e1173d2d861d2839f16c1330e0718f20992f142c62f42a998160aa45b94687981e37b460443fb8d0e1a141fd4ba9821213c25becb7d072e2ea264ac0cf01a219aa5d3c6a30db245ec42c45d18d8e1742215c3f1085645625bad13105e12d8e5ba839f16c50836107820d174d289e51382131405189680f8fb70c4a40aa647cc2b1fd1099621d87b7109e038c1324c8d998246c41c646e98cb61ba2505c6af0cb6282a644c6cb0d9a2de2640cccf0a6131fe26386e2983f162c29c4bfd860e14d24a2c099012626f44a24b01960214ca504c27d14112b6656c8cdc8b7b16f4013848697f307f429842e781460b9a4eac3a513a9)) (q (ReplayFast.packedGroup 6 0x178c6c84831a07609740fc4331868a09a4198481385862422402c3ad0be1114e645845312211ff601381b28fdb006c134880e8fa3157c55f43e587ca3572198c3311f5e07c23e3c53b0a6d1dde2af8b488ed71b1c4124729883e0754233471d8b82331a37fc76b23d11ba63698d688d9f1a5c73b44178d5a105a33ac0c91ce519662d98fec8c870e0c3f6461d81c619622f8c2bf028a3b6a2f6c36f056308d41ec427984f20ac22d3cdb3238e120228dca6f16fa1f7228cc56b22e1137e15f8727071e41cc26489ee87770eec1d28b1e891b0f6424683d4896744f432a44a592c22512229c64511090f960248df48743140c4b442b5977a2e7208bc641163901ae209840b11f101562da8f45240d006e00d805509be1a7c6f48987159e1ada02acde90d3e1acc02a8117005e137c2da8d1f0d6a3d0c89a8663003601ac71583a10c31068641a87e30589045e26f8de90d3e1ad441b801b0d26375c08b406b906a1e9c0354117848a2afa035cacb00d62a9206cc073048a2d22035c8df01b23a8200dc0550ace015400d813507ca068426f8de90d3e1ad4419879d0aca20d43f183c3068e06ec08b82b508a60ff42e9868b0d1a1a142dc85b310e63b4c31082f103a6076c28c8337025e01ac54d445388a6146a15ac9871bd21a7c35a8835059e0d1c34982b507fa174c2d385b30bda209a15acde90d3e1ad441a87e3094a12ca08bc9871bd21a7c35a8835068e1a4c08b83fd0ba6169c34686850b66209c2f683ad056917b66f4869f0d6a20ec40685f109f2303c2f68bd68be3308c60d86ff1831045e6f4869f0d6a20d440987ef0fc60f0c16781bb08a612cc25283ad0be230245fd8477022d17c61d6908f1a1a073c50f87db1e6208b42c588ff138112ce52b8bdc894b37a434f86b5106a1f8c2f88453107a200441d880d0f8617b46868517039e050460a8c1b0dfe30648cf8bbf1ed63fd425684b3094917b66f4869f0d6a20ec4068c0918062fec37f8b41180e467c1a144538ffa073c63243a1917a114c3ba401b8d6601541f284df0aca16d468f8f1105720ff4017866315fa1a7c6f486b510761f442f6836d13f613ac30c8a131c563d144c683b900360d0466f8b6b158e280c5278aef05220e822f6cde909be01541f285b51a3e3c440179135034233b434f86b5106a1f8c3d382b9054e0ff42f68ec91d42275c0ca83950be23b34098861d044a3bd40728633198e1ba230ec1dd05d60f622f8cc23039e303a2f6cb79039e2dc228cc5b90e0202c4769444f8c7a30f21f2c4df07ca113c270c69f1dc9137e2b08054889f015458183e580aa347c1fe81a11bd2158434f86b51ede20d43f18aff039e2c1a162d103167d06860d08de905890b5603988688343015488880551a3e0ff434f8de90d6a20d43f181cf0ac22d22039cad50c822cca02ac05500e637a40d08a951811068634f80731bd2068435a88350f2640f44298e6084cf08e42d241a180e637a40d089430d3e291212dc5870fb5068634f80731bd21ca4546413b827e187442940738d3e347c33181a108a6184c230845d082610f41fe8afd0b6a44d402a8de90d6a20d43c987a70fc6096c039834704ce40e416a8a6f16ea394452c82a7057a3a8445e813b10a61dd4549413b8eea303a039cb51169a2a745268b33167e09f428b813b1e6a3e6c6688f9109be01cc3e383e484b737a434f86b5106a1e9c3c986631a3e0684230845d082644d402a85ed04b60d1c133903905aa29bc5ba855d1ca20a9c09889d114b208e416d8ea113ae16940c5916d072a160c2c288ff1365096e6f4869f0d6a20d43d386630342184c68f841315fa2d4454e8a4d04fa096c5378b750aba2c7c1538b4903323b2212dcb33149a1c6456a86410146312435b41a18d66198c30c8d1f00aa432c60985b504b6068453783530d621a4428485688343015412d8de90d3e1ad441a87e30f26347c1fe86cf04ce33a433a81a084b737a434f86b5106a1e9c35986630c32347c02a90cb182616d412d844f14de15741a98f111aaa0a9c728877714b1113e12d8de90d3e1ad441a879300aa099c81882d595fe214c5214267956e214c51b425b8d3e096c2ae8d1f14de01546f4869f0d6a20d43f183fd13322cfa12dc0551bd21ad441a87e316562ccc56a897f167d015602a840f1a3e37a412d85d30d1616dc2dc82670d3e0b1471b86c9112621a2162cb550d9227e4434426788223cfc4b4425b9bd201542078d1f04ce4084162825b0abe201443442c5a042250a133c69f20421adc36586c91579020e08382f880d70e5444f405580aa37a435d8835010617b43598da9082a2dd412e8563058a099c035844f0d26409416a86c916da29bc5f6444f976e29c46f486bb106a1e4c7be886b0d3e20cc3ce883d100220ec40687d10f4e1acc6d4841516ea025c153840d07fa13ac22784d909c22d8419b83391a6a17c430d851917ea1bfc7508de716da23443004519812e36a420a840d0a32340430c85c50d5a255460845f192ca0d1c87182a7059e2fb432182bf16da09ec4eb83a30e39113e2cd844f03860a6c1488d61223e3dd2035c0550ac62f8a02acde90d66020c6d483fd058a099c2f682cf078617c44188fef0d7620f4400883b0fa220d43e184ad09b63fd422784a503ce01ac0378bf100a920c6359856301060b146d4841516ea) (ReplayFast.packedGroup 6 0x1f40c286d7164e039467a88ff05f626cc05e805b20be3a5482890371e563f6c82c81e30122122c18149b3849e1f4c4d98fa316fa3f724d9c7d3049e26cc82b8e991e5a417407b809103c632925b4c6850b99119602284650212451c0b191cc8087010c0c2815494ab40f4523888f14a92c9e06981fd0dae00aa574c53b21012abe07b91d8951314dc2974a6f868e3c544354479891e11e239cc06f00c505ce39c817294db32ec8f84a6b8d4e3e4c89686e4940f28545d986171825281605882f8910f221c5028a6b02722c9a4eecc0d175e2d6c5488d4d1859271e6548b5a933319ac790866692fb3ea43c890e122d2085470382da8d9f13e409f86ce8e4f336c63d4573857e41cc393814512fa132464a908918f50d8e15f875c84f30d8c750857304f1253635183a50db5252e09c8871041e26624a3c9dd1d2d25161538ded0a9122566668703912a169438190a4927f04148b148958b4a429435e881e90bf169473e8703212a1a9c40fc52f0a62143409947b59f363f6414a8cfe8e070d3466686ab004e142c09985328aaf155c86d46d78d161a34097416d82da17ae4a28a888a33005488a41178d6e045c5fa40638a32181c0318bcd017a198c1348fa7165514660318bcd003609a44078b2a864b35e48c3427b805e29bc68f40698d460d8c5e0881e80c733343398bc7155e09f41928ae900d22f3c2f5826904ea09cc13d87910f3a30245b480630c8a46fc51a406380d22f3c3518b2b068e1e443ce8363072a41ac1928ae90d5619cc5e3894d00c6146436b8bc90ad616d43938e7b123109ee3818a07165621c41ad8a6d027a09ea2f5c7030ce62f1c557827d140e0c9457486ab165601a45e780630f6a2f2451a85a90a3221c453685670ac22ee45df84f90f8a1f8443645198b521a8c1a387970f222034835879d0f8a17ac7e8836709ee106428c47b59a3e1ed43c8879d18122da40178a6e8f6b21c449f8a6d005e2da2381c32515d219cc5e38b2b068e01a45e78369155e2e2c5c7879f0e061e843c987a710be1ef41aa8ee104d2191451a8895237e2da2192cb2b00d22f3c1928a0706d22abc5c5832b074f09bc62a432596560c943cd869700c61b443208bb6864b21c44e38a6d04f7159c5dc415f868e09f46ee903080d32cac03490a482bb0eb460886e520a6254c31180cf06360f6417a81d9210d01a6353827b16d22f0c5c583ad0dca19144b78369140e2abc74d83470da6252c4a386070c222f1c0348ae91822254c5ea8623063621c41ec82f503b229b2034c27d0d4a0d1c818826f20f21e5c3c885ab0b5a1dc43ce8c1d05460d9c1b1832500d2057c0ae83a70f6a00325e1cbc315d239f43038611178e2abc5f8c27d12792f0e1e18bc31cba1b025e1c27b16d22f0c5dc83470d2e1a9c3038611178e2abc5ea885314da15840178bb7177e2f2427c819097ab1a9413e87970f2220343ce8363072a1b946088645232e2f225e1c34704f62da43538e7d155e181c3088bc704fa1a9449e8ae90ace29b42af8ad312a6158c1ca8de51785254e6088a9a927b40c419591168b2f04f42cb86ef8f261f8c5f8427b9cfa18445e38607155e2cac353827b140e24cc5c58db5072e1e7c3d08bd50f261e9c3de8ae90747288c774427b8d4a09f44a58947127e1e5c3c8880d21c21e74074827b072a0e8c37286e70c8a15ac2c3858d0bd2254c8cb8bbf0cfa2f242a18f21127a12c407386ee927f271c5dc91870272159c536463f8c7e24fa60dc139041e3de2608c02f0be130261d280e897e30d5c3408fd697db2c1c1958abe852f3f8c8058f811f860a5c5504be39df23cac14b8eec973b09d4139802a97332e4c348439391a20e4a5c9c25922b92df614b8ac896973f8c5a5907696d714d4298850916d52db666081dc969727645a54b6188c239aa5a5c169010e448c49680cd0026059c73c816b1c450a067b0820f05022e92581c053009a3572164c031059117de29085f695fb02f434d86b689bf0eb426f85f095df1e0c3468db2870311bc1c082a71b312b9e2078d1e92ab140c206841512a92b96134888e8a57148c29590a88df7033c37d4453906a20cc3f7906b08a52a9e5de8cfc9403159c0ea49e5870a320a3efc7df140227920fac1f503ee257a500c32b13d91f7e1958a00862733dc18987de95432a845534ac781c6472a51fc27d147d2af667b90e68cab195424040839dee020c0434a958626439a538c31d063e439a52bc4c314ad299657984db161929662618f92935f130c335484390860f724b3c9670c7a26ba52bcd251f25293e6948eab1a5234e46e14a459a3e357250fcc13142925fe4bf83d687a30f445014a158b7209cc2e945078d1632dc2834a0395ce31ea45dd0a904c5206645d881893f727dc0a98e40917743ec45d49ef98ea1ada3f9c5a90fe51d762da8ae4897316a425c44c5898a1d7212ac255197126ce12787d31fbd266686c81ca92ff475c1ea496186562b524a2cd191a260b74702494383322d2a3d9c1990f65246e48d90df04d20be4178809b054e072c22d89d692371e443cc91690e9e275c0e582a701360bd223dcb991725102623d8409123524466168a151799098e1318b74831f369c5aa418d831a063a47cc2bb21dd227e5328632885f44ec1eb442b885e10aa449c2d31a29137e26f8a669027204c47c48859aca))) (q (q (ReplayFast.packedGroup 6 0x158c8258b51234a20cc3ce906b169a322c32291bf18122c7a154c6af211a2ef41a983ad0ae50a0e141829796aa39843648296850716d43bb8563169a2ccc141856700360a4c35d883d10023fd42b58a4d153a12b41098b2509b62434139850716822d74357908d0fb62e4c2994297850621a2149c2830ace006c5268b330ac62d340398ad51f12028c1498b2b09d6136c625886885270a4c36587768527006c890820515aa0a0c5998693121a456c41a85030ffe254482586af16590a0e6de840f2145094e13e8f80832740ec43a873c822f474408b41779d4a2a22041cf470105047e34b8dc4822f0cfc47e8b04822732ac75782951d6501ee14586ad0e49016e852805b003601ec04b809305ee17fc04980971df60b44475407b80b601ec08b8455022605fc6db85ce822f016c2ea4113a14a0dbc03dc05b022601ec2ea85cf08aa462c38041138226016c6e78cbb0511044e77b805b0036198c85288ef0226011c2ea4113986e033c0688109020e199c14982ef156611547a089bc80e317fc04c836d026a40044c489b108ee25aa02dc25311de0114038807d0506115402d809701a6035406b913505e626644408193134a03ac310849d211e1a3c1a28689072a14d4297815b0ad60bbc4d389a881d70354357860b0c41016e14185c90816103c22a807100fa016c12988ef214a22f45ce8257052e18d407583e301df355c91f40eb84ae18d421e807d08be115412c80ef022e02f41348113101e03aa08bc0bd204230d4630869f022d03be31a8ec5008a094c61b811f0fa603bc0c38e31055103be3e98c3704a603bc0c28177055314c42518d4b0a3e4042077c5af0fa630dc8108c4f01de352c25184830a6247441f186a502fe0f6c1ca911d188103be28f80ee823f30dc12986af0af63c3c2438d4b05ae0aa408f8d0721fa0f8a154c04504a638c415442d784a605dc154c5311aae0f8a08fc1dd023e03e40778885091e2fca14bc283081e4294205805b00e201f45ce8ec5117a095c12c85c908aa094c4778645052e0b5c4518b87064214c44cc8d43102e3efc505857b21fa4084214899115ae37ac61b811f15ae408415488091876465c56442d7850601c4205805b173a22f412b82590b92103c22a825311de09a4852838b05ae05fc298846508b215ac3228c4f0d3e12bc7d38072895f174468289ee88cb14c42b58645189e30dc6c684650d4a12ba232cc370af63c3c2a984f709610b5e14b805b050622f412c825704a61914852840b00e22e742e4845511de119461b82d70d5e15ec78785530dce13dc2b584b198762fcc3f98c2085af095c16b44af8ba23102232c25904ae0e2c16b84598af63c3c2a984e085af350c12780e319b60b5a14bc2530506102c02d8b9d117a095c22a88ef008a42941f18c0516a60db422a857b099247fc19e8909052d0f8e19e813506da30dc7828f811f8e177c7de428384a623bc1418045012e0bcc0c985cd0d1a1274310428380b601146484113a0421a74704407180b601148a380c90e02173402d8045228e0324380880b01a203340678e0f21863bdc12988ef214a1154207840b117a096412b8bcb00e232543ae8f1b022630dc05e83e3085227c41418e3c885315947854283836627c47278e0d1c2637847008dc703c20a0a089d147192a044a038cef71a663a1c33386831e160dbc17789f11c35016e12988ef008a429402d84550b921dd4038842908b2451c1b88c9505dd1166852825311de016c2e48071085211543ba81630a62241444f824f06da0bba214c4550eea30dc09a842902c614c4482889e885301148a390c31c1e0dc457b8be1175501c602d85c9081e094c47790a500e2430c707899e87c715742b08c2715862a2c514820f17c5047e6848a9081df3bbc07c90491c9e03bc6d0411386de0bba038c4550eea007c129816300fa14c4751868900e206140c0811f028e455c1f1824f02260bbe1778f808227044c61b43e3913e131c3b6858911fe039415c8c7a822715ac08980bd085230cc73a4113817a0f6c1ca8ebd187101c622a81631d461a24298850d00fa05a43ba845f004e094c0978557113e11948f28459004e14347518689025e155c089807103a61ca2038c24f1a960f8c05e8eef00e203e67ce905d0bc64102038cd4b012212bc07c80711f420c342f18aad1d0901c68248fa51c9e3a640388da087c7093c3e9851f1e5a41247d28e4f1d3241746d084b100e30f8c038451f97e6122c2478d671591119622a846489173e7c2ef904288cb093c7c082ef08b330dc61a8de71bd50bbe67d861e80b7094c02d8e8f05de119403e8163003e143447790a508b2232435782050a663e044e5900b026a30dc2ee900d064234ac5248fe288b3429412988ef00b63a3c17781350a3d0bbe232807d02c6094c02d8e8f0a1a23bc85285cd0d0a36dc59c845905de02f480542ef840a007c2e6868512e21f4c12782531f02122c80882ef16fa3f22245cf41137a2fca232c25300b63a3c01388ef008a42948a390c31c1e0344084848307ba0c0e77b813505f730dc7c089bd04fa2aca02dd0a500b6058c1b7405b88ca10c48f2850d003e42945b4853300b616341b6836f040a23fc03e88fd07b1016e2868b690a66119422c843123ca3a3c0898027003e009412988ef008a429421e824f040a0db41b785cd02d2) (ReplayFast.packedGroup 6 0x1941e78c4d07b5117e4158a9c87e7278455b8a9d027a03745608acb0d8e206455f856107b72a741a389e101ba2b0451b875312963db424d8ab084a3278455b8a9d027a377a108ca9d156e20ac104c561157d03762b2855d157e0fcc5558a3711a62a7406e82091595037654e845f07e60db42b2855d157e1b2c56481350d3e28dc868856301ba12c400d8ab715863e0413486cf0bb2203a104c3db0d2e1a8c1cf86c709f21b3c429813f0f221e4c7238a6f20d609443dd8209042243d477083c70aee17844b64329a26a0ca225dc1e5155d058624e8160896317d453644af8e0e2dda204c5050811123e070848e824304842aa44ad807e2d6a254c1fb13c9111e30d86e880af111c8dc40338066015a230c4611425128e2858bfc80ab01540fc449f8c7a222a215c5c10855123e071870e88cb033433a445f953a159451b855d157e158c55b8ab113b213e422cc4530275115609f84f9033215d4476878e8853276403143f3953a0f6c1f98565146d0fce21483f31769114e2028062885315942b1855d146e2adc4e18ac50b6a2afc27c813f1bae2ac40cb8aa50b4e1eac6d982d1068a3a7c56586a30276181c2028eb700c6185c56443f38d96157455f43e3998205c21edc563156d0eee1e18d8887570cf47e242ad9346411404342ab933a0bd2007c5a9001d07c632b903b08460ae453541938cae1ab4384819281433cf40f8822f23e9027623b863d03323de43c7918703ca1e5c3c88799102243848b4874f20e2151c16d81c90cfa13fc28082ab055a028404e8627097645021ccc5b5002e105465b8e871a3e38e468880e309010e06357889a86fb44f443f42d385a6457a19fc56304f60cfc20784150c3213ac4888b750b9e0adc342860b0fa6093c1b79008867f157c2b18aa3142a174c6d485070d1a1a141b7896f0ffe32342998ce511050ca616b827a85e7235c1798baf20462d6a179cbaf11ae1b3433d86c9170630ec5ad83cb13ba1eec28d87931eb10bbe8ef8aca85cf1f7c4f0412f8abe159c28180270cb205240b1812f0d12323c751412f804e04bc3488a51036a14c407090ae85cb263451c80fa85c33bd443d42d599b647d2162c25d224e0bc2150d0951f26295c3814297951e2a0423b8a7285272884516428399b2173a11ec38b071e0d446ea422d97de2fdc5cb86470d42328a0e6c5b70ba5067e06a80d70cd9067689091ad0cc9065e0cc897c831f0eac1ec416191c20e2a0a1c23b045238cc59d80e481f727dc7a8407384fa2a7201fc90712161a4c1418b3f00e62d2436584f901b22c7c0c78b2502c22d348328835107a20fc3a487e30fde1f5c40087c1058a36040cb822d039a03ec01f856d0a8612a42ca403f833e067401f87210e5a050c10b86f481f7086407d859a839b01cc141818f20ca20d43f182c507fa36f406c8b25163e0e640e68329153908b60c79065106a1e9c06c8b25231a2c7a0cbc1991e76084c11e82150ada15c41e483cb07320b840cb416181b2058458f8073169215940428a4d072a2a740cc822c83431fc43d48e28831f03640b08297031e06840c9c6571c66032c35681928343063c0398b490d96395c16a418f81b22c7c0398b49031e15945268a9d033208b41ca81a0845b036458f834b052e05841418b3f00e62d2427c8d2106fa15ac3d480cb0f4203a45a841a182c202140c7c283052e16d40398b3f0d662ccc00d856904d209cc54e9065106a20ec41987e30ee21e7416283fd080a36f474780630c262d4465c818f06de094a0c7c0d9163e08b413e80e905420e548bb416196ba05840d0818e82c32d740b080bd01b20eea0c7cb5d02c202f48c488350fc60a0c59f8073031e232c59582c5080a2cca0b0cb5d01b22c7c0b087790c8a0a4c6de88de85272d740d0c3fd00e60a0c0d0873e82c311bc5ae82930aca2d7406c8b1f00e62d241418b3f149a066410a87f70f5e208a06cc07302c22d542da80d91b66471c213864505ca2d743d583f70eda14dc3448dbd165e15ac29742e581b205845aa827b153a09cc2da86b308462d4465c827d1f020db4168c3ad18210a4e2da807316920a0c59f8b4d05261cfa06cc0730d26419441b80d882c3186c09a861b00e635ec4fc8283167e2d2427c86cb0d262114870857902c101ce039829796aa1b247308dea82c32bf45ae4073803601cc0b08b5d0d360a0c2ae90eb106a1f8c59f8b33052e14443408b4d0a2e20f440088330f3a1f0c3d3890d05ae2c7c54e8561149a0b4426d8063080630245a842d18b36070c0de8381093d0a5e1418b3f166605845ae801b00e6243416b8b1f153a0ff42028e8f00c6184c14b407382c22d7403986f6852f3c8c5a841618aba006c1348283167e2ccc349890d05a20b5c0398ad502c236648af82a716a21a742b08a4d0146374417286790f0220dc3f286b5052e14420b0c90d00360b4416b8ad500e60a0c5a685b504d22cfc599846f05de00540298045009636f42b08a9d149a028c43483f302c2310c3c3806305ce232c14a8cb918910bbe23f890d05a216d44688d3285af16d46d9827304ea06bc23f802a85a32c7c35785870dce032c1ca8b51153a46945d48832852f0ff46de429389f2114a141c777052e16d42b3801b05260a0c031904b04aa2a745a882730d661ffc1688b5d05520db412942d18506018c14b8293153a)) (q (ReplayFast.packedGroup 6 0x14409140bf8d56020c6668369017e063c1f48dff0ada34ba0c7cccd06d21aac0ed8dfe817f020c6668369017e063c554806283b713640a9418f934602044968f4714c237cc68c81e905ba378a05fc0bf02ab021c89180d1193d02fe0318abb023635bc6ff40838ce6020a05bc361031d020e04180b7199a0da44ec856700c628a46038be9080a0d1c09e87ea816f19cc5a8408393b2175c66683690d56159c04180bf016e3bcc8a583e3185648f429940b78ac215942eb86ab12f2055405b8c3f0a6a14cc3488c2b07d2448489e8d1f006102de66683691982077477b80b707b2076c8c040b786c2040405b4155999a175c355897906d20f3c1e98225055a05540b381db840a2b7a0aac231044a33341e786ab187e220c29a85330d2202a46158f21006244f205fc48913b2020c24a85d7199a0da435586bf0ace1a2c28680bf03b60fbc1e783d304663bc4156815505960a243838c130ba50b2e2bc8bd300c601bc668835f194d05563558aa702aa212c00a82cb19c50fbe66686ab0d1e1a2c1b4856707de33342eb85a70a160f8c0ed80bf0d56142428683690aca16622d3c31d1815166635f8f0b1dee05c42bc43e381c20d8421d901283b7143466683690a4a059c1b09012817f33342eb86ab0d7e1424286868f0d160da42b38dd90aca076c2cc85a707c6448c05f85791a3e05c477f819c8b4f1424285868b0d5633341128231103e436c3198f21113d0f8e2d385d316c2376c1f185788b4f0114025857916da05c22ccc6ab07df2a9c1f785d2810733341b486ab0d7e175c2b38a070512020c2b2857900c601bc13e8cd08b13142c2868b9d140a00aa2bcc06309d6289413e80630bae2ad455d884f16ce46d47cf877914611256666836913da018c24a856715fd12560378ccd06d204f42b284eb14ca12521b3c3470d4a1e743fd87c506ce179c27b815b0f4507a66fe8d191bf207a46fb4577a11e01e205bccc1247a059c05b81dc8adb04747328bbc822f0f3408b80cf153512262eb84890d561afc2b28b3300e62d3430b855780c613ac26d8f9a89131aac35f8ccd06d227d42fa828d05120c741458311002a00940148261019e038c1ec9147026625e428485030c6a12240aa8b551b5a292a2a9c4eb1f35150e1b1875d1c760f748b083d48a7b0c7418883d48a3f283c59a8bdf142e2dba28bccb11da21114767429b8dfa3372121c24316160a6c14a8de28227044c657828f1959141e18a8a948a0b22cc1c545018c2e1b0227fd0f320c11366281914a89373be4736816b1c2112668738cf914d50c267ad830880d30d1c4cb839f198a0a3c034449599fe24b4720445f8b6a18d43ae8c950e4d05d60ba8cdc85af0d1c85a886a84a3272c4af41db8b6a325c5d141c5931a037622f82091266027c54b814d146e2a7406e8ac113c2076c4a5409f8412053451b80dd1582027c10789e11266117a04fca9d013e04c44358209153a053404f8131038a2adc1288152838b0b5c3cc801b1592082404f8131029a28dc06e8ac10e9e07140ca88010dfe157c0318abf15e2066484d8599154a425c56542d7813e04c40a68a3701ba2b043cc874f038a072c400879121c2082455882d7092a12642cc855f157e06642b7853d154a15e456542d784d2435c3cd8a9d0d2e23543688245111e1b2455f8aa505ae2b12104c209159e08246eb849b01ba2b040a68a371556084c54e809f02620ca46a2834506ae35243cc83230e9e3e54533449b829a2a7455580dd158228dc109809f02622a948c387930f760e5c1e44209953a027c09882090f9e2a92104c09f02622a741048ac504231b2417f4209953a053451b809f026203745608aab042640740e5809b138a06541048a97057e1e0c79e838f068a09a462c4209829a28dc0edc0a3156105360ed814d154a375c4e1802f1589076e54e809f026221ac86b8697048a08220a6c09f02622a741a486cd029a2aac8428dd7230e1e4c3dd879122d20e5c83183c7054e0c8c0ed82f4829b2a7404f81310422053455b82518e5624cc564421193c2159c108409f84a2159c04f425184a2117e00c8ac884a328dc128809f153a037456088d508be157c3ee8933214a2afc55889e1041e04e4438894b0f32026c0518801152e126c3ed8e9b0b1a23fc2e582f889371b2c54e80dd15822b2c84d849905fd117e04f825111aa1aac3ee86c31cba0fce2e2895485bf3ec45b38f9284a3027c3e8809f00322b2455282510ace28da128c0dd15822a7460d89e103321e9442b8aab21262b2a00cc0191539027e54e809f00322b220e7c2690035006600c801a813f276455b8063153a094449982df212a0d1c04f8561157e0fcc3f481cf080a2ac21f9c25112660b7c55b9095153a0d1c04f8561157e1b2c73e8aab0d2e1eb43cc87bf105e3df413480dd1582018c55884eb1386375c58985c5158a2d1478343db90f221aa04fca9d155603745608063146e258c09f8f6d013e061c720844919390b7e54e825112662aac55b80dd15822b2c16f8a85146d0b7e565825112662aac06e8ac105be15843b28abe85bf2b2c06e8ac112662aac54e806311a6233c105821904120e7c35183470d2e15bc53b86db132e331403484d905be1e22128c0dd15822784128820f042228da128c9e1156e2a7409e86ab01ba2b0412883f30b2e2aac108845f157e) (q (ReplayFast.packedGroup 6 0x14d434486990d5e35141dc826282f7103c2b1842d0fba256c38284bd0c0e10241218ae704d233340a481310a06104423380c10ff205ec7448a67076e44f42a0908d0d32098e1308a3b1fc5098635a88350f26097e1ad84ac848727641b642338b860af40f04221805623447a9420d87ca005413141bf837e0a5a0f4c5671dcd078631a8b170c71076e28f8a7283b3006c120837303963e0477e8edf196a3c046a3829109262aca0e5c20d13a507262c38b8d216d063e2db8b9082e30d54256416d91f200c2029c053008a119a0afc36f1251055650586af122e03bc32e89ca824b07641ee40bf91c20e3205bc25d06220bc204dc09b03b5021e0428cd507620ebc444406f81ba19cc0374083872a0b5a037c9d900dd01ce0398b5081030a3412f910080df020c66683690d561afc03781310102172c3ee89d0810304c46668369010e020408089d103aa1f72059c6a502bd021e09886ab199a0da40598087199a02041e686ab06d2330405b838f071a1a3c0938afb055a392205bcccd01020da404386ab022e33341b489a302621aac35f836123a2059c013850d024a10ec44386910b8a2b7408784ee810f333404083cd0d560da417b80bf010e045c0aa8ed3148a02dc2da8691002614246738b9f02cd055666686ab0d7e0da40128a1507ce059c070870d1f62274205bcccd0d560f342bb8ed3148a16d45088a83016e00aa043ccc105760e34347868d024e2bec2e982ab12b1020609886ab199a0da40598ccd06d20204043801322462b7a092c50d0d8a1f72043c167019a021c56f41178d1e049c89e829b15f502fe09886ab199a0da4059c9d10157140c3ee8535235214ca040c131199a0da4538831f051a097c144831d0e0e0a2c1888015004a00a4130838b019e037c07191230102059c257886713ce27c44f1863502da27cc4fa89fd0b52191c31f406f8d56020c666836900de0a3412f8289063a1c1c1458311002a009401485190716033c06f80e32246059c21d85350a6213dc284856b010212bc2f580ab210e05c2055c9f513fa27242ba89e881030bc4059406f8d561afc0418ccd06d202fc03781db010202ac08b812515f6088429a41258f9a1aac35f850d0b9633341b48155199a0da435581db0a62267423d8062822f02ac66683690d56076c0408243022e2bec3458243020207542e941178026447a055cccd06d21aac0ed8081015604941e683d3022e0ce419b82f703922bec0c7850901c213bc0e584751cde2fe20e5c9cd02e208042d288cd146507260128ea3024e02dc66085b51a35045e66683690d56076c04080ab024a0f342bb83d30d7e47441b0818f0a1a3a8c05b852f198217142da8475022e072c2a5855d1cbe07220e5c5b51d62163c2ce81c995ba2e24534418f95f6059c284871f02e211d44e64125999a0f342bb83d306d21aac0ed90470d7e171c05b8afb173a14241b081670e3e049205bc50d169d02ae66683690d56076c04086bf048602dc0e480ab0a6214bc347818e81573334355836903b6072c1028afb07ce02ac09241cb8d561afc2e385cb199a0da48238881142a09d417a83d9173a246418c82030eea0f020e4c6ab199a0da4843881e824b05c4092418f8d561afc66683690ec614340aac13323020f6205bc1db0486033405b81670a1a088205bc0cd048614d4284871f0b96078403189cd08f6043459440819346020404391231e8e0334082801315f6059c284871f016e04960c489cc816f126c1478dee80df1aac0418ccd06d2026c0aa806e813735bc0a9843b1856140c580406f8106063c05f86ab0d7e33341b487dd039633042928529016e049404d81e900de08cc4fa89cd079a1f341758c93071e27f48c387990e9e07241bb8e0a824b333435f80b706d20ab41558cc1109e156c1658025004e049c34885c7148a090c1e68124859733341b481670266038427785a50ad102de1b482cb02ce04cc070843b016e4532165c027040a10ec8e88242855b0334068920d02cd01be66683690556149435586bf03d201bc059810104650aae0098017053730040b3406f999a0da40f485250a521aac35f8233079a1f3419b82eb12be1d746e68c9d052201bc51a8df08467090c1ec91810443049c3b141e9826603fc009821e839702fc66681cb02e20f4c0f0c29b052a32720e5c083031e213c05f8ccd06d227d44e681cb07a6090c134835b0f321d3c0f082ad097e48020f0c2071f29072e666836913ea020c05f89cd00c6063c42786ab078607a41658023004e005c2858435060e14cc1a283570f321d3c1c2809b07c60fbc0e481cb03c208cc12183d9091244848d788e10b220aac073822115b21d5c14a87332476321a119c3cd046512261ec89c1199d0fbe29980630aba267488f8ad9052a289464d43e3832a07221c2cccd06d227341568189070a07f41ec81b3021e157427942cb999a0da4355818f139a07a4031811b087630ac64780e10a66464438f8391071a0f341218ad9235e0a5463b41e9909e07a404d914d02360ab65c48a08846704041c6838f191e0bac7f941e993ea27f48c387990e9e453461591910392066413e8a1a831f1aac35f8ccd06d246d438683e901ae034407084cb031e07a40b385331fd2464438f85cb04860f4c1e6838d02e2324c4fe89d503aa11d20f4c50d0a66049c362418f8a32) (ReplayFast.packedGroup 6 0x109467540518022157c119806f03e200d46dd8d890732012609780508023140c008806f002e163402485670d5e39543398d0b019e31ec8ed8abc8093004400b858b1cfa157c84a86af0a06159c56980490dca01c43ee8fb522f214d2038c50300221abc73e855f0ace2b4c02486e516ce423c1288563002e42cc737886312a901260088e7d00de1abc6dd83f30fba140c00886af1cfa157c2b38ad3212a3ed429a80c100f606140a789eb026201bc1ca804904d2171c339908d068a01c47308de70d4a0b5c13e820880e300d42b180110ce6157c03884eb00c601cc55d40718d2e0d6486b8987104901265518b7507423d341fa8c96802f39f484a86af0a060b7c4af85330e161f72008c55f002e159c09a8049003609a42b180710022007c06480d312ce054411f8899111e249c1d6908e80e3140c3578017026a159c02485bd003602f42b1803504ea448c1b7896f1252338472a83b1075e0f4427583dd0672447c47f80ef082e272c2668619201e3fdc80390010886360c23c8eca809305bc05640178ace26ec024807102de158c00b83231e720bca00bc04900e204e42af81490d5e140c00b817b03b214cc2c681bf13950766357816502c600ac0df89cb01ca10d429741bf87660adc0c0417b809201c40a4855f01a212140bd8139002e058c01586af0e0210340c782f5211a14a469d417b809205240388139002e1abc01a85030a6a05ec1f488d112323ccc732417b8a060124357853500e204e4067814912d20bd4251843707062a6a00bc01718da0e820b7c6af0fb60eb42c3858d0b16423c56988ff139608d44e041498126012403881390abe052410f80d1090a1abc01a816f004e196448c416f812604e40a48035005610340c78da3086e18620a4c093002e01341d041398d5e140c58c407180921abc2818071002a22ea038c0ad144e052409c86af0a0605bc3ee8071041905be049841f0d5e2a0c026910b127631e20a4c6af0a06395209cc6af006a140c17b82f52152135403887dd0b920db4846913906a501c628181490d5e42a41a98f0f029e01442e38070815b1abc01a85031caa02b417b82f5215204e40a7814906a60144799862082731354357850321521f742e4908d06a62e4c00f8949031502b605683391d8628043ee40ad883e024c3578503140631ec17880ad215201440b181490315014601583530e021d02024c563006a13ac28186af006a05ec2af85bd02de004c4c8856300920dbc4888ec71ff6386414b81390525012600a8051009e0124522417b92ea05ea0b7c36f02dd060648487fd071d05be0bd85630d5e00d4281896f1caa157c67085bd0302244427583dd223e3b1c7fd816f037e35fa0c0d1a723ae280a09cc13912862c820bdc0350ac60dc412081cb02df13ac4888f02806b103c01a40eba3660be2060c06f1b1100d60c087dd01d6013c2af8567006a35bc4ae811d018205bc29b8cb282df1f746c483710ac6159c12087731b96157c116816f08ce11b40bd84310b8e0762116cdcb0e0e1f746c483710ace1dcc902830301a216d40ecd08d22b103062b3803501d61f74027895d023a35bc0c08d8906e2158c120855f1f5a03040bd816f02124812060c1d90fba030417a8567006a03ac3b98dcb0ef216d415c908d135d060603781d90ace00d43ee80eb0ee609a40988dcb0a06157c6b7836f0a7a0f746ad884310aa3f94086846d137a181c2e386910d32097c3cd883f0d6a060461b41d98fba03ac0278567006a1dcc13481311b96140c2b1855f21863b0c17489df03b201bc19c836f0496181c2e38691211a35bc4ae869908be3f9408e822d040e42c474489bd14aa098428f422d885e05bc3fc89bd141907662b387dd0abe00d407582e92186013c2b182411b120dc46b7895d1fca04740b78d9902f70dc412081350526072c78040eb806a05ec6c480351b961f742b380eb1d860bdc146856302f6157c6b781d90a6e436c24082431fc90766761801b045a0764087907482f703ac2b3801b006a372c3ee806f067248540bd424b94be11a20bdca15067e2912075c567006a372c17882f9051a107c03ec1c51bf601bc1b781c4806b103c3ee855f02f6098c01a8881051210b40c74035806a10cc21685030822159c88f840f0fba157c0bd8149049601f40378291053602f4154896701d61a7c33b86b685532e7400d429b986e0a2412988d8852301f401a842d081e0f342bb8289942a0e8203ec5030822159c88f840f049601f401a84330fba157c0bd8263026a2764116c36d05f506061298ab280fb00d421885631d1100d603e840f0fba157c0bd82630292140c2b184110ace06040b28e6f02f242ec744803501ae130c260923f085e14bc1fd8220830301f42b1853109823a2203ec5030822159c88f8323081e1f742af817b04c6119c0c0818500fa205c666881d0a6214d434486af07f627fc61983d7026a30dc51d89bd0459098e32685370c9e121423382438a62034440b417b8abe05ec119c029046505ee20787dd0a0610440bd913512b6157c2b18567074210b420484031a3e0aa422f82b905d2150c0c18c6319020f620bdc563048605ec04a809901aa22040f48aef09ba35d20bdc40f0abe140c0bd823312d105ee20787dd12b6090c5738269199a04c428185630abe159c2168705097a181c0bd807d102e))))) (q (q (q (ReplayFast.packedGroup 6 0x36d43cf87a10f261e9c3de83a282e3308c5a486a710a22e8473e8673157e181c60c827d127a05c20bbcbed174105c60088b0682a3308c09a8c2108e6018a0a7c3670f2105260518e4482732fec7b48a7e826b006c1348fa7169101ee1d6807b084615ca097c76d1d1d04b609f82d6824f29c4129411789661202063c13d0ddd030e1f883f90c09029600081e3022a168463487310e661c4c3ab80a5064e086a05dc43f00c502b61078dd28133093c8ff832106c61cea048c3b1067244d447e8ef50c6a18dc3428c7e811f173c4e78618811b18642e5846681170d1c0b84013836a06cc009818081130ff46b9407b875a137c15f8edb20e602bc1c781fd1de901d6481833114b9013619487aa8003000400d80dd009a000483391a500c6268425091f311dd01962078062809b20d43c9890b0002073c7be4009857e117a000c0991272002400088e48013002404c820880130024137890a80130024056832b0116023c17187850e9e09343bf90e1011a02445a6855d120208542b188fa802f09bc06e4009868e022c047832b04de1d12000c9b9009a005c0328009000202640468091011601d448088f1112e2d3447d84f90426071a03ac07512e6023404580c280eb0194004800101320234048889d114a228410a87f70ea21ae2026c04d13260196056807500ca0234048808b042a1fdc3a8852d121501d62b18972809b02b404c800913720004044808d0122022c03a898b1282245412682130e961d1c3a781c721ae438409787bf09ee13e42a3897b0ad61aac7d885331cde252c4358f7d07962234098826906461f740b182f907d201341104075811a024403a824d0e8e43843b3806593020026004807b122a01ec4dc80010132157444b88f1169a0934109874f0f7e12dc032407b81320234045807b0176157c49780c38a5a04fc64240bb80f602ec4dc80c301320234048824d04261d2c3a790d70f7e3df41e583c904d20c8c1ca895f05f215342a588471d5102ee2ae807b011a022c06387990e9e14b405d40c78aba214c05d40c380f6002404c8941018615744cd40c3849a1d2c86b88530abe25ea03dc3470002002445c89b90d4e00040328587223642941ca91910c8a15ec303889102b610642f989a10d4a09f41b281a50bd1002604c893900f60024046808f015a09343a3916906fe0ca449240ad800222ba03dc09900f6002419480ac8177157c60140ad815a15745bd40ad811a023c1bf87ad0e9e242c000808d011622bc296855f12e5002603a89ad001215744c940098d8e00044b288af0c7a0244047824d0e9a1d44408800880eb026449c4001937202642b28561130200042b380750d96023404888db11ea23ec32080ac80eb00042b386cb00ea23744ab8641023e231a03ac6970d96023404882150fe21fd486b882f11ca40c432088c0801318ac33786d080030244045808f000215840048075017635ac69b80c312be3e4c80b8cbf095200940968d170599030e0618001017634dc0458091011e35ac00480c71b0a112c49b40c7812202ec0458001018e366c00480751b2e1b544a083971255031e06185610012000405d8d37037201d4048808b14fa36142988091011634dc0dc8d23011e35ac68e8091011617e41af8d5e818715840048001017601d40458091011e35ac0718d3701c241b401282cd025a320c061862f18bd030e69b81b9213e18ca05dc0750012158405d80e301c242f426483bd024e01d47c980090ac200040468091011634f469f8d310daa159c09c40bb8ac20fdc29b8e1500eb158400086ab00ea03840fe82011ee634da03ac5610012000403a84c70c9e436c1be858e80eb1aac048808b011e35ac69b906d19060cb4012869100ea163c439862f093101d60458091011e35ac07184cf099616fc03a89a08013158405d8009005e42fa004c0010ac202ec004808d0116023c327827f057e34b205dc0010122022c6ca4075818e0a1c6af4009805e045a000c561000204d40e982cf011a02442b38a07001219cc2da8bff01760bb468f86630c2e11842758849142232c428b8ed11d7201d475a40bb940e00242da86a71b3212cc0f040098d4e0234048808f217e21cc75f4001826a074c05780b1059e02ec0048001018602240468091011e05242b090bf1d7e0bb41758eb5062e3b041468eb9051e09c43af833282931e0c15f8351071e0ed417041399256262c4bd82150fee1ebc3bd8914826b15840468091132624e44df89810ece15bc3fa885d105904be046808f22d204bc498898b06fe2472097d16921c20234048808f0ece15243a1892a824f06e429b86ab1dba14e432a80e1055d045e73d8486815b3f5410a409980de26e203dc55d1269014604b809901aa035c65e404994e62e5c1098be48023159c00880490cae157c02885370335014681d86570d5e3e5a024c04900a2004401a86af013602ac2da81172119012603d801100a21abc01a8503117644d4024407b8022014400a801306a6140c2da8f0e80e30044028855f07320044028837d0abe3a1c0388011226a157c1198a0b090200ac3bc85630a0617ec68b8127070101c6008913502aa282c00b86af1e6223fc2f6892880a300440288567100901462b3855f00220afc3578a0b0be233ac1da84251e3a05dc5774017802201bc00b8a0b0ace157c02882bf0be2) (ReplayFast.packedGroup 6 0x18202fd04f00bd020e57180dc80f3086410583470f7a1ee43df87a120d620043e490cd1dc243c418681d880cb020c030405586da3f0200cc01900f201c40bb8ba101062d2458383a701b9006602a8c21003201942b1867317f6020c5a48a7f013e306409f827d14dd01e661080559692015409c406580e22e8202ac563003301c400c8c1517422d2453f8b790426015461081cf06920e5c3ca405596922de41a48071174229fc10986971912020c612839b00aa260c3dd8795026204fc3d3826917f62f6c3ee82a705b22c1c20a8b748033305400c8083003229fc03886a317422d2406e8213073e0d1c746827d0ce6306200cc01914fe308406c87ed1ed236f4307806517f5006600c8c2080e301bc030c1351841016e2d081a310c1015e15c8cdb05e901561cd912a80a700bc004403f968e2d3200dc01b04d23e9c01f4013869e47f2005c9c115da000c00580110025002e1d6833b0ad20eb484786af129201bc246400380de002c02a82350006014c5174055819638cc169405380161ab432b86e5075a0e543be89490286000c0298231095a05a410380552236076a02ac169040e3a046168a911706252c48d8a9880a7195c3be8154804712b45c188291521007e7c0827d01b9002e037800b003e13ac2da8003186e244430c86630b9a09548da80230cb6089c0298055044a08c47904055800601c44fd40538b6a0a0c3318c451a660672011c21f01f1007e0058003003e033c08282350462042c07f80231246376402a836f00a6015c7c68e3880a70be4038805280ab439c1e785008047007c08680ff021608c411a80cd0016008c16882f505f2180c02a897f13b20dba02ac20700060f3c28080530abe103c0cd4053839215a2011c01f01fe042c1188235020a03442da800300460eb418e83cf0dc21b7c280805300ae344402a823e80af2b9c17240558d1e153c32a40538b6a311460286910a9e04ba011c5b50046185c4af86a7188a47846024023803e08d4085836f07a9007e89a8154801744d402940038d66000c2b180230016167c114823b00ae3c842da80cb01b61de2005c00b003609cc0308079050a015403c800b000616cc59d8023003609d4139801f0b020f8406484ef0b49007e00580030036016c03c8e3322862cec35682730aca0d4c00f8243049501e602d80230006158c03086b30c3201e40438beb2031021e1f685b51d1e2104687809d046501e6042800280b7002c001801b04ea159403083ad211e01ec12683d9136e0ce418781808047008c02b800315da16041288beb0b49015e00580030aca08ec57690d1010a38840754023800644d4011805384760552011c003226a021c005801b07ae0f7419c830f0121000e001802300a6006a011c607017a20c402d86088007000c011800b0672006c1878091017a014a011c01b00461acc005808b07ba0dbc13a827300060b1444083b1075e1abc02b811118d6096c58480e51a9e01e408b81291726023423586910cb2088208bcc1f11021622088c00b0d66022c1ee836f04ea09cc001888107621abc02b80610b6a049447e80af022213ac228811702de00ac45e818e82df470c6418bba824b196c38e8d0318f9022e00582731102000c1d883af0d5e015c1e78023024a08c443782f511262d6443940798cbe3ab2011c061001600442b440038d5e015c00586b30dca000c24683d507b20dbc11a822701d5000e0058339066e1abc37286e704a6015c79889cb1332000c04a80230bfe249c03c8aa3080635dc8b5834d0b961292036c03703c601b202bc3ad211e002c35986af1e6225bc12988ff06de12340b7405384d2022c3cd8f0880170184005801b100e448474384e080171abc00d8aed00ae00c411781930b6a1acc1d6825320a625bc0309121091a0dbc0ce81e107a6002c1b0891302960a0c0ee861923f61484029405780362bb435783ad0dca414c4b7908f00c21acc02b90c521921a3c1a88569121e0dbc890896881171acc045425b875e123c8a18b0911f9094e37384cf0dc909462c084330a620acc2c0887702861692126cb3b1c660eb43aa908f08ca1e32121c8ff0672090a125c2f522fe4062121c585122d018612d911b00c2161c5c6801b0c5a2e4c699408b811600fa119cd170ef1072619d83af0a12161c88d86af04b6100c11985b50c5a199c21881c884671abc119423f8d5e171c119cb990a6508b619584ff1b8108862db85b517662e740158b030ba9087e24585dd0bb63e3a10dc27d153d067e89a819e81d731ec6df8015043e03aa10ac5b5035e0afc6cc880b1081083e8188b3d2345040e3538f93054241540818f20841b160442f90d08207040c53342098b6a109c4908a6a837f079418084bb0eb206fa009c6af0fb616c41d6825b00622b4c2c681b31f66004a04ed0cb18260d4a000c001013908060008c528067000401941fd800244fa0f8c0010e6907660008c6883a7000437841c780021bb20dfc0010e4506e600091aa801b000400641a580021bca0cdc9bd03b505ee8b490e10332251416d40b78e0e02da0b8d1c91761054623780c4824f1a9c18440838182308c55f808317420da452081271831020e0b88bfb18462d243538e7d0ce6181c60c8a71157e1a9413e893d160e05ec5bc815114fe2b4c09f808312a505460a8843d0aca30542ab8bdc82f7)) (q (ReplayFast.packedGroup 6 0x11dc71f83e5002a00940ab4091801e2a8c0038565047e09ec04c812f026a0a5c2d4805f049a088411280910672080417c82f1072a0b1420f82a7039e1a94314847710223e6439b885b088e06ca048c007001e2a8c02f856511c20aa4695809116ea29d400a868d011d02460078aa3000e017c15488e11a560f5c15d808f0d1a3394133836e80bf08ec11488e101ca0adc11e400f800e159416d808d0442017c2b18153001e014c112836f1c3d003e02f808d095a001c2b282db01221694007836f050e10ba048c2df0aca158c0a98007047608a484380510131017e04684ad000e159416d823904ce158c04c8091001f09a41a38359001e117c02f8e3b07b102462b580990aca001c110823f00a602dc0978297044a073c3f9847709f23e6413e816e801f0894097823f0f2e204400781ce811b023411c9018811b1abc00382df0aca05742c081b0800f0b7c2b284e70afe099c06b82db0afe024406882df09ce099c90285630aca054c04c8f5f01f6038c745808d025e129c1678591044a093c7218e031942001c71785cb0816011c14a82991c7e11dc0ba4007892e001c38d84e281230b7c273856504ce024406bc9750361024604682df09ce093c06b85b701320a5404840d789ce174c78f840b09a20a5404c408d85be139c068856505b6158c2da80d704ce02342e9841303aa169417c83d302b2386a06bc583098e227a046c5b501ae0b7c27380d10119035e07080d101ae131216fc23f0c320b54023408d84ce48140468af883ff2e7404741b58aca011c30c81b105b608840288027025e089414b82df1c7d009e11480cd01a615940d882210b6a117c3bc8ee30c2a009c215808f061e0f640ff853080a315940d8822105b606d402882e1844a0a5c6e48e4d0a7e38fa028c051124223fc44480e504ce08ec4cf4221849e347422f41b185b602642b186af0c421b8c3738321076222240da826706de054c6dc8e1d0a7e385c26482d2808f159416d804701321abc11082e10dce414c37183b1036a06c42648e9f0c290b862c08046844316042b285630d5e0ad42da86e720a61b8c31083af0442199c08e8d4f1b6d011e5d9856505b60b842b1866317fe014c22f80991c760ae40238d1d135e18c407084cf036a06c41338152836338f4725853f1b8d011e04c8e8f0ac6159416d877915d224141f5861501a2099c0a9804703620372170c56505b6089412785630132393c0979193052a415c16fc477039d064e3b58192855303941d486710479071e15481c70e210b6e2b1856500de090a126c6af049a27041d6807b066e2a6a16cd0050a7e3b1a0d1c91f03450b5615580dc85a712cc30a4063883a018a166c41b00c50b2e1ff8062857b110403142af888a018a156c44900c50aae30680628553100403142a18a7615a214dc53b0b1d0a5e29d8484852b14ec24341b58a7606d20dbc53b036d00662ad8018852711f400c429188fe0062144c55100310a1e2be8018850b152c00c41ab83560062141c509003109fe29385f684e3025c5e842638d4a43a2130c6b11ca50806068846481e7016410040df81be4152019c0f30065097e2d486a10d8e003c23b84f9102a229c7138e68844f195c356870880ab184c2758231044e015212ec0af1395060e8a68c2a82fb060c0be80aa84b742a41a94259a29a1eda12ac6e30dce19141bd42518b0e006210ac4db00c5076e89a82148093012489581da812310c4268401b8036024210dc01b0435008e00d80228497006c5174049803601220e5c01b039503ee00d80fa8487006c4e3423f803630da11ac01b195108ce00d8cd68463006c488422f80363632113c01b1e09089600d87d2843f006c4b5420d803622d2101c01b137507f600d89b483eb006c5d741e180362f620edc01b172d073e00d8bf28393006c5f241bf80362a420d9c01b1599068e00d8b0e833b006c616419b803631020c9c01b17ed063e00d8b828303006c5b941778036296a0bac01b156505be00d8ab8829b006c53d41438036303209cd14319d904d600d8f38825f006c61d412980362c6a092c56f180503de07b81be82372c441958baa822f1a448e38db307ee36cc15f8558822348040c5410385e20b5417b40ff8a62115c2d240f999da0552075c4b30905036609f878e813f2b5409f8afe809703ac354809f01b2012c06e8a7100de0cf456f40eb810a083484a83df0b0203640258e7d1f2617d406dcadf01b9036684a806f01b207d40c3810518ad036673e901908c604242ce8a5909dd02f60c2892c809711cc106804b013e39f4239806300de0cf42e58673224208142ae86a7073a046c0ba85630b3a168c2b286e721fe06cc8ab912716522aa406e8a3f0656298a025ce7d013e172c239867322420814203804b008200ac12c8127109a027204fc581013e425435386e707be01bc339847321fe040a04fc4730419027656e846700c502662ae801881230db478283aa8117449465d825d22a209dc0678c7a810f40c406e40798abe0062038c1fd00cb15bc030c5610031017e89a8099040644a449080e4803301c45d08b490032159c030842900ca022c0488061073e1b4c1a3808702d20f0c00c843d17f605345718b07140e2f742758f6b080a017c58990270fd62bdc8a981371a6a3e6c03c8cff052a0f1a048cc150117159400c40878776) (q (ReplayFast.packedGroup 6 0xa24373812b0d21011e008822e804704d4117803d0022008a01ec5b50205008e09a85b5003e1abc491865d0cb640ec6cc84ad03ea080c117826904ea008c0c781171822076c1a288d1072a190c1da861905221e5407282a1040e13a42d24023845e09a435781351b3211bc256801f06ea008c14286e70df60c4c63d40239dd21e4487083750d5e009c2b586e7072a008a013c0c50a8e06640a6401f80c20074013803d0d5e04d40fa801f1246366432d82d2803f009c01e822f026a0ae4153801d031e080c25685670d5e007c2b28061008e0e5412981cf028606742cb824b0456014413482ed1dd2332c3c8819521c20774062813109222c52028c6af04a608ac00e80610cc6347c1fe8b150262014417c91c100ee062a028c6af04ba1b9a023c5670d5e018419289d70f521eb43d390d70fea1eec77483c7079209a4191820705f202bc0a18d1f0cc604c409e80c5049611bc3bc8f2120d211840c5403d804e073c31e812f0b6a007c00e856700c212b4117819b028607d40c782fd07360d2415389d70dba1eb432287f502a218ca013c567028615942b38061039e313c00f819d0d963cda00fc56500c2007c013819a803f073c2b586af0dc600f409a80cb047e0db4258801e807b15ac2b386af0dce0e5462780610d961b4441287c10fca011c028803d049601548838b9a80ab092c43684ac80a3159c03080310285011e2b2819c807b007435780df0dc61b9c82a86fb01a603848348b870446276c7528b43213e10b4219850d02963c7c015866704e63442018c4531f95006e00d80dc803b0374007822f00c21b2c005801b823e12b2009c2250971002e0078128800b0184007822f0d96159c6278565000a006c00586d10f360144007803108de1a3431c828d012e1abc347829f069e0d1411f836d188a3e0430c821b00d640d2005c00f0aca00c4237868d0c72002c00785650062000c357896f07120d4402880128037015400e800b001e15940188aeb093a001423785670d96313c368879b008e0e341ca8779084a3bd4073819d003615c409481fd03ea050c25681cf10d63df4792803d026e09b41938470808f003c2b38c4f0aca011c02a86af00620b0c62386cb105e1fd40ca84fd0a890156002846f001e15946cc8030803b003c2b282c1067a2bac24e86af001e0eb43849053218a2524129878b03a203d4291818b02bd004e622836f1a8218640ee814b00a9001600e800f0ace011c36580510aca313c018861b0da220bc3cd87f50a920654009838f072230c41a2868d000a18d432d8615095a0fac81a40558586025c45e912f1a3d00762b38c4f008e00742b586af1a76159c00780470d96313c41787f50a9206541c68395003a15ac35790530d9604a40fa8c4f0fae1eec86e80dc80a3003c2b2803120760b0411380550e2a07e2023c4f90285009e2b7819c801f01842b38565001e12b40178135004e011c2018697025e08fc1128050808f1ac411f8225049e01ea013c08d143e1594046823100ae08fc007802f025e011c1fe8026808f08c4275812f039e050c23b8453205e011c5c28296811b015c201823e80f713ac11885d70c320b5482e4057805e003c2eb82250aca12b434b812f026a01460e7819b08ee097c0928fe6808f11dc272902f052e13240614027839e11dc24f87d521c2066c0ce8d710285003e01380610d5e003c829402786da011c030800f004e12b434b802f025e014406880e1158e0bc417c82a70162015c11f8d6d039d017e275805e80af1ab46d28661233e3e5c2b3875a80a3011c028805705f10146030800f008e01440178297004e159405880af09e203940d383b5118a0734205805f84620b647fd4057808e01840078051130a0aec0178027095a04bc09a832300ae017c1ca838d0dce06a434286ad011d017e3648f2503e9015e15d804700c2003c013868d06a20e0c83f808e80a3159406782c107660bc428283150d121baa023c4ad005e04bc09a82690d9220e2013c095019203544408f550681003e2b3856b095a1a5c017812f039e33cc0a140078aca0b7c0038099001e02348bf8047226a16d42ce80571112009c03d8052808f023425686970aca003c8bf827504e60b7c27484d30132001c16d812f026a024402385630bfe050c64c84f900be167402881b10d0a17341fe85150fce1f943ec849f03250146003800f05be13a404880470bfe02341398275193215948bf805f013208fc2b1814309f2354c09785a9026a12b434b86cb05b616740d88221044a048c02882e1016a07ec6d8835d1c49017e02f8351017d02460038099052e1594007808d22fe09d416f84e905b6172c22b85630b46167404880bf0d120484479809520a6067c17040bf893a058405f82e90e5d0246007859d0b46158c16f808d0c0e02640038565036a155408e80fe811b0b7c00784e9000e15942ce808d0baa174c22b8e70811b0234551841308ba102c0ea8b7517660be46ae88bd04e223fc0d688c4811b198c22e8d1e801f026400382df0aca003c2b1809101c60bc4153808d0442035c68f87790816185206bc0990aca0b6c09a823f025e16a43658221044a035c31481e1102222aa071c091001e2a8c2b18099000e159416d88ff01c6188c4db80d7039d038e00780910132001c16f85b51a3e009c2c2890522b1035e0978297044a) (ReplayFast.packedGroup 6 0x116c4324007982e0372000c1cf033a026425681fd000a0b6c2b28007037e005c000812e803f114c6b9401785b602641ba86ad0cae2cec22685bb072a0c9415382d30c7500160028017031d0016002818f002204bc00e800f095a1b240274005803e1b2c0c78011003a001425682d10d2e1b443e081bf03ea01d40a1401f831e44d42da8022803b080c09a822f0b6a007400f818f004701346d98423035e0d3c14881fe803f007411784ad00c201e40df80270285007609a85b5045e12b41018011028613e400e87990fd2007c007886d0496008c09881470a2a0ff42e9837d1739008e00f822f003a00440a184ad004604d4001800f031e0d2486b81a1032a080c0ee80af02a9007e00e87910022050c27c822f026a12b40df817b031e0b44011401d8022050c357822f026a12b400e8565037e01ec0cb818e803b007400882a0803b12b400e818f06920d541348135045e080c07c801e806b16d402680351b65009e0dd83490d9a143c7d489030d5e1e4409a845521c245a401385b506ea0a0c7878e6704a214bc299825917263c7a02ac2b705e1013e12182fe806b0a444684017803a12b40088235028604a40df801703ea21ac3cc874f006a06740a481ce806b04a402a823305fd005e00884ad046a21ac86b822f0d2e0bfc12286c7033609443ed4013868e1a8c7464011806a01ac027856309d608c400980170fba01e420a840d0022198c2e7805f025e0a5432c904d0e0211dc10f4011811e022402780170fba103420a80790ace004c03580350ac608c42758077059e0044139806d02ca058c882808d11d23b6482d853f209901b60b4818d1d260db40458f9d00da107c86a818a80db0f0c6cf809100da3ca2048c3cf06be40a203bc08f0112013c3ee841500f2159c009806b006a158c11884eb0cd2367c102827700ee06dc0df81c11db1023e0478013006a01ac16a823f188a1802047c5ff009e005c3ee840d00f2158c01a806b0a0600445ce82d502c608fc3589165087214cc14d80cd03ee2d7a044c04f00d600d42b1823109d6390202fc017002600d42e7865918a1005e035836f00d600d42b1805e8027013c00985cb0fb9004e0358035002e004c6d4401780d6073a009c5c5011e0224009806b006a01e42b18203033a12b400b81290022066c30c88570d6225540c74017846213ac05180171ab1023e0358567037d004e03580351b5201ac2b38503082a19a488581d5223e00445ba84ad07b20a9c34b91290706146c7998012811301ac01a804f0ace158c11884eb01121f740df8af500d6013c2b1803509d608c4047856701121f742e280910126025411f86b112aa02d40c6409580d600d43b4409380d60db2048c04f00d6158c01a823109d60db46bf8ec703823862047c567012a024c10681e9149d023629590ad053502261b8824103963c0a02fc4eb0462400a009c1350025013e01a85670a3a022402785d3039a1a3434285b90b66017c159893b0135017e646849d0741013e044856718ce013c08e851d00f2158c01a806b0bfa25742758165013a44143e3852900bd022628e803500d630fc2e985cd011a022430c85030d6218045de825a811b01ac01a8c3f0a3a17342e985630a06004430c86b122ca09842998bbd12a210e406980f0811300d461f856700f214742e9882100ef00941a790c904ae29d4882403580d61ffc0988079095a1a5c43586cb00d600d411790aa80d7030433985030ace1bfc3558079199a4294365817d00d6105420685c50b961474055816302ca441403b80b901122c640c4808d04ca47b44828fb0811b408406e8a43023e2932044c02b031222c203bcaa3117600aa035c6ff0d5633340be80790d96158c27585030ace05a403787dd026205e42998535187e15ac25a84cb030630ac42785d30d220dd41349121068a2bbc008829b019a485403b803f210a01ac4cb8cf080ef1b2c03b8b4d16aa022423b88c31b2604647684089948e2c8c8b78b3680ef0d643cc8801210a40f40358997089e22dc5f3406b972a18f45d640558d960262023c203059e002c0c784ad06921abc153801f02aa03bc097831b13960954024804680a3063c25683490d2e04d409782030ace2c2403081430d5e13e4454823f1c66272c024c6e30cbe245a009c23f002604ba023c5a9047d00f600f8243095a008c01e8211025d009e8af80cb084611bc2b58285004e03140c0403d83ea12b400f8047007a1a5c01181bf00a201e4365883904d2347c57383fd046201241ca80550426135c87c405583460722024c01f117e068c0244051803e00f438c85b50d5e0ad402a403d8046007c02886cd06922b9401e82a706f206fc4818143033201e2028c0470b6a44d400f8011054201440d7827b1b660a445ce4051803e011c00882a10d5e16d40bb8b7b00a2084c14182511e1e1b8c3738019068a0e5431891bd0079011e25680470ac61abc04c802300d61b2c627801f0da21e6c03b807b02ee04fc0c0407b8b6a045c163827a80ef313c36588250fca1b443cd85b5210a0d6c1a28269022e347c044818080d712b42da801f0ac61abc15a871900ab073c0df823523c604a2023c4ad0132158c00f80568047007c1178135095a008c15382bf031e011c02a809900af06fc0cb814280ab1abc25682a100aa0e5412886e680ab090c192405194a2)))) (q (q (ReplayFast.packedGroup 6 0x71c63740979cfe362c8168fcf095638b401b81c302d6029202ec05d00eb004403e8f190176304c789405d804a004400a8007006a0e54066807d00520084468805f0092055c027810701fa025c05d810901aa034c03a805c812f363c71a8fd303860f14050405f8002375405c40498052008400a805e806b013c008800701fa041c03e80cd019e00a400a8097006a012405e80e5069a17d4891816902fe036c07580f300bb03246d78d271d06017473640c980b20d7c7bb8dff1ac603247c840f39cb60d7c77640eb800e0054891816901fa042403e80e7049239040758e591dd6354478b81ef022a0c2c01b81d9059a03ca075c00701fa04246ce805b800e04247208015224605a401b81c303ca001c08381090492016c6098e91060a0454079873305961d5c25d8fcc80b7016c74840db800e00d40278029019e03941a680cd012e00440848c13008500d602780910069034e8198e2d205a3f3c7898d8b00bb0174064c4ab038603da021d01b204e02ec80a4035800e0054891801902fe013c05780250022010c06680cf012e03f403e80d10052008421d866b0e022dac2b28c131baa02642e981890c2a095c06980350c4a2a3205ec0bd009102760128021002a07cc1618634800f009401080150e02036c2e9801b01b60344014843b013a00140648001018200a400a8021000e095c01280cd1e5e0e4a06dc04f0b9603ac00d80cf0516036a075c04f000e0344014801b0876043c080809d0b963dc404740d98052005401088d1019a033c01280b901b2441416182c8800f001c00080c989d60322071cb7b169a2c5460140c9803600a4068843b013a030e0088c12800f00440688029003610ec08280cd019e025c0688029003610ec08780eb1826001c07180c30192040c2298fcf065603e2082cc13013902d65e28c2e80fb013c068802900fa024421d407d809e01f404880b5021a041404e85cb015a2dac01281050216033c1458133038901f604880cf021a041404e85cb021608dc145807c816b02d4048810d020a0344014843b013a02d42e5810b01c2036a08cc09d0b96013a025c019030a0232000c04b0001045e2838000802f005c08d4103802e23da07fc0170412000207dc127000103e600b817081eb005c17740f1802e0b9a077c0170ec103ae503800081cb005c535800081c7005c55040e194e2000206fc0171985036600b83be81af325c00040d5802e0a02069c01714a5032e00b90548193005c56840c7802e1372061c01716c5030600b8af6817f253c00040b9802e1f2a05ace7d000102c600b8c5c815f1af400040ad8d560002055c0171735028e00b8b948143005c531409b802e0ee204bc017076d025600b8bac8127005c5d540918c220002047c0170679023600b836a8117185c00040898d860002042c01715c101ee00b8ba480f3005c5d84077802e2d9203ac001005a033c308828a80df000401680d10c221c32036c9d9000101ae00e8a7880bf204c0b64055832a015202bc01706d6006202ac9770355014627a859a809f4294000404d802e2c92024d0950001011e46882bb071500f6229821521a643ec76a4035800216d433987790c3a227c4d788948047000400b86a70141007600b800101ba1aac5cd8b3f003a303c0258c030426083c57f8023072a0e5c37386e5129e2dc42b58145004e09a47be879910023cea013c001062e188c02a8dcc8047005c0008b9b068e0f243ca87bd04d21e8418b8263180d007600b834717360e7c00e89951fe20a3c5d3401d802e2e6c1a3839f15c62bfc36986450036301c343827d171e248c029801314de1e7c1538b71037a463a00dc673000100666668000802f01bc000400f842a2c32005c13d018e05ca003d01520360af467740058aca13aa000c011000e0b3c0a18695000a00040cd86c7001e002c2b2818f033a2534030400f895a00140274007800a00040cd86c7003604a2002c22f000a073c0a1800708a612b41a38f6d00c206fa003c01d03361a8c0028099033a04d430d820301ba001c2098035031e0e94007919f047e12b413e82d700c2090a007c3a506961a8c1678269095a0d543c8906b0f3a45a48be86d904c609e2003c135003a347c4658269047e014c256818f06920d548488c08800b12b4002818f039e00740cd8143026a015c2b2819d0ade001c1d28946800f0ff42488d1f018a09a45984005828613e40e78135003a003c0ed8009037e184c22c84ac8007066406c4001802e00140038203095a0004001815506720f641ca801919da0cd45844019800e00440a184ad000a009c0df4001800a12b41a4801102860dd400386af002e000406e8019049604f443e828304a2018472a86e7037e054c1e8836f01590066003800506ea005c01180cf01a20ce41588395003204e402840198022050c25686af000216440028375037e0a8406c828304a2065407580188047005c00284ad0022050c10186af0002164401181bf05423ea412887910dce01243ce839504c608fa011c007002e00141ba801d008e0142003c4ad000a1b34008801d189e209486b80070251005e2568005003a1b3434b86d10f8221148b481f5002e04a400284ad069200743668a2311cd005e00284ad06920074366824711cd0006008803d033a02141ca81cf013212b400282db0002159409481bf0f66) (ReplayFast.packedGroup 6 0x28407c812c801300140008078800b037402786070002009400280a08003003c06e800900362a4c00080110bae015c012800301ba002400d800f1526038413e8347009e0114303806d02d20b3c34b88ad00d62a1c62d80130c3616d407f82b50c8a37fc0a08137001a213c6d98258801b316c7c88063001a13dc27c8014801b1a940ef85ad001a07c43cf87e30fae144422986f88027004403588ad009e181c34b8a8d002616a413e86a5068e1a5c32286490c9602a41ca826305ae3a343cf8141026e08641058793104e06e47be84fb04d6074a009d197101240f43eb400f8006037400d806d0bae02dc13e856509d6003c05a8f9a801f004400180610aca004c60184f9001e00941a38697002e00bc0c88c28802f004400780dd00da015c13e85650026300c229806109f2009400486cb131e1a941a381690d2e2dec0718397084246ec6da8141026e3a3419781eb0f3e087441387570b5616b40d24013801e000c06e85d7016e01b413e85650aad003e00880250006037402b85d7016e01b413e856500c213ac1a3804f008a05a45eb83db1f3604c40a08137001e0ab405d8cd11f22010402c8037004203ec5158182801f09f435284f90d96144440d87e10b5616b43ce81f08013009406e80030022003c02780450c0e06ec00e813f0bae1a9413e885314de0b5c3c8802b001230f46be85a906cd003e0278607000b00440dd801d027e1a9413e885305ae1e5c3cc8395101a1fa405486450bca19f4289400381ba000c00280a1001e013c3038bf1004900160368011004a000c007826f003a04fc1ad87910f3a013c0228013000a098c1ca86e707b60942009c26f027e0d6c3cb880d009e181c3508013068e09f483c8dab0bd219f415e813a801f02140018a4300220094001804300da003c586803d15e5003e0008025009e181c2eb80170065000e06e85d7004a013c303800301c2003c13786a504fa40c43cb87910ee220343ce806d0546098c1ca8f350152172c3228f8b057a17a2007c5d70006038400080dd04fa01b400785528007000c06e8025000b013c30385d70065000e06e8025006a004c13e86a10da6175c027806d011e181c01c826f206200ac3cb80810ee2203460e82a30bd2001400182af0f6900e60128013068e09f48418084806b004c1a3827d2106098c3cf879320620212012c0dd004a013c0488b50804b01b41558025169a0004026801716b9009603680250bae16445ae807301c200fc2a94025809a006e03682ab002f004c13e839f1dc22e9c42c867f1005001e008806a8007000c02380568007012c027800301be022c0488007063a03d400b801323fe037400d828f1f45006e07a801723fe004c7b3400381ea000c07a804f00ce03743038025073e021413790310f2e1dc4151827d0036024a001c0110076037401a80f100923c347118e7903c601b402080071b0e3d5c16e81c30072029c521807f12c2000c0ee805515b500d65a58f0c806701e461c8bf1163900ae07c839f16ad002e0088739001601441a18bd6805300ac03d402592c20132009c02500260132012c0130c8e175c1cf8025059e2d54036803501ba01cc04782d5078e08b43de82690ede3764152806715bd009600986470c8a03741cf8b55124616d456a82a7084e2c7c0748f4b1d41004e0128013059e191c2eb8645012a248c3bc82a7051a11bc04387970f221dc4870879d22d23a8403b809d0052181c04580dd00ae023c008884f016609f413782a304c602ac0ad80670daa031456f82931042044408c4029804a191c04a86450026248c15380870f2245a47508077013a16d416784ed0cc500961cf8013068e020a009c3470c8e194432985d70c8a037413e805702d200941cf8069171e004c3cf87a103ce1e4c3d387bd1efa0f1c134826b00660a74197832300d20e7c00981e714de15ac02b816900520044471809f00e2290a014c05b06ea09ec04089ab05e20be40dc91450f6201741c3811300523aea02eccc900523e1a02dc6d30136016c4d58b8114323a8202dc0570b6a37643318d1f1992022c50880490a6100962eb86d3012a02144918053054e03e403b89d71e96098a00cc02500310086010801880b324fc00c4047830e0062022c0af0031010e00e8a3c807702ac01a8afe806f045c063402d803203341119069005a03ba001c035006e2c341cd8565148600d4008809900062bfa01bc035006e290c7dc8011013d00de0328068806b0cac06e400f801e2bca015c2150145005e00b80dc800f47ac2039121040a0114003802a8053022c0204025809e0086010806f143a39aa010c021003602bc046817f1fd2128c73285d28043006c8f58f4701a205fc02785c71fd214c406b843a802b09442974007800e042403e80211e4e001c0848011006a010c0108e41004a00dc00a912302d2033c066807d00b20dd4073824900b6070c81391b71d2203b47dd825701623d8c76b871703ad00960038109004203f46ce4021819a001c02c803b019a00d40128029002a0084468805f009e034421d834d04fe17bc91f82830182011c06c4059804a059c024c0ad02fe0222021c025019a001c01480150042234402f8157017a0304024403b80ba01d40038109002a03f408380e70492030c02180c1017a448c04b816901763a0c6c78e3500b200ec24b811510c2)) (q (ReplayFast.packedGroup 3 0x2c440018005008a21ac4298131151613ac5f4806108a6085401881ed2066379c2b5802d005e032a004c001009e02440044007800a013c0488045004a037400083950dce15ac049839716fe001c004c7991002165410a8be8800f013c04880bf015201147be903104d22c440118026800b013c0488001000a309c02780910002024c0278091004a037400080690ade01840038a8b150a309a002c04f0122000461c40038022301a000c003000a000406e85d700da02dc13e85650052154a002c0dd00060094000800500121b1c02780450c0e09f42eb800d00a6004405580a1012a214c2d4814e801b004413e86a50156) (q (ReplayFast.packedGroup 2 0x24400280030aca2a2c09f88530f321fa404c801f17d1001602780910002309c002804f0122009406e80010126000c514813d042e002a002c04f012200046138007009e024400280e101ba0004049800d0f2600243dd856b078e0f24191859309d600643da400d8002013c0488025068e001c06e809315c6) (ReplayFast.packedGroup 0 0x1b40128001009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32571 : (runProg 6 (evenMask 217) (s32571,get4 s32571 0) p32571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h44 h56 h64 h84 h90 h91 h102 h107 h108 h110 h114 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s32571 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R Z7757 u28 28),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R (R Z4835 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1714,Z5770,Z1714,Z1714⟩,⟨Z2663,Z7105,Z2663,Z2663⟩⟩,⟨⟨Z189,Z4020,Z189,Z189⟩,⟨(R u27 Z935 27),Z5034,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1919 u102 102),Z6720,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2947 57),Z7273,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4283 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),Z5275,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),(R (R Z6879 u44 44) u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3337,(R Z7447 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z583,(R (R Z4639 u56 56) u120 120),Z583,Z583⟩,⟨(R Z1472 u30 30),(R (R Z5581 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2433 107),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3530,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,Z7784,(R u65 Z29 65)⟩,⟨Z783,Z4881,Z783,Z783⟩,⟨Z1777,(R (R Z5835 u56 56) u120 120),Z1777,Z1777⟩,⟨Z2729,Z7139,Z2729,Z2729⟩⟩,⟨⟨Z265,Z4083,Z265,Z265⟩,⟨(R Z992 u28 28),(R Z5102 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1948 u46 46),Z6747,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3029 57),(R Z7297 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4396,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R Z5338 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2226 107),Z6909,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3385,Z7476,Z3385,Z3385⟩⟩,⟨⟨Z620,(R (R Z4699 u56 56) u120 120),Z620,Z620⟩,⟨(R u27 Z1564 27),(R (R Z5629 u56 56) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2489,Z7036,Z2489,Z2489⟩,⟨Z3575,(R (R Z7628 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,Z7825,(R u65 Z62 65)⟩,⟨Z807,Z4933,Z807,Z807⟩,⟨Z1822,(R (R Z5872 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u62 Z2792 62),(R (R Z7163 u44 44) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4147 u84 84) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1064,Z1064⟩,⟨(R u71 Z2012 71),Z6800,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7347,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z460,Z4467,Z460,Z460⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5380 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2313,Z6932,Z2313,Z2313⟩,⟨Z3445,Z7515,Z3445,Z3445⟩⟩,⟨⟨Z657,(R (R Z4728 u56 56) u120 120),Z657,Z657⟩,⟨(R Z1605 u91 91),Z5685,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2550 121),Z7062,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3619,(R Z7692 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3895,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z853 65),Z4987,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1860,(R Z6545 u28 28),Z1860,Z1860⟩,⟨Z2869,Z7209,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z331 71),Z4224,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1092,(R (R Z5244 u56 56) u120 120),Z1092,Z1092⟩,⟨Z2048,(R Z6840 u28 28),Z2048,Z2048⟩,⟨Z3257,Z7404,Z3257,Z3257⟩⟩,⟨⟨(R Z515 u43 43),(R Z4540 u102 102),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u27 Z1360 27),(R Z5510 u102 102),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6966,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3495,(R (R Z7553 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5734 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,Z7080,Z2626,Z2626⟩,⟨Z3707,(R Z7735 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R Z7762 u28 28),(R u1 Z13 1)⟩,⟨Z761,(R Z4854 u102 102),Z761,Z761⟩,⟨Z1740,(R (R Z5783 u56 56) u120 120),Z1740,Z1740⟩,⟨Z2674,Z7112,Z2674,Z2674⟩⟩,⟨⟨Z194,Z4042,Z194,Z194⟩,⟨(R (R Z967 u84 84) u91 91),Z5040,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1923,Z6732,Z1923,Z1923⟩,⟨(R u121 Z2957 121),(R (R Z7279 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z5290,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6888,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3352,Z7455,Z3352,Z3352⟩⟩,⟨⟨Z593,Z4644,Z593,Z593⟩,⟨Z1490,Z5594,Z1490,Z1490⟩,⟨(R u107 Z2440 107),Z7010,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3545,Z7605,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3837,Z7789,(R u65 Z33 65)⟩,⟨Z794,(R (R Z4895 u56 56) u120 120),Z794,Z794⟩,⟨(R Z1791 u43 43),(R (R Z5847 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2741,Z7146,Z2741,Z2741⟩⟩,⟨⟨Z270,Z4104,Z270,Z270⟩,⟨Z1032,(R Z5123 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1981 7),Z6764,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z7301,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4414,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1187,(R Z5356 u90 90),Z1187,Z1187⟩,⟨(R u107 Z2233 107),Z6918,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3412,Z7481,Z3412,Z3412⟩⟩,⟨⟨Z631,Z4708,Z631,Z631⟩,⟨Z1581,Z5637,Z1581,Z1581⟩,⟨(R u57 Z2518 57),Z7041,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z7637,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,Z7832,(R u65 Z66 65)⟩,⟨Z811,(R Z4947 u90 90),Z811,Z811⟩,⟨Z1831,Z6051,Z1831,Z1831⟩,⟨Z2837,(R (R Z7169 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z318 71),(R Z4152 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1073,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1073,Z1073⟩,⟨(R u71 Z2019 71),Z6809,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z470,(R (R Z4502 u56 56) u120 120),Z470,Z470⟩,⟨(R u57 Z1242 57),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),Z6937,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3452,(R Z7522 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4734,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5702 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u114 Z2596 114),Z7067,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3644,(R Z7696 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z155,(R Z3978 u84 84),Z155,Z155⟩,⟨Z864,(R Z4991 u102 102),Z864,Z864⟩,⟨(R Z1868 u108 108),Z6579,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2875 u120 120),Z7232,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4246,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R (R Z5255 u56 56) u120 120),Z1103,Z1103⟩,⟨Z2074,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2074,Z2074⟩,⟨(R (R Z3261 u125 125) u128 128),Z7417,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z546,(R Z4546 u102 102),Z546,Z546⟩,⟨Z1439,(R (R Z5529 u56 56) u120 120),Z1439,Z1439⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6973,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨Z3503,Z7567,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),Z4776,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2638,Z7086,Z2638,Z2638⟩,⟨Z3713,(R Z7741 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R Z7768 u28 28),(R u65 Z20 65)⟩,⟨Z772,Z4863,Z772,Z772⟩,⟨Z1753,Z5788,Z1753,Z1753⟩,⟨(R u114 Z2694 114),(R (R Z7124 u44 44) u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4051 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z973,(R (R Z5054 u56 56) u120 120),Z973,Z973⟩,⟨Z1930,Z6737,Z1930,Z1930⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7283 u44 44) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z386,(R Z4308 u90 90),Z386,Z386⟩,⟨(R u71 Z1161 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6893,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3372,Z7462,Z3372,Z3372⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4662 u56 56) u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5603 u102 102),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2454,Z7020,Z2454,Z2454⟩,⟨Z3563,(R (R Z7614 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R (R Z7804 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z798,(R (R Z4902 u56 56) u120 120),Z798,Z798⟩,⟨(R u107 Z1796 107),Z5852,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2761,Z7152,Z2761,Z2761⟩⟩,⟨⟨Z290,(R (R Z4112 u56 56) u120 120),Z290,Z290⟩,⟨Z1046,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z1046,Z1046⟩,⟨(R u7 Z1990 7),Z6773,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7308,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z440,Z4439,Z440,Z440⟩,⟨Z1203,(R (R Z5369 u90 90) u102 102),Z1203,Z1203⟩,⟨(R (R u107 Z2237 107) u108 108),Z6923,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3424,(R Z7491 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z646,Z4716,Z646,Z646⟩,⟨Z1589,(R (R Z5651 u56 56) u120 120),Z1589,Z1589⟩,⟨(R u57 Z2525 57),Z7052,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3608,(R Z7646 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R (R Z7838 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u1 Z825 1),(R Z4951 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1845,Z6269,Z1845,Z1845⟩,⟨Z2842,Z7176,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R Z5198 u90 90),Z1077,Z1077⟩,⟨Z2024,(R (R Z6814 u44 44) u108 108),Z2024,Z2024⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7383,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),Z4506,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u121 Z1280 121),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2328 110),Z6941,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3458,(R Z7528 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z4748 u56 56) u120 120),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1640,Z5707,Z1640,Z1640⟩,⟨(R (R u114 Z2610 114) u122 122),Z7071,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3656,Z7713,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z162,(R Z3988 u90 90),Z162,Z162⟩,⟨(R Z887 u50 50),(R (R (R Z5009 u56 56) u102 102) u120 120),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1873,(R (R Z6675 u44 44) u108 108),Z1873,Z1873⟩,⟨(R u57 Z2936 57),(R Z7252 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4263 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5264 u102 102),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z6859 u44 44) u108 108),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z3319,Z7427,Z3319,Z3319⟩⟩,⟨⟨Z557,Z4574,Z557,Z557⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5548 u56 56) u120 120),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2405,(R Z6982 u28 28),Z2405,Z2405⟩,⟨Z3512,Z7581,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R Z4794 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5749 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2644,Z7094,Z2644,Z2644⟩,⟨Z3737,(R Z7748 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,Z7777,(R u65 Z25 65)⟩,⟨Z778,Z4867,Z778,Z778⟩,⟨Z1765,(R (R Z5829 u56 56) u120 120),Z1765,Z1765⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7132 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z980,(R Z5071 u84 84),Z980,Z980⟩,⟨Z1940,Z6742,Z1940,Z1940⟩,⟨Z3018,Z7292,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4382,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5309,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u110 Z2167 110),(R (R Z6897 u44 44) u108 108),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3378,(R (R Z7470 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z609,Z4668,Z609,Z609⟩,⟨Z1555,Z5613,Z1555,Z1555⟩,⟨(R (R Z2478 u46 46) u64 64),Z7025,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3569,Z7622,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R (R Z7819 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z803,(R Z4919 u84 84),Z803,Z803⟩,⟨(R u107 Z1808 107),(R (R Z5867 u56 56) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7159 u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z298 u102 102),Z4119,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1053,(R Z5155 u84 84),Z1053,Z1053⟩,⟨(R u7 Z1996 7),(R (R Z6789 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7326,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4459 u56 56) u120 120),Z452,Z452⟩,⟨Z1222,(R Z5375 u90 90),Z1222,Z1222⟩,⟨(R u107 Z2241 107),Z6927,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3433,Z7503,Z3433,Z3433⟩⟩,⟨⟨Z651,(R (R Z4723 u56 56) u120 120),Z651,Z651⟩,⟨(R Z1601 u91 91),(R (R Z5669 u56 56) u120 120),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7058 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3614,(R (R Z7674 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R (R Z7844 u44 44) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z845 65),(R (R Z4976 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,Z6431,Z1851,Z1851⟩,⟨Z2864,Z7197,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z327 71),(R Z4184 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1083,Z5231,Z1083,Z1083⟩,⟨Z2035,(R Z6829 u28 28),Z2035,Z2035⟩,⟨(R Z3233 u64 64),Z7390,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z492 u90 90),(R Z4516 u102 102),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1312 u28 28),(R Z5414 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2339,Z6954,Z2339,Z2339⟩,⟨Z3472,Z7540,Z3472,Z3472⟩⟩,⟨⟨(R u110 Z693 110),(R Z4754 u84 84),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5715 u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2617,Z7075,Z2617,Z2617⟩,⟨Z3675,(R (R Z7723 u44 44) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z166,(R Z4008 u102 102),Z166,Z166⟩,⟨(R u27 Z919 27),(R (R Z5018 u56 56) u120 120),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1893,Z6715,Z1893,Z1893⟩,⟨(R u57 Z2943 57),(R (R Z7261 u44 44) u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4274 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5269,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R (R Z6870 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,(R (R Z7440 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z575,Z4586,Z575,Z575⟩,⟨Z1464,(R (R Z5563 u56 56) u120 120),Z1464,Z1464⟩,⟨(R Z2427 u43 43),(R Z6992 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3522,(R Z7588 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z742 71),(R Z4798 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5764,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z7100,Z2658,Z2658⟩,⟨Z3753,(R Z7753 u28 28),Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z4836,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1717,(R (R Z5771 u56 56) u120 120),Z1717,Z1717⟩,⟨Z2664,Z7106,Z2664,Z2664⟩⟩,⟨⟨(R Z190 u84 84),Z4022,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z940,Z5037,Z940,Z940⟩,⟨(R Z1920 u102 102),Z6725,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z2948 57),(R (R Z7274 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4284 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),Z5276,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6880 u44 44) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3339,(R Z7448 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z584,Z4641,Z584,Z584⟩,⟨Z1484,(R (R Z5584 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2435,(R Z6999 u28 28),Z2435,Z2435⟩,⟨Z3531,(R Z7595 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7785,(R u65 Z30 65)⟩,⟨Z785,Z4885,Z785,Z785⟩,⟨(R Z1787 u43 43),(R (R Z5836 u56 56) u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2731,(R (R Z7141 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z267,Z4084,Z267,Z267⟩,⟨(R Z994 u28 28),(R Z5111 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1949 u46 46),Z6752,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7298,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4402,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R (R Z5341 u90 90) u102 102),Z1182,Z1182⟩,⟨(R u107 Z2228 107),Z6911,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3386,Z7477,Z3386,Z3386⟩⟩,⟨⟨Z621,(R (R Z4700 u56 56) u120 120),Z621,Z621⟩,⟨(R u27 Z1565 27),Z5634,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u110 Z2495 110),Z7037,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3579,(R (R Z7629 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,Z7826,(R u65 Z63 65)⟩,⟨Z808,(R (R Z4934 u56 56) u120 120),Z808,Z808⟩,⟨Z1824,Z5955,Z1824,Z1824⟩,⟨(R (R Z2795 u50 50) u56 56),Z7166,(R (R Z2795 u50 50) u56 56),(R (R Z2795 u50 50) u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4148 u84 84) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1067,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1067,Z1067⟩,⟨(R u71 Z2013 71),(R (R Z6802 u44 44) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7353 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z461,Z4468,Z461,Z461⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5381 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2316 u46 46),Z6933,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3446,Z7516,Z3446,Z3446⟩⟩,⟨⟨Z663,Z4730,Z663,Z663⟩,⟨Z1606,(R (R Z5690 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u121 Z2551 121),Z7063,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3931 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z854 65),(R (R Z4988 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1863,(R Z6547 u28 28),Z1863,Z1863⟩,⟨(R Z2872 u120 120),(R (R Z7223 u44 44) u108 108),(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4241 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1097 u30 30),Z5246,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2052,(R Z6841 u28 28),Z2052,Z2052⟩,⟨(R (R Z3258 u125 125) u128 128),Z7405,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z4542 u56 56) u102 102) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R u27 Z1363 27) u28 28),Z5511,(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R (R Z6967 u44 44) u108 108),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3498,(R (R Z7557 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R Z4768 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,Z7082,Z2632,Z2632⟩,⟨Z3708,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R (R (R Z7764 u28 28) u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z768,(R Z4855 u102 102),Z768,Z768⟩,⟨(R u114 Z1741 114),Z5784,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2675,(R (R Z7114 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4046,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5048 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1925,Z6733,Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z7280,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),Z5294,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6889,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3353,Z7456,Z3353,Z3353⟩⟩,⟨⟨(R Z594 u108 108),Z4647,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5595 u56 56) u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 Z2444 107),(R (R Z7012 u44 44) u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3546,(R (R Z7608 u44 44) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3839,(R (R Z7793 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z795,(R (R Z4898 u56 56) u120 120),Z795,Z795⟩,⟨Z1792,Z5848,Z1792,Z1792⟩,⟨Z2744,Z7147,Z2744,Z2744⟩⟩,⟨⟨Z271,Z4108,Z271,Z271⟩,⟨Z1038,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z6765,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7302,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4419,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1193,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1193,Z1193⟩,⟨(R u107 Z2234 107),Z6919,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3413,(R (R Z7484 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z635,(R (R Z4709 u56 56) u120 120),Z635,Z635⟩,⟨Z1582,(R (R Z5644 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u57 Z2521 57),Z7044,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3594,(R (R Z7639 u44 44) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R (R Z7833 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u1 Z814 1),(R Z4948 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,Z6083,Z1837,Z1837⟩,⟨Z2838,Z7170,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z319 71),(R Z4160 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1074,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1074,Z1074⟩,⟨(R u71 Z2021 71),Z6811,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7360 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z477,(R (R Z4503 u56 56) u120 120),Z477,Z477⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5395 u90 90),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u110 Z2323 110),Z6938,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3454,(R Z7525 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4739,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5703,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u114 Z2602 114),Z7068,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3645,Z7705,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z157,(R Z3980 u84 84),Z157,Z157⟩,⟨Z866,Z4992,Z866,Z866⟩,⟨(R Z1869 u108 108),Z6583,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2876 u120 120),(R (R Z7234 u44 44) u108 108),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,Z5256,Z1105,Z1105⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z6846 u28 28),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R Z3263 u125 125),Z7418,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z547,(R Z4548 u102 102),Z547,Z547⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z5531,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2401,Z6976,Z2401,Z2401⟩,⟨Z3505,Z7569,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),Z4780,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5745 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z7089,Z2639,Z2639⟩,⟨Z3715,(R Z7742 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,Z7770,(R u65 Z21 65)⟩,⟨Z774,Z4864,Z774,Z774⟩,⟨(R u114 Z1754 114),Z5819,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u114 Z2695 114),Z7126,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4052 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z974,(R (R Z5055 u56 56) u120 120),Z974,Z974⟩,⟨Z1931,Z6739,Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7285,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R Z4310 u90 90),Z387,Z387⟩,⟨(R u71 Z1163 71),Z5305,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6894,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3373,(R (R Z7464 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4663 u56 56) u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1499 u125 125),(R Z5604 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2463,Z7022,Z2463,Z2463⟩,⟨Z3564,Z7616,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R (R Z7808 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z800,(R Z4914 u84 84),Z800,Z800⟩,⟨(R u107 Z1799 107),(R (R Z5863 u56 56) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7153,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z294,Z4114,Z294,Z294⟩,⟨Z1047,(R (R Z5146 u84 84) u102 102),Z1047,Z1047⟩,⟨(R u7 Z1992 7),(R (R Z6775 u44 44) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z7309,Z3071,Z3071⟩⟩,⟨⟨Z441,Z4440,Z441,Z441⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6924,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3425,Z7494,Z3425,Z3425⟩⟩,⟨⟨Z647,Z4720,Z647,Z647⟩,⟨Z1594,Z5652,Z1594,Z1594⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7054,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3610,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R (R Z7839 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u1 Z827 1),Z4966,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1847,Z6271,Z1847,Z1847⟩,⟨Z2843,Z7182,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R Z5204 u90 90),Z1079,Z1079⟩,⟨Z2030,Z6818,Z2030,Z2030⟩,⟨Z3211,(R (R Z7384 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z489 u90 90),Z4507,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5411 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2332,(R (R Z6942 u44 44) u108 108),Z2332,Z2332⟩,⟨Z3469,(R Z7529 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u110 Z687 110),Z4749,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1649,(R Z5710 u102 102),Z1649,Z1649⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),(R Z7072 u28 28),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3663,(R (R Z7714 u44 44) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z163,Z3996,Z163,Z163⟩,⟨(R u114 Z897 114),(R Z5010 u102 102),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1874,Z6683,Z1874,Z1874⟩,⟨(R u57 Z2938 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4266 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5265 u56 56) u102 102) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2081 u120 120),Z6863,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3321,(R Z7434 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4579 u56 56) u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5549,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2409,Z6986,Z2409,Z2409⟩,⟨Z3517,Z7582,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z736 71),(R Z4795 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z7096,Z2645,Z2645⟩,⟨Z3738,(R Z7749 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R (R Z7778 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z779,Z4878,Z779,Z779⟩,⟨Z1766,(R (R Z5832 u56 56) u120 120),Z1766,Z1766⟩,⟨Z2719,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2719,Z2719⟩⟩,⟨⟨Z247,Z4068,Z247,Z247⟩,⟨Z982,(R (R Z5084 u84 84) u90 90),Z982,Z982⟩,⟨Z1943,Z6743,Z1943,Z1943⟩,⟨(R u57 Z3019 57),Z7293,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4384,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1171 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z6903,Z2171,Z2171⟩,⟨Z3380,Z7472,Z3380,Z3380⟩⟩,⟨⟨Z611,Z4671,Z611,Z611⟩,⟨Z1557,(R (R Z5614 u56 56) u120 120),Z1557,Z1557⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7026,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3570,(R (R Z7623 u44 44) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,Z7821,(R u1 Z42 1)⟩,⟨Z804,(R Z4921 u90 90),Z804,Z804⟩,⟨Z1814,(R (R Z5869 u56 56) u120 120),Z1814,Z1814⟩,⟨(R Z2771 u125 125),Z7160,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4120,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1054,(R Z5156 u84 84),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z6794,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7330,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z453,(R (R Z4460 u56 56) u120 120),Z453,Z453⟩,⟨(R Z1229 u84 84),(R Z5377 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,(R (R Z6928 u44 44) u108 108),Z2295,Z2295⟩,⟨Z3439,(R (R Z7508 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨Z652,(R (R Z4724 u56 56) u120 120),Z652,Z652⟩,⟨(R Z1602 u91 91),Z5670,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2544 121),Z7059,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3615,(R (R Z7678 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,Z7846,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z847 65),Z4977,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1854,(R (R Z6435 u44 44) u108 108),Z1854,Z1854⟩,⟨Z2865,(R (R Z7198 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z328 71),(R Z4191 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1086,(R (R Z5232 u56 56) u120 120),Z1086,Z1086⟩,⟨Z2041,Z6833,Z2041,Z2041⟩,⟨(R Z3234 u64 64),(R (R Z7394 u44 44) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z493,(R Z4522 u102 102),Z493,Z493⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2347 u125 125),(R (R Z6955 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3473,Z7546,Z3473,Z3473⟩⟩,⟨⟨(R u110 Z696 110),(R Z4755 u84 84),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R Z1657 u128 128),(R Z5728 u102 102),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2619,Z7076,Z2619,Z2619⟩,⟨Z3677,(R (R Z7728 u44 44) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z182,Z4010,Z182,Z182⟩,⟨(R u27 Z922 27),Z5019,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1909,Z6716,Z1909,Z1909⟩,⟨(R u57 Z2944 57),Z7266,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4275 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z5272,Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z6871,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3326,(R Z7444 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z577,Z4587,Z577,Z577⟩,⟨(R Z1469 u30 30),(R (R Z5569 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2428 107),(R Z6993 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),Z4822,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1706,(R (R Z5765 u56 56) u120 120),Z1706,Z1706⟩,⟨Z2660,Z7101,Z2660,Z2660⟩,⟨Z3756,(R Z7754 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R Z7760 u28 28),(R u1 Z6 1)⟩,⟨Z754,Z4839,Z754,Z754⟩,⟨Z1723,Z5772,Z1723,Z1723⟩,⟨Z2665,Z7107,Z2665,Z2665⟩⟩,⟨⟨(R Z191 u84 84),Z4030,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z964 u84 84) u91 91),Z5038,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1921 u102 102),(R (R Z6727 u44 44) u108 108),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2955 121),Z7276,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4300 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),Z5288,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6884,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z586,Z4642,Z586,Z586⟩,⟨Z1485,(R (R Z5585 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2437,Z7003,Z2437,Z2437⟩,⟨Z3533,(R Z7596 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,Z7786,(R u65 Z31 65)⟩,⟨Z787,(R (R Z4886 u56 56) u120 120),Z787,Z787⟩,⟨Z1788,Z5837,Z1788,Z1788⟩,⟨Z2735,Z7144,Z2735,Z2735⟩⟩,⟨⟨Z268,Z4091,Z268,Z268⟩,⟨(R Z995 u28 28),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1950 u46 46),Z6758,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7299,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4411 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1183,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1183,Z1183⟩,⟨(R u107 Z2230 107),Z6912,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3388,Z7478,Z3388,Z3388⟩⟩,⟨⟨Z623,Z4701,Z623,Z623⟩,⟨(R u27 Z1566 27),(R (R Z5635 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7038,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3589,Z7632,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R (R Z7827 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z809,(R Z4940 u90 90),Z809,Z809⟩,⟨Z1825,Z6005,Z1825,Z1825⟩,⟨Z2825,(R (R Z7167 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),(R Z4150 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1070,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1070,Z1070⟩,⟨(R u71 Z2016 71),Z6806,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7356 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z462,(R Z4472 u102 102),Z462,Z462⟩,⟨Z1235,(R Z5390 u90 90),Z1235,Z1235⟩,⟨(R Z2318 u46 46),Z6934,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3447,(R (R Z7518 u44 44) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4732,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1614,Z5691,Z1614,Z1614⟩,⟨(R u114 Z2589 114),(R (R Z7064 u44 44) u108 108),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3627,(R Z7694 u28 28),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3974,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z856 65),Z4989,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1865 u108 108),(R (R (R Z6555 u28 28) u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2873 u120 120),Z7225,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4243 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1101 u30 30),(R Z5247 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2053 u56 56),(R Z6842 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7413 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u107 Z526 107),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R Z5518 u56 56) u120 120),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z6969,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3500,(R (R Z7562 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),Z4771,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1674 1),(R Z5736 u102 102),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2635,Z7083,Z2635,Z2635⟩,⟨Z3710,(R Z7739 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z770,(R (R (R Z4856 u56 56) u102 102) u120 120),Z770,Z770⟩,⟨(R u114 Z1746 114),(R (R Z5786 u56 56) u120 120),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2676,Z7116,Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4047,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z5051 u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1927,Z6734,Z1927,Z1927⟩,⟨(R u121 Z2962 121),Z7281,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3355,(R (R Z7457 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z595 u108 108),Z4648,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5597,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2446 107),Z7016,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3547,Z7612,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3840,(R (R Z7799 u44 44) u108 108),Z35⟩,⟨Z796,Z4899,Z796,Z796⟩,⟨(R u107 Z1793 107),(R (R Z5850 u56 56) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2757,(R (R Z7148 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z285,(R (R Z4109 u56 56) u120 120),Z285,Z285⟩,⟨Z1041,(R Z5126 u84 84),Z1041,Z1041⟩,⟨(R u7 Z1986 7),Z6766,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3055 121),(R (R Z7303 u44 44) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4420,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1194,(R Z5361 u90 90),Z1194,Z1194⟩,⟨(R u107 Z2235 107),Z6920,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3415,Z7488,Z3415,Z3415⟩⟩,⟨⟨Z637,(R (R Z4711 u56 56) u120 120),Z637,Z637⟩,⟨Z1583,(R (R Z5647 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u57 Z2522 57),Z7047,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3595,Z7641,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,Z7835,(R u65 Z68 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1839 u44 44),(R Z6131 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2839,Z7171,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z320 71),(R Z4162 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1075,(R Z5192 u84 84),Z1075,Z1075⟩,⟨(R u71 Z2022 71),Z6812,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7364,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z479,(R (R Z4504 u56 56) u120 120),Z479,Z479⟩,⟨(R u57 Z1253 57),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u110 Z2325 110),Z6939,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3455,(R Z7526 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z680,Z4746,Z680,Z680⟩,⟨Z1637,(R (R Z5705 u56 56) u120 120),Z1637,Z1637⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z7069,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,⟨Z3649,Z7707,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z160,Z3984,Z160,Z160⟩,⟨Z869,(R (R Z4999 u56 56) u120 120),Z869,Z869⟩,⟨(R Z1870 u108 108),Z6653,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2877,(R (R Z7244 u44 44) u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z337 7),(R Z4258 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,(R Z5258 u102 102),Z1108,Z1108⟩,⟨(R Z2078 u102 102),Z6850,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3317,(R (R Z7419 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z548,Z4560,Z548,Z548⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5539 u56 56) u102 102) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2403,(R (R Z6978 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3506,Z7572,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4781 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z5747 u56 56) u102 102) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2640,Z7090,Z2640,Z2640⟩,⟨Z3733,(R Z7743 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R (R Z7772 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z775,(R (R Z4865 u56 56) u120 120),Z775,Z775⟩,⟨(R u114 Z1758 114),(R (R Z5820 u56 56) u120 120),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2700,(R Z7128 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4056,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z976,(R Z5069 u84 84),Z976,Z976⟩,⟨Z1934,Z6740,Z1934,Z1934⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7288 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4311 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R (R Z5307 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2161 u46 46),Z6895,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3375,Z7468,Z3375,Z3375⟩⟩,⟨⟨Z599,Z4665,Z599,Z599⟩,⟨Z1553,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1553,Z1553⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7023 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3566,(R (R Z7619 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R (R Z7812 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z801,(R Z4917 u84 84),Z801,Z801⟩,⟨(R u107 Z1802 107),Z5865,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7154 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u102 102),Z4116,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1049,(R Z5153 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z6783 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7314,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z444,Z4443,Z444,Z444⟩,⟨(R Z1207 u56 56),(R (R Z5371 u90 90) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6925,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3427,(R (R Z7497 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z649,(R (R Z4721 u56 56) u120 120),Z649,Z649⟩,⟨Z1595,(R Z5659 u102 102),Z1595,Z1595⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7055,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3611,(R Z7650 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7841,Z88⟩,⟨(R u65 Z840 65),(R Z4968 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z6377,Z1848,Z1848⟩,⟨(R Z2848 u56 56),Z7195,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1080,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1080,Z1080⟩,⟨Z2031,Z6820,Z2031,Z2031⟩,⟨Z3231,Z7386,Z3231,Z3231⟩⟩,⟨⟨(R Z490 u90 90),(R Z4514 u102 102),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5412 u56 56) u90 90) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2334,Z6947,Z2334,Z2334⟩,⟨Z3470,Z7533,Z3470,Z3470⟩⟩,⟨⟨Z689,Z4750,Z689,Z689⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5713 u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z7073,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3671,Z7716,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z164,Z4002,Z164,Z164⟩,⟨(R u114 Z909 114),Z5016,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1876,(R (R Z6695 u44 44) u108 108),Z1876,Z1876⟩,⟨(R u57 Z2940 57),(R Z7255 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4271 u90 90) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5266 u102 102),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z6865 u44 44) u108 108),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3322,Z7437,Z3322,Z3322⟩⟩,⟨⟨Z573,Z4582,Z573,Z573⟩,⟨Z1447,Z5550,Z1447,Z1447⟩,⟨Z2411,(R (R Z6988 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3519,Z7583,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5751 u56 56) u102 102) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2646,Z7098,Z2646,Z2646⟩,⟨Z3739,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,Z7782,(R u65 Z27 65)⟩,⟨Z780,Z4879,Z780,Z780⟩,⟨Z1768,Z5833,Z1768,Z1768⟩,⟨Z2722,(R Z7134 u28 28),Z2722,Z2722⟩⟩,⟨⟨Z262,Z4071,Z262,Z262⟩,⟨Z983,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z983,Z983⟩,⟨(R Z1945 u46 46),(R (R Z6744 u44 44) u108 108),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3020 57),Z7294,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4391,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R (R Z5311 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u110 Z2180 110),Z6905,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3382,Z7474,Z3382,Z3382⟩⟩,⟨⟨Z615,Z4672,Z615,Z615⟩,⟨(R u27 Z1559 27),Z5616,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u110 Z2482 110),(R (R Z7027 u44 44) u108 108),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3572,Z7625,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,Z7822,(R u1 Z43 1)⟩,⟨Z805,Z4927,Z805,Z805⟩,⟨Z1818,(R (R Z5870 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u62 Z2780 62),Z7161,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4142 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1056,(R Z5168 u84 84),Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z6795,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3106,Z7334,Z3106,Z3106⟩⟩,⟨⟨Z456,Z4462,Z456,Z456⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5378 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2308,Z6929,Z2308,Z2308⟩,⟨Z3441,Z7510,Z3441,Z3441⟩⟩,⟨⟨Z653,(R (R Z4726 u56 56) u120 120),Z653,Z653⟩,⟨Z1603,Z5683,Z1603,Z1603⟩,⟨(R u121 Z2547 121),Z7060,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,(R Z7690 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,Z7848,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z849 65),Z4978,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1856,Z6469,Z1856,Z1856⟩,⟨Z2866,Z7203,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z329 71),Z4215,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,Z5234,Z1088,Z1088⟩,⟨Z2043,(R (R Z6835 u44 44) u108 108),Z2043,Z2043⟩,⟨(R Z3235 u64 64),Z7399,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u27 Z496 27),(R Z4524 u102 102),(R u27 Z496 27),(R u27 Z496 27)⟩,⟨(R u27 Z1353 27),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z6957,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3489,(R (R Z7548 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4757 u84 84) u102 102),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R (R Z5729 u56 56) u102 102) u120 120),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2620,Z7077,Z2620,Z2620⟩,⟨Z3689,(R (R Z7729 u44 44) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z185,Z4012,Z185,Z185⟩,⟨(R u27 Z926 27),Z5020,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1911,Z6717,Z1911,Z1911⟩,⟨(R u57 Z2945 57),Z7267,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4276 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5273,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z6873,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3328,(R Z7445 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z578,Z4624,Z578,Z578⟩,⟨(R Z1470 u30 30),Z5571,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2431,(R Z6995 u28 28),Z2431,Z2431⟩,⟨Z3525,(R Z7591 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4823 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z5766,Z1712,Z1712⟩,⟨Z2661,Z7102,Z2661,Z2661⟩,⟨Z3759,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R Z7761 u28 28),(R u1 Z7 1)⟩,⟨Z758,(R (R Z4846 u56 56) u120 120),Z758,Z758⟩,⟨Z1730,(R (R Z5780 u56 56) u120 120),Z1730,Z1730⟩,⟨Z2666,Z7109,Z2666,Z2666⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4038 u56 56) u120 120),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z966 u84 84),(R (R Z5039 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1922 u102 102),Z6731,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2956 121),Z7278,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R (R Z5289 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6887,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,Z7454,Z3351,Z3351⟩⟩,⟨⟨Z589,Z4643,Z589,Z589⟩,⟨Z1487,Z5586,Z1487,Z1487⟩,⟨(R u107 Z2439 107),(R (R Z7005 u44 44) u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3534,Z7603,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3835,(R (R Z7787 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z790,Z4887,Z790,Z790⟩,⟨(R Z1790 u43 43),(R (R Z5844 u56 56) u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2740,Z7145,Z2740,Z2740⟩⟩,⟨⟨Z269,Z4092,Z269,Z269⟩,⟨Z1023,(R Z5114 u84 84),Z1023,Z1023⟩,⟨Z1977,(R (R Z6760 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u121 Z3045 121),Z7300,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4412 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,(R Z5353 u90 90),Z1184,Z1184⟩,⟨(R u107 Z2232 107),(R (R Z6913 u44 44) u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3390,(R (R Z7479 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z628,Z4706,Z628,Z628⟩,⟨Z1577,Z5636,Z1577,Z1577⟩,⟨Z2507,Z7039,Z2507,Z2507⟩,⟨Z3591,Z7634,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R (R Z7828 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z810,(R (R Z4941 u90 90) u102 102),Z810,Z810⟩,⟨Z1828,Z6007,Z1828,Z1828⟩,⟨Z2836,(R (R Z7168 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R Z4151 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1072,(R Z5188 u84 84),Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R Z6808 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7357 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z467,(R (R Z4501 u56 56) u120 120),Z467,Z467⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5393 u90 90),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2319 u46 46),(R Z6936 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3451,Z7520,Z3451,Z3451⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4733 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5699 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u114 Z2590 114),Z7066,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3642,(R Z7695 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3976,Z141,Z141⟩,⟨Z859,Z4990,Z859,Z859⟩,⟨(R Z1866 u108 108),Z6577,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2874 u120 120),Z7227,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z334,(R (R Z4244 u56 56) u120 120),Z334,Z334⟩,⟨(R Z1102 u30 30),Z5254,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2061,(R Z6843 u28 28),Z2061,Z2061⟩,⟨(R (R Z3260 u125 125) u128 128),Z7416,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4544 u56 56) u102 102) u120 120),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R u27 Z1365 27) u28 28),Z5519,(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6970,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3501,(R (R Z7563 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),Z4774,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1680,(R Z5737 u102 102),Z1680,Z1680⟩,⟨Z2637,Z7084,Z2637,Z2637⟩,⟨Z3712,(R Z7740 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3792,(R Z7766 u28 28),(R u65 Z19 65)⟩,⟨Z771,(R Z4857 u102 102),Z771,Z771⟩,⟨(R u114 Z1752 114),(R (R Z5787 u56 56) u120 120),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2686,Z7122,Z2686,Z2686⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4048,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z971,Z5052,Z971,Z971⟩,⟨Z1928,Z6735,Z1928,Z1928⟩,⟨(R u121 Z2963 121),Z7282,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4306 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),Z5296,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6892,Z2136,Z2136⟩,⟨Z3357,Z7461,Z3357,Z3357⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4661 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5598 u102 102),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2451,(R (R Z7018 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3550,Z7613,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,Z7803,(R u1 Z36 1)⟩,⟨Z797,(R (R Z4901 u56 56) u120 120),Z797,Z797⟩,⟨Z1794,(R (R Z5851 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2758,Z7151,Z2758,Z2758⟩⟩,⟨⟨Z287,(R (R Z4111 u56 56) u120 120),Z287,Z287⟩,⟨Z1044,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z6768,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7307,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z436,Z4431,Z436,Z436⟩,⟨Z1199,(R (R Z5366 u90 90) u102 102),Z1199,Z1199⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6922 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3422,Z7489,Z3422,Z3422⟩⟩,⟨⟨Z644,(R (R Z4712 u56 56) u120 120),Z644,Z644⟩,⟨Z1588,(R (R Z5650 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u57 Z2524 57),(R (R Z7049 u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3596,(R Z7643 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R (R Z7837 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),(R Z4950 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1844 u44 44),Z6215,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2840,Z7172,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R (R Z5197 u90 90) u102 102),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z6813,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3181 62),Z7377,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z481,Z4505,Z481,Z481⟩,⟨(R u121 Z1279 121),(R Z5401 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2326 110),Z6940,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3456,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u110 Z682 110),Z4747,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1638,(R (R Z5706 u56 56) u120 120),Z1638,Z1638⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z7070,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,⟨Z3651,(R (R Z7708 u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z161,(R Z3986 u90 90),Z161,Z161⟩,⟨Z875,(R Z5008 u102 102),Z875,Z875⟩,⟨Z1871,Z6655,Z1871,Z1871⟩,⟨(R u57 Z2935 57),(R Z7251 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4260 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,(R Z5261 u102 102),Z1114,Z1114⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z6852 u44 44) u108 108),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3318,Z7421,Z3318,Z3318⟩⟩,⟨⟨Z551,Z4570,Z551,Z551⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5540 u102 102),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2404,Z6980,Z2404,Z2404⟩,⟨Z3510,(R Z7578 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z722 7),(R Z4787 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5748 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2642,(R (R Z7091 u44 44) u108 108),Z2642,Z2642⟩,⟨Z3735,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,Z7776,(R u65 Z23 65)⟩,⟨Z777,Z4866,Z777,Z777⟩,⟨(R Z1760 u102 102),Z5821,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u114 Z2706 114),(R Z7131 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4059 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z977,(R (R (R Z5070 u56 56) u84 84) u120 120),Z977,Z977⟩,⟨Z1937,Z6741,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7289 u44 44) u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4378 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),Z5308,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6896,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3376,Z7469,Z3376,Z3376⟩⟩,⟨⟨Z602,Z4667,Z602,Z602⟩,⟨(R u27 Z1554 27),(R Z5606 u102 102),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7024,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3568,Z7621,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R (R Z7813 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z802,(R (R (R Z4918 u56 56) u84 84) u120 120),Z802,Z802⟩,⟨(R u107 Z1805 107),(R (R Z5866 u56 56) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7158,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z296 u102 102),Z4118,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1051,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z6787,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7320,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4458 u56 56) u120 120),Z450,Z450⟩,⟨Z1210,(R (R Z5372 u90 90) u102 102),Z1210,Z1210⟩,⟨(R (R u107 Z2240 107) u108 108),Z6926,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3430,Z7501,Z3430,Z3430⟩⟩,⟨⟨Z650,(R (R Z4722 u56 56) u120 120),Z650,Z650⟩,⟨(R Z1600 u91 91),(R (R (R Z5660 u56 56) u102 102) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7056,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3613,(R (R Z7656 u44 44) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,Z7842,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z843 65),Z4969,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1850,Z6379,Z1850,Z1850⟩,⟨Z2862,Z7196,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z326 71),(R Z4182 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,Z5222,Z1082,Z1082⟩,⟨Z2032,(R (R Z6825 u44 44) u108 108),Z2032,Z2032⟩,⟨(R Z3232 u64 64),(R (R Z7388 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4515 u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5413 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2336,Z6953,Z2336,Z2336⟩,⟨Z3471,(R (R Z7535 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u110 Z691 110),(R Z4751 u84 84),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5714 u56 56) u102 102) u120 120),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2613,Z7074,Z2613,Z2613⟩,⟨Z3672,(R (R Z7719 u44 44) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z165,(R Z4006 u102 102),Z165,Z165⟩,⟨(R (R Z911 u84 84) u90 90),Z5017,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,Z6713,Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z7259,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4272 u90 90) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5267 u102 102),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2083,Z6869,Z2083,Z2083⟩,⟨Z3323,Z7438,Z3323,Z3323⟩⟩,⟨⟨Z574,Z4584,Z574,Z574⟩,⟨Z1461,Z5562,Z1461,Z1461⟩,⟨Z2415,Z6990,Z2415,Z2415⟩,⟨Z3521,(R (R Z7584 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z740 71),(R Z4797 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z5752 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2647,Z7099,Z2647,Z2647⟩,⟨Z3741,(R Z7752 u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3824,(R (R Z7783 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z782,(R (R Z4880 u56 56) u120 120),Z782,Z782⟩,⟨Z1771,Z5834,Z1771,Z1771⟩,⟨Z2725,(R Z7136 u28 28),Z2725,Z2725⟩⟩,⟨⟨Z263,Z4072,Z263,Z263⟩,⟨Z989,(R (R Z5086 u84 84) u90 90),Z989,Z989⟩,⟨(R Z1946 u46 46),Z6746,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7295,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4392,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6906,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3384,(R (R Z7475 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z618,(R (R Z4698 u56 56) u120 120),Z618,Z618⟩,⟨(R u27 Z1560 27),Z5628,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u110 Z2484 110),Z7029,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3574,Z7626,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R (R Z7823 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z806,Z4932,Z806,Z806⟩,⟨Z1819,Z5871,Z1819,Z1819⟩,⟨(R u62 Z2781 62),Z7162,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4146 u84 84) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1058,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1058,Z1058⟩,⟨(R u71 Z2010 71),(R Z6796 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7337,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2310,Z6931,Z2310,Z2310⟩,⟨Z3443,(R Z7512 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z654,(R (R Z4727 u56 56) u120 120),Z654,Z654⟩,⟨(R Z1604 u91 91),(R (R Z5684 u56 56) u120 120),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2548 121),Z7061,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,(R Z7691 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,(R (R Z7851 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z851 65),Z4981,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,Z6471,Z1857,Z1857⟩,⟨Z2868,Z7204,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z330 71),Z4216,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1089,Z5243,Z1089,Z1089⟩,⟨Z2045,(R Z6839 u28 28),Z2045,Z2045⟩,⟨Z3255,(R Z7401 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u27 Z499 27),(R Z4526 u102 102),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u27 Z1358 27),Z5509,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z6965,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3491,Z7552,Z3491,Z3491⟩⟩,⟨⟨Z705,(R Z4764 u84 84),Z705,Z705⟩,⟨Z1659,(R Z5730 u102 102),Z1659,Z1659⟩,⟨Z2623,(R (R Z7078 u44 44) u108 108),Z2623,Z2623⟩,⟨Z3696,Z7732,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4018,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u27 Z928 27),(R (R Z5033 u56 56) u120 120),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1914,Z6719,Z1914,Z1914⟩,⟨(R u57 Z2946 57),(R (R Z7268 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4282 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5274 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),(R (R Z6874 u44 44) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,(R Z7446 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z580,(R (R Z4638 u56 56) u120 120),Z580,Z580⟩,⟨(R Z1471 u30 30),(R (R Z5578 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2432 107),(R Z6996 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3527,(R Z7592 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z748 71),Z4834,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1713,Z5767,Z1713,Z1713⟩,⟨Z2662,(R (R Z7103 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3760,(R Z7756 u28 28),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32571 ok32571)
