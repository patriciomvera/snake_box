import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s27528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 105565330604086) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 1130496976098770982) (lf 130305886822541) (lf 130305886822541)) (lf 61030076604459)) (node (node (lf 7527046280383705464964) (lf 11543085067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 20669939732) (lf 1144039658134208570) (lf 20669939732) (lf 20669939732)) (node (lf 46734814781461) (lf 7453205258689818394636) (lf 46734814781461) (lf 46734814781461)) (lf 8523800679)) (node (node (lf 12282159251) (lf 1026937269984591896) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656606) (lf 1008918473831350348) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305045) (lf 891813893100847152) (lf 15101305045) (lf 15101305045)) (lf 17249018081)) (node (node (lf 123708011454609) (lf 1035953265466703912) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172895966150788) (lf 16643981418) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13134568226422340206628) (lf 3424565))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 981884781439172662) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 138001058758704) (lf 7449731143) (lf 7449731143)) (lf 1957999)) (node (node (lf 1695883) (lf 1008918476045942860) (lf 1695883) (lf 1695883)) (node (lf 105015642841255) (lf 8043735284817523802176) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023623) (lf 7453376395475658784780) (lf 2023623) (lf 2023623)) (lf 25233924214)) (node (node (lf 12684894363) (lf 864785690750451752) (lf 12684894363) (lf 12684894363)) (node (lf 141300197695665) (lf 123159530176596) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195679) (lf 8560226106682844512324) (lf 123710025195679) (lf 123710025195679)) (lf 3547567)) (node (node (lf 8338730055520019054755) (lf 981879282807029804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 1130485979774369812) (lf 57729796874311) (lf 57729796874311)) (lf 61029942616103) (lf 3309887))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 16040468655) (lf 9372062982216054931510) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 1130531063107223622) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974931)) (node (node (lf 1319057) (lf 15301640203) (lf 1319057) (lf 1319057)) (node (lf 16644513974) (lf 8043699260418551283784) (lf 16644513974) (lf 16644513974)) (node (lf 16711852233) (lf 936849887629803542) (lf 16711852233) (lf 16711852233)) (lf 2105595)) (node (node (lf 2214846491) (lf 116553870164008) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 9150593986731289870426) (lf 13624729795) (lf 13624729795)) (lf 1585320401457348640) (lf 3293463)) (node (node (lf 88859811084653856798556166) (lf 918828889097732140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 134702523662358) (lf 15638012101) (lf 15638012101)) (lf 135805726941351) (lf 3490121))) (node (node (node (lf 1155211) (lf 7113736203) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 116555346772026) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229187940496) (lf 7010429357724455305228) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2023635)) (node (node (lf 12013723795) (lf 100062672109592) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 9371972920119112007752) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675210) (lf 936849888569327652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 69826438225983)) (node (node (lf 14966579355) (lf 13690830888) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 126458870415456) (lf 117111747289283) (lf 117111747289283)) (lf 7181492323) (lf 3309863)) (node (node (lf 1400875) (lf 11543593004) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 1130494776672829472) (lf 927853687049044106) (lf 927853687049044106)) (lf 57731139051561) (lf 3473749)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 11068532859376786243596) (lf 8412616117599299239990) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898132620) (lf 1130512369261789222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 109412288176132714901618730)) (node (node (lf 385035) (lf 105557411708939) (lf 385035) (lf 385035)) (node (lf 34638307581975) (lf 139646433312826) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 7453232280287582666764) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16712130791)) (node (node (lf 153933775577110) (lf 15033171992) (lf 153933775577110) (lf 153933775577110)) (node (lf 1581121) (lf 125358016593996) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 936853188446388286) (lf 1810645) (lf 1810645)) (lf 3187075)) (node (node (lf 2885984291) (lf 1144039658134208552) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 134705744666728) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 130307766132963) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (node (lf 3288719399) (lf 123157516910646) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 138001461477438) (lf 14966989007) (lf 14966989007)) (lf 13503584176538449985582)) (node (node (lf 927837191354318986) (lf 1144026463994478603) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 135802505322647) (lf 119859653066816) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005335) (lf 8781559983183671934988) (lf 14967005335) (lf 14967005335)) (lf 9445854497302812360888)) (node (node (lf 14832328845) (lf 1035922479140667432) (lf 14832328845) (lf 14832328845)) (node (lf 9445602264933595545760) (lf 9150611997831264501844) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 140202833862815) (lf 3244301)) (node (node (lf 6778331173) (lf 1144008871808286764) (lf 6778331173) (lf 6778331173)) (node (lf 128106595147973) (lf 1130496974890811412) (lf 128106595147973) (lf 128106595147973)) (lf 131407277777123) (lf 3440961))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 12885426234) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 1130534361910591562) (lf 114912858317001) (lf 114912858317001)) (lf 1007667)) (node (node (lf 14027071633) (lf 139646433312779) (lf 14027071633) (lf 14027071633)) (node (lf 11585104751532957909034) (lf 8043735289215570313288) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52233044189211) (lf 8560054946807259938842) (lf 52233044189211) (lf 52233044189211)) (lf 2105589)) (node (node (lf 2080595991) (lf 475176) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 9150612001129799385178) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123710025113761) (lf 3522841)) (node (node (lf 127005875298467) (lf 116559775957036) (lf 127005875298467) (lf 127005875298467)) (node (lf 1908937) (lf 1103509462121775126) (lf 1908937) (lf 1908937)) (lf 8781695141208057757862) (lf 3391821))) (node (node (node (lf 1155085) (lf 105557411561483) (lf 1155085) (lf 1155085)) (node (lf 97318457409680) (lf 1008926169741606970) (lf 97318457409680) (lf 97318457409680)) (node (lf 12470404363979179180050) (lf 7674512144379207122956) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 2056371)) (node (node (lf 7748434236364146507923) (lf 475160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96111964126363120197550110) (lf 139651399532616) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956382669815962) (lf 855785095410728998) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14093884496544365527102)) (node (node (lf 1318945) (lf 1026937269984591912) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 139653010145376) (lf 125907840344261) (lf 125907840344261)) (lf 15369789635) (lf 3309867)) (node (node (lf 90067113590792198824411146) (lf 9372062976718496792620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 1130514567882424352) (lf 1679437) (lf 1679437)) (lf 13282196222757367775272) (lf 3391835)))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 8265060179407863906358) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1130534359494672422) (lf 5436465227) (lf 5436465227)) (lf 7315742765)) (node (node (lf 647215) (lf 1138746) (lf 647215) (lf 647215)) (node (lf 105015777091763) (lf 109964048269376) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295802005) (lf 8560054939110678544396) (lf 14295802005) (lf 14295802005)) (lf 2089207)) (node (node (lf 10404224882845061103626) (lf 15435874328) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926222913568) (lf 1144026463994724428) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825498701855) (lf 936857586492899398) (lf 69825498701855) (lf 69825498701855)) (lf 3260675)) (node (node (lf 11476967587) (lf 868392) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 1130491476795719692) (lf 127007486189767) (lf 127007486189767)) (lf 128108474179749) (lf 3359035))) (node (node (node (lf 1155205) (lf 3375481) (lf 1155205) (lf 1155205)) (node (lf 4228243499) (lf 9371972910223507357750) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 134705745166440) (lf 16040714443) (lf 16040714443)) (lf 140203773452463)) (node (node (lf 5435957261) (lf 1144030862041055243) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 126456722931776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843413) (lf 882806691967041556) (lf 1843413) (lf 1843413)) (lf 1007707)) (node (node (lf 14832279693) (lf 1144008871808172072) (lf 14832279693) (lf 14832279693)) (node (lf 4765294659) (lf 1144030862041235540) (lf 4765294659) (lf 4765294659)) (lf 140202699612367) (lf 3211535)) (node (node (lf 94569074278532) (lf 105564659515436) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027399367) (lf 1130507970007253012) (lf 14027399367) (lf 14027399367)) (lf 131407277777095) (lf 3178821))) (node (node (node (lf 1638532) (lf 3359103) (lf 1638532) (lf 1638532)) (node (lf 1450033) (lf 1144024264971190330) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 5534689831825006821388) (lf 114912724066449) (lf 114912724066449)) (lf 13651140118577370775602)) (node (node (lf 1812111379) (lf 17046683659) (lf 1812111379) (lf 1812111379)) (node (lf 12953559213) (lf 8265123239698251857992) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 828753601639006240) (lf 52232909840411) (lf 52232909840411)) (lf 2007277)) (node (node (lf 6375596055) (lf 1026926274868150312) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 1144034160576118874) (lf 55530505183301) (lf 55530505183301)) (lf 17248821457) (lf 3293467)) (node (node (lf 126456052433063) (lf 119858310889516) (lf 126456052433063) (lf 126456052433063)) (node (lf 58829979639883) (lf 1130494776270176282) (lf 58829979639883) (lf 58829979639883)) (lf 1908841) (lf 3244369))) (node (node (node (lf 9887797121270329483274) (lf 1138728) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 450611) (lf 1144034160575987770) (lf 450611) (lf 450611)) (node (lf 14295916691) (lf 6272568601973985820684) (lf 14295916691) (lf 14295916691)) (lf 9224480056518695862450)) (node (node (lf 5704425477) (lf 12885426200) (lf 5704425477) (lf 5704425477)) (node (lf 106115691372703) (lf 116561923440716) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869901) (lf 936849888703545382) (lf 6241869901) (lf 6241869901)) (lf 9445881521099734106334)) (node (node (lf 10625612834976808763408) (lf 1008926169741606952) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125908377247941) (lf 1117018059967381604) (lf 125908377247941) (lf 125908377247941)) (lf 1035953273856082082) (lf 3178801)) (node (node (lf 783720904639398026) (lf 1008906378532044854) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388872717) (lf 1130496975964553252) (lf 44535388872717) (lf 44535388872717)) (lf 136904835899593) (lf 3162463)))) (node (node (node (node (lf 1204363) (lf 3391851) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 954863183674900534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 1103509463463952426) (lf 5302214727) (lf 5302214727)) (lf 15906676941)) (node (node (lf 1433745) (lf 12886040640) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 8265060184905422045248) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728663) (lf 909828289194442764) (lf 1728663) (lf 1728663)) (lf 2023607)) (node (node (lf 14698111123) (lf 16643981336) (lf 14698111123) (lf 14698111123)) (node (lf 141300197744817) (lf 8412697198885266473044) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913288357382577569822) (lf 999913478834339920) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3350935)) (node (node (lf 12013854883) (lf 8412535047308448284716) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278210) (lf 1130496974353940492) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 9003074083391570215076) (lf 3506491))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 7449600047) (lf 1116992771199942710) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 1130534361507938372) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139654017433774)) (node (node (lf 1187981) (lf 1144034160575987723) (lf 1187981) (lf 1187981)) (node (lf 136902151184567) (lf 136352327729216) (lf 136902151184567) (lf 136902151184567)) (node (lf 2040033) (lf 828747003898052630) (lf 2040033) (lf 2040033)) (lf 1007725)) (node (node (lf 990895282853200012) (lf 1026920777309929512) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13356277955) (lf 8412724223781565628506) (lf 13356277955) (lf 13356277955)) (lf 9371954918371161129118) (lf 3326223)) (node (node (lf 125355869642884) (lf 7822338316140471222316) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035269) (lf 1130488178931875862) (lf 128107132035269) (lf 128107132035269)) (lf 131407143526599) (lf 3227975))) (node (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 91880723694654925561987088) (lf 13690830906) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8265082710607389065360) (lf 6124985642184786214924) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2007251)) (node (node (lf 10403094675) (lf 327704) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244535) (lf 123158724870216) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584816600607743361050) (lf 828755800930730020) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1941693)) (node (node (lf 12819112095) (lf 981896874993221672) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 125359358771296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9445746397716005126304) (lf 3162407)) (node (node (lf 57727649128487) (lf 125355869110316) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416455883) (lf 1130507970409906202) (lf 120410416455883) (lf 120410416455883)) (lf 66527500755017) (lf 3277139))) (node (node (node (lf 11610988677) (lf 981879282806915079) (lf 11610988677) (lf 11610988677)) (node (lf 12282388643) (lf 1117015860944044090) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 7453178237092054122508) (lf 14698569923) (lf 14698569923)) (lf 2023543)) (node (node (lf 1237015) (lf 13422362648) (lf 1237015) (lf 1237015)) (node (lf 140200551833775) (lf 119860458373196) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305051) (lf 828759099868315690) (lf 15101305051) (lf 15101305051)) (lf 9408965512754617893054)) (node (node (lf 15100813471) (lf 123152416636968) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167502018) (lf 15435907174) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 59930162520133) (lf 3309873)) (node (node (lf 1417261) (lf 1116992771199549494) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1130514568150859812) (lf 114912724082829) (lf 114912724082829)) (lf 136355080077512) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 9150449851752004452406) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 134702523793446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 109412288176133265261609034)) (node (node (lf 139275) (lf 11543863340) (lf 139275) (lf 139275)) (node (lf 169328146415636) (lf 15435874362) (lf 169328146415636) (lf 169328146415636)) (node (lf 51132995510293) (lf 828752500785184780) (lf 51132995510293) (lf 51132995510293)) (lf 8523800631)) (node (node (lf 12282224791) (lf 14227767320) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287591070) (lf 123158993305676) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101305037) (lf 936849889374634032) (lf 15101305037) (lf 15101305037)) (lf 17249018049)) (node (node (lf 1008911880453079184) (lf 125351439925288) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172896167501956) (lf 17046683754) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 13134550210374361710628) (lf 3473717))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488437388) (lf 119858981978166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 1130507971886301232) (lf 7449862223) (lf 7449862223)) (lf 69826438324327)) (node (node (lf 1433759) (lf 13690830855) (lf 1433759) (lf 1433759)) (node (lf 105015642841239) (lf 8412670166292385923136) (lf 105015642841239) (lf 105015642841239)) (node (lf 1630359) (lf 7674737324360576057356) (lf 1630359) (lf 1630359)) (lf 25233924200)) (node (node (lf 10403094669) (lf 981879282806915112) (lf 10403094669) (lf 10403094669)) (node (lf 141300197695649) (lf 9150593983432754987092) (lf 141300197695649) (lf 141300197695649)) (lf 17114603743) (lf 3383707)) (node (node (lf 1351717) (lf 1026915279751823404) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1130488178797658132) (lf 57729796874309) (lf 57729796874309)) (lf 57731273252903) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 900825483422728250) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 1130534361642156102) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 974899)) (node (node (lf 1450129) (lf 15435874315) (lf 1450129) (lf 1450129)) (node (lf 136352328261814) (lf 8265060189303468556360) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711950537) (lf 999900282413105174) (lf 16711950537) (lf 16711950537)) (lf 2056429)) (node (node (lf 2214846487) (lf 123151745237032) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 9371954915616207143002) (lf 15235342531) (lf 15235342531)) (lf 1585320401323032608) (lf 3326231)) (node (node (lf 88859811120685952419553286) (lf 112161729380396) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638077641) (lf 138001058545686) (lf 15638077641) (lf 15638077641)) (lf 131407143297191) (lf 3195211))) (node (node (node (lf 1269899) (lf 94560953106439) (lf 1269899) (lf 1269899)) (node (lf 106114751766673) (lf 14227767354) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 7231790286609372577804) (lf 1728595) (lf 1728595)) (lf 2023603)) (node (node (lf 14161207443) (lf 12214255640) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705591) (lf 126457259802696) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 1044936279626416164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093884496544902529118)) (node (node (lf 12819095703) (lf 1117004865827602472) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 15033253984) (lf 125907840311491) (lf 125907840311491)) (lf 6913024067) (lf 3326247)) (node (node (lf 58827831877675) (lf 1144008871808679980) (lf 58827831877675) (lf 58827831877675)) (node (lf 981897982156300426) (lf 1130496975696117792) (lf 981897982156300426) (lf 981897982156300426)) (lf 66527500509225) (lf 3490133)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 109963377180726) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 1130514568285077542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941613)) (node (node (lf 647179) (lf 119852807700491) (lf 647179) (lf 647179)) (node (lf 11437512784544503578662) (lf 16643981370) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544200348022960848916) (lf 828755799320117260) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2040055)) (node (node (lf 153933775577108) (lf 125351439925272) (lf 153933775577108) (lf 153933775577108)) (node (lf 35738356162593) (lf 126457528238156) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810637) (lf 1044939579503476798) (lf 1810637) (lf 1810637)) (lf 3195139)) (node (node (lf 3422855203) (lf 126450951569448) (lf 3422855203) (lf 3422855203)) (node (lf 12027736546106405347334) (lf 1103463281961631756) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 128108474425541) (lf 3408183))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 8486529194683838267446) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 138002266783818) (lf 16040730831) (lf 16040730831)) (lf 13503584176538181550126)) (node (node (lf 1187857) (lf 981901273039798283) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 14161600663) (lf 828752501322055700) (lf 14161600663) (lf 14161600663)) (lf 2056315)) (node (node (lf 14832378005) (lf 94565113888808) (lf 14832378005) (lf 14832378005)) (node (lf 9445602264933595480224) (lf 9371972926716181774420) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 14967070927) (lf 3293453)) (node (node (lf 6778363941) (lf 7527136367765052981292) (lf 6778363941) (lf 6778363941)) (node (lf 13490512069) (lf 1130500273425743892) (lf 13490512069) (lf 13490512069)) (lf 128108608643271) (lf 3506497))) (node (node (node (lf 1179780) (lf 3473789) (lf 1179780) (lf 1179780)) (node (lf 16040452263) (lf 1116998268757737530) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 1130534362313244752) (lf 123709085573325) (lf 123709085573325)) (lf 811091)) (node (node (lf 14027202705) (lf 139647305891946) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909018) (lf 8265096218100487585864) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398278219) (lf 999900282681540634) (lf 51133398278219) (lf 51133398278219)) (lf 2105581)) (node (node (lf 4228112411) (lf 900825483422728232) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1035947768177016922) (lf 1613893) (lf 1613893)) (lf 141302345490593) (lf 3195163)) (node (node (lf 100067236438178) (lf 9371900847131911159852) (lf 100067236438178) (lf 100067236438178)) (node (lf 1663051) (lf 1130534358420930582) (lf 1663051) (lf 1663051)) (lf 9076843046387410583718) (lf 3490125))) (node (node (node (lf 9887652990688889487364) (lf 109955994943499) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105564995960976) (lf 1026940568519524410) (lf 105564995960976) (lf 105564995960976)) (node (lf 1745107) (lf 8191020978444014092300) (lf 1745107) (lf 1745107)) (lf 1859795)) (node (node (lf 1220629) (lf 136347495383064) (lf 1220629) (lf 1220629)) (node (lf 96114251527134608588390430) (lf 8043735291414593568844) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1810525) (lf 882806693175001126) (lf 1810525) (lf 1810525)) (lf 140204310388959)) (node (node (lf 35736342749209) (lf 116555346772008) (lf 35736342749209) (lf 35736342749209)) (node (lf 112713432342661) (lf 9372063005305799114848) (lf 112713432342661) (lf 112713432342661)) (lf 15369789603) (lf 3326251)) (node (node (lf 90068884478223274941366282) (lf 900819985864540214) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 1130517866417356832) (lf 44535388921925) (lf 44535388921925)) (lf 136904835916005) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 8412634131997808754742) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 138001058709546) (lf 5436465223) (lf 5436465223)) (lf 7315693645)) (node (node (lf 81605370723245044590002182) (lf 139646432919563) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957927) (lf 9371846814931498893376) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 828759097855049740) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783927)) (node (node (lf 10404368998033136959498) (lf 868376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691389105) (lf 136353133035596) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 1044943977549987910) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3285391)) (node (node (lf 12013838499) (lf 16643981352) (lf 12013838499) (lf 12013838499)) (node (lf 15503794375) (lf 1103472078054785036) (lf 15503794375) (lf 15503794375)) (lf 9003074085041039229124) (lf 3391803))) (node (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 7449468971) (lf 126456051843126) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 127555697860712) (lf 14966972615) (lf 14966972615)) (lf 139654017630414)) (node (node (lf 3288604689) (lf 1008926169741606923) (lf 3288604689) (lf 3288604689)) (node (lf 9076626847213796245654) (lf 12885770304) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745097) (lf 891813891221798932) (lf 1745097) (lf 1745097)) (lf 1007675)) (node (node (lf 846764701211852940) (lf 100059450884136) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 5033730115) (lf 136353669906516) (lf 5033730115) (lf 5033730115)) (lf 140202699612319) (lf 3244303)) (node (node (lf 125355869642914) (lf 9150449846254446313516) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638012103) (lf 1103509461987557396) (lf 15638012103) (lf 15638012103)) (lf 131407277777063) (lf 3195205))) (node (node (node (lf 1638544) (lf 3383707) (lf 1638544) (lf 1638544)) (node (lf 35737416622125) (lf 981896874993221690) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556881) (lf 5682263784414951669772) (lf 123709085556881) (lf 123709085556881)) (lf 2023669)) (node (node (lf 5570207763) (lf 94560953106456) (lf 5570207763) (lf 5570207763)) (node (lf 1581245) (lf 8412697192288196706376) (lf 1581245) (lf 1581245)) (node (lf 104576584825608357357961290) (lf 936849888300892192) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2007261)) (node (node (lf 6375858207) (lf 12885426216) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 136354072559706) (lf 55531042054213) (lf 55531042054213)) (lf 15101206689) (lf 3178785)) (node (node (lf 1035927981531652258) (lf 8412724198492798189612) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99739700883462732043010058) (lf 1130496975293464602) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 66527500755045) (lf 3260753))) (node (node (node (lf 11611021453) (lf 139646432772107) (lf 11611021453) (lf 11611021453)) (node (lf 483379) (lf 1026943867054456890) (lf 483379) (lf 483379)) (node (lf 1794259) (lf 7453160222693544607756) (lf 1794259) (lf 1794259)) (lf 2040053)) (node (node (lf 14295408787) (lf 918844280247222296) (lf 14295408787) (lf 14295408787)) (node (lf 140200686117047) (lf 8265123241897275113548) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 999900283486847014) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106302)) (node (node (lf 10625756950164884619280) (lf 119853881704488) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 117111747289221) (lf 1144039658134257764) (lf 117111747289221) (lf 117111747289221)) (lf 1876069) (lf 3211569)) (node (node (lf 95669055742090) (lf 1026920777309962294) (lf 95669055742090) (lf 95669055742090)) (node (lf 100344827939109294114947084) (lf 134702523777060) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136355080093924) (lf 3211615)))) (node (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 1130531061228175402) (lf 6375989323) (lf 6375989323)) (lf 15906676909)) (node (node (lf 1695889) (lf 1144019866924613643) (lf 1695889) (lf 1695889)) (node (lf 135802505339063) (lf 8412634137495366893632) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827015) (lf 936849886958714892) (lf 1827015) (lf 1827015)) (lf 2039929)) (node (node (lf 981871590588432522) (lf 17046683672) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557171377) (lf 119860995244116) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321435) (lf 1044949475108126800) (lf 15101321435) (lf 15101321435)) (lf 3416479)) (node (node (lf 15235080355) (lf 819749697295401004) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 138001058463756) (lf 1646665) (lf 1646665)) (lf 9003074085041038983332) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 1144014369366818870) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1130514570432561222) (lf 1712209) (lf 1712209)) (lf 1144045712428351662)) (node (node (lf 10805715085) (lf 1026943869671735392) (lf 10805715085) (lf 10805715085)) (node (lf 12886417590) (lf 139650862661696) (lf 12886417590) (lf 12886417590)) (node (lf 2040009) (lf 828753600967917590) (lf 2040009) (lf 2040009)) (lf 1007709)) (node (node (lf 990895282450497676) (lf 1035927976698888232) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 13624713411) (lf 8486511200076538052698) (lf 13624713411) (lf 13624713411)) (lf 1843297) (lf 3211543)) (node (node (lf 1368103) (lf 8043699245025388494892) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 1130491477466808342) (lf 14027399365) (lf 14027399365)) (lf 131407143526567) (lf 3260743))) (node (node (node (lf 221195) (lf 94560952975371) (lf 221195) (lf 221195)) (node (lf 11215841098488869093392) (lf 1144026463994478650) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 941365585509941392) (lf 6272559594774731063308) (lf 941365585509941392) (lf 941365585509941392)) (lf 2007219)) (node (node (lf 12013707411) (lf 864785690750451736) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 8486529204579442917448) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610245066907) (lf 8560054952304818077732) (lf 122610245066907) (lf 122610245066907)) (lf 1810621)) (node (node (lf 14966595743) (lf 1008918473160097832) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 9150612004428334268512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1859683) (lf 3211559)) (node (node (lf 57727649128485) (lf 9150611975841031946284) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410282221763) (lf 1130525562596212762) (lf 120410282221763) (lf 120410282221763)) (lf 66527500754985) (lf 3375445))) (node (node (node (lf 13758472325) (lf 981879286095626284) (lf 13758472325) (lf 13758472325)) (node (lf 12282388627) (lf 1144037459110920250) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 8191048000041778364428) (lf 14698569875) (lf 14698569875)) (lf 8523817079)) (node (node (lf 84022336846697872777953286) (lf 954875276826345496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833759) (lf 9371927886321861476428) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832853205) (lf 8560081977201117233194) (lf 14832853205) (lf 14832853205)) (lf 17249067257)) (node (node (lf 12953329809) (lf 15033172008) (lf 12953329809) (lf 12953329809)) (node (lf 7822338331541218279556) (lf 136354877866086) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 59930430971973) (lf 3326257)) (node (node (lf 26941055131685) (lf 7379562420672666271798) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1103496268921569316) (lf 112713566560397) (lf 112713566560397)) (lf 61030211084363) (lf 3342687))))) (node (node (node (node (node (lf 286731) (lf 3539297) (lf 286731) (lf 286731)) (node (lf 11068532859376786292772) (lf 7527172402059630149686) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8117504253868195217548) (lf 138001058676774) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 109412288176133265261609002)) (node (node (lf 253969) (lf 1144008871808172043) (lf 253969) (lf 253969)) (node (lf 20669825044) (lf 868410) (lf 20669825044) (lf 20669825044)) (node (lf 1531274456545771588) (lf 8560027917512914272268) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 7986798647)) (node (node (lf 100066162565266) (lf 14630469656) (lf 100066162565266) (lf 100066162565266)) (node (lf 9371810785588483047582) (lf 9371954907919625748556) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843421) (lf 1044936280431722544) (lf 1843421) (lf 1843421)) (lf 17248821441)) (node (node (lf 1335331) (lf 15301640232) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 1144050653250650218) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 13134568224772871192612) (lf 3506485))) (node (node (node (lf 873787397950750852) (lf 3342703) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1433647) (lf 8412724203990356328502) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 1130534360165761072) (lf 14027448523) (lf 14027448523)) (lf 69826438291503)) (node (node (lf 1695903) (lf 13690830859) (lf 1695903) (lf 1695903)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023575) (lf 7674755338759085572108) (lf 2023575) (lf 2023575)) (lf 141303956300009)) (node (node (lf 12684845205) (lf 1008900880973791272) (lf 12684845205) (lf 12684845205)) (node (lf 141300197630113) (lf 1026937270387376212) (lf 141300197630113) (lf 141300197630113)) (lf 15101321375) (lf 3178765)) (node (node (lf 6778298403) (lf 94565114003500) (lf 6778298403) (lf 6778298403)) (node (lf 1477237857751474244) (lf 1130493676355878932) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 61029808136231) (lf 3375425))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 1026926274868150330) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502292496) (lf 1130517869235929162) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1007715)) (node (node (lf 1712273) (lf 868363) (lf 1712273) (lf 1712273)) (node (lf 16644571321) (lf 8412634141893413404744) (lf 16644571321) (lf 16644571321)) (node (lf 136354475966664) (lf 828753601236353050) (lf 136354475966664) (lf 136354475966664)) (lf 2056413)) (node (node (lf 4228128799) (lf 125351036928040) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1026940568922259546) (lf 14161633475) (lf 14161633475)) (lf 15101321425) (lf 3408153)) (node (node (lf 88859811120685952352403462) (lf 8412670155297269645356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712329) (lf 1130507970141470742) (lf 1712329) (lf 1712329)) (lf 9076870068535266394310) (lf 3260747))) (node (node (node (lf 1400971) (lf 94560953106443) (lf 1400971) (lf 1400971)) (node (lf 864788446912544912) (lf 1117009263874179130) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107603027) (lf 7305577262904345001996) (lf 6107603027) (lf 6107603027)) (lf 2056419)) (node (node (lf 12013756563) (lf 125351036928024) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672815) (lf 13422641224) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956933029609626) (lf 828755801064947750) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 14093884496544902529086)) (node (node (lf 14966579351) (lf 981901273039798312) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 1117015860944126048) (lf 125908377182403) (lf 125908377182403)) (lf 6913024035) (lf 3457321)) (node (node (lf 58827831894059) (lf 136350985551916) (lf 58827831894059) (lf 58827831894059)) (node (lf 981896882577490058) (lf 138001058627616) (lf 981896882577490058) (lf 981896882577490058)) (lf 13282196222757368004680) (lf 3539285)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 9371846809433940754486) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 1103509463195516966) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7315742821)) (node (node (lf 385055) (lf 9329000506) (lf 385055) (lf 385055)) (node (lf 11437512784544503578646) (lf 17046683706) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531274456545656852) (lf 7010528436916257636364) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 16712130743)) (node (node (lf 1269787) (lf 15301640216) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 9371981929517390020684) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 909834889216999492) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 2886000675) (lf 15435874344) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 666609718919331852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130307497681093) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3506547) (lf 4630618117) (lf 4630618117)) (node (lf 7449485359) (lf 1026920777712959542) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 138002669437008) (lf 13893198023) (lf 13893198023)) (lf 110621361574202983892762670)) (node (node (lf 2214731789) (lf 14227767307) (lf 2214731789) (lf 2214731789)) (node (lf 7010591510958326464662) (lf 125357211287616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14966907031) (lf 828753600833699860) (lf 14966907031) (lf 14966907031)) (lf 1040507)) (node (node (lf 12684894349) (lf 11543085096) (lf 12684894349) (lf 12684894349)) (node (lf 9445602263833815416992) (lf 126458065109076) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 17114587355) (lf 3326221)) (node (node (lf 125905692565667) (lf 8412580083304722071596) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 134702523645972) (lf 14027399367) (lf 14027399367)) (lf 128108608643239) (lf 3522881))) (node (node (node (lf 13422952580) (lf 3506557) (lf 13422952580) (lf 13422952580)) (node (lf 16040583343) (lf 109958276907066) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573321) (lf 1130534363252768862) (lf 123709085573321) (lf 123709085573321)) (lf 811059)) (node (node (lf 1204243) (lf 16643981323) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957843482) (lf 8412670170690432434248) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 51133398278171) (lf 1044936278955327514) (lf 51133398278171) (lf 51133398278171)) (lf 2105565)) (node (node (lf 6375596059) (lf 918839882200645672) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 126458467762266) (lf 55531042021443) (lf 55531042021443)) (lf 15101305041) (lf 3244315)) (node (node (lf 126455515504802) (lf 8265123224305089069100) (lf 126455515504802) (lf 126455515504802)) (node (lf 50033081294923) (lf 1130491477735243802) (lf 50033081294923) (lf 50033081294923)) (lf 9076870068535266164902) (lf 3178833))) (node (node (node (lf 9887797105876965343236) (lf 327687) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105564995944592) (lf 119853881704506) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698586323) (lf 8559955859918876213260) (lf 14698586323) (lf 14698586323)) (lf 1859763)) (node (node (lf 5704425491) (lf 1026926274868150296) (lf 5704425491) (lf 5704425491)) (node (lf 96114251522628260181950494) (lf 8265096220299510841420) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510321755) (lf 891813892429758502) (lf 6510321755) (lf 6510321755)) (lf 140204310388927)) (node (node (lf 35736342700049) (lf 14227767336) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377215173) (lf 126459138850916) (lf 125908377215173) (lf 125908377215173)) (lf 15504007363) (lf 3391789)) (node (node (lf 96218878664867) (lf 918834384642457654) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388921869) (lf 1103509462792863776) (lf 44535388921869) (lf 44535388921869)) (lf 128108608659657) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 112162400469046) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1130512369530224682) (lf 6376005711) (lf 6376005711)) (lf 7315693613)) (node (node (lf 1187979) (lf 1008911876090232843) (lf 1187979) (lf 1187979)) (node (lf 101717107957911) (lf 7822338327135587500096) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 8560081960708442816524) (lf 1827027) (lf 1827027)) (lf 2023655)) (node (node (lf 85232590957989897410068490) (lf 136347495776280) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389089) (lf 139651667968076) (lf 106115691389089) (lf 106115691389089)) (node (lf 105785658228184424664121374) (lf 1071965575314260038) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293443)) (node (node (lf 15235063971) (lf 17046683688) (lf 15235063971) (lf 15235063971)) (node (lf 15503777987) (lf 1130493675819008012) (lf 15503777987) (lf 15503777987)) (lf 9003074085041039229092) (lf 3440955))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (node (lf 4228243495) (lf 9371981917422762115126) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 138004682702958) (lf 16040714439) (lf 16040714439)) (lf 139654017630382)) (node (node (lf 5436088337) (lf 1008926172627337306) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651826838) (lf 1116998268758081600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2040021) (lf 936849887495585812) (lf 2040021) (lf 2040021)) (lf 2089211)) (node (node (lf 990879889287708812) (lf 900819985864507432) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5570601027) (lf 139652204838996) (lf 5570601027) (lf 5570601027)) (lf 17114587343) (lf 3260687)) (node (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646791) (lf 1130531059751780372) (lf 1646791) (lf 1646791)) (lf 135805324288199) (lf 3162439))) (node (node (node (lf 13422952580) (lf 3408255) (lf 13422952580) (lf 13422952580)) (node (lf 35737416605737) (lf 1008918473160097850) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085524113) (lf 5903624713299868942348) (lf 123709085524113) (lf 123709085524113)) (lf 2056437)) (node (node (lf 1812127763) (lf 125351036780568) (lf 1812127763) (lf 1812127763)) (node (lf 1548461) (lf 119860189937736) (lf 1548461) (lf 1548461)) (node (lf 104576584825608357357961242) (lf 1044936279357980704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2007229)) (node (node (lf 10805829787) (lf 1116998268757737512) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 139652607492186) (lf 55531042086981) (lf 55531042086981)) (lf 17248821409) (lf 3211553)) (node (node (lf 26940786663461) (lf 123156845821996) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 1130500273828397082) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 57731273498697) (lf 3293521))) (node (node (node (lf 13758505101) (lf 94561892663307) (lf 13758505101) (lf 13758505101)) (node (lf 3959873587) (lf 123152416636986) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 6272586616372495335436) (lf 1728707) (lf 1728707)) (lf 2007269)) (node (node (lf 14295408773) (lf 954873077803057176) (lf 14295408773) (lf 14295408773)) (node (lf 140200686117039) (lf 8486484170782192386124) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321741) (lf 1044936279760633894) (lf 6510321741) (lf 6510321741)) (lf 9445881521099733975230)) (node (node (lf 10625756967207516225552) (lf 14630469672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907840311429) (lf 136354743648356) (lf 125907840311429) (lf 125907840311429)) (lf 59930430972003) (lf 3244337)) (node (node (lf 94569476931722) (lf 100062672142390) (lf 94569476931722) (lf 94569476931722)) (node (lf 100344827939109294114897932) (lf 1103489671851704356) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 128108541542600) (lf 3244383)))) (node (node (node (node (lf 1597579) (lf 3211631) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 8265123229802647207990) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1130534359763107882) (lf 7449731147) (lf 7449731147)) (lf 15906480301)) (node (node (lf 1302667) (lf 13422911560) (lf 1302667) (lf 1302667)) (node (lf 101717107859607) (lf 918839884214009920) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023647) (lf 1044936278015803404) (lf 2023647) (lf 2023647)) (lf 206716307161192)) (node (node (lf 10805797013) (lf 819749693805658152) (lf 10805797013) (lf 10805797013)) (node (lf 106115557105825) (lf 9150566961834990714964) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025195727) (lf 1044957171689521246) (lf 123710025195727) (lf 123710025195727)) (lf 3449251)) (node (node (lf 12013887651) (lf 100067101294636) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 1130514566540247052) (lf 44535120453701) (lf 44535120453701)) (lf 1892455) (lf 3162431))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 1130517868967493702) (lf 53331750395977) (lf 53331750395977)) (lf 1007735)) (node (node (lf 11879456909) (lf 15033171979) (lf 11879456909) (lf 11879456909)) (node (lf 136352328261814) (lf 9372062987713613070400) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101239497) (lf 8560036930209727168534) (lf 15101239497) (lf 15101239497)) (lf 893021)) (node (node (lf 990895282853150860) (lf 12214255656) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 14161584323) (lf 1008926170412744794) (lf 14161584323) (lf 14161584323)) (lf 53332689952801) (lf 3227927)) (node (node (lf 56628540153895) (lf 8265060173910305767468) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638012101) (lf 1130494776001740822) (lf 15638012101) (lf 15638012101)) (lf 127008828350631) (lf 3293511))) (node (node (node (lf 352267) (lf 3892510731) (lf 352267) (lf 352267)) (node (lf 11215908654132681342992) (lf 981901273039798330) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008921229322190992) (lf 6493920523659648335884) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056439)) (node (node (lf 14161191059) (lf 1026915279751708696) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956087) (lf 125357748158536) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 828759099465662500) (lf 122610245001371) (lf 122610245001371)) (lf 9445858999802391134396)) (node (node (lf 10671579287) (lf 1026932871938015272) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 9371972933313251541088) (lf 112713432342723) (lf 112713432342723)) (lf 6913040483) (lf 3227943)) (node (node (lf 1333122667527872550) (lf 9371972904725949218860) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 120410416439491) (lf 1130534358689366042) (lf 120410416439491) (lf 120410416439491)) (lf 66527500738633) (lf 3391829))) (node (node (node (lf 112711552835717) (lf 1008900880973791243) (lf 112711552835717) (lf 112711552835717)) (node (lf 100067571941522) (lf 125351439925306) (lf 100067571941522) (lf 100067571941522)) (node (lf 1744981) (lf 8781343810401557757964) (lf 1744981) (lf 1744981)) (lf 8121147495)) (node (node (lf 10256524826167014998022) (lf 1026932871938015256) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 864796144030826654) (lf 8412724216084984234060) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853197) (lf 1044936280029069354) (lf 14832853197) (lf 14832853197)) (lf 17249067233)) (node (node (lf 15100813457) (lf 1117015860944044072) (lf 15100813457) (lf 15100813457)) (node (lf 8412634141899923931268) (lf 139653412798566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 57731139018789) (lf 3375413)) (node (node (lf 26941055131661) (lf 8412580088802280210486) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1103509463061299236) (lf 114912724033677) (lf 114912724033677)) (lf 61030211084331) (lf 3408225))))) (node (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 11068532857727317475340) (lf 8265042165009354391606) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707800064226900869260) (lf 1130511269750145062) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 109412288167125515646877738)) (node (node (lf 253963) (lf 12214951990) (lf 253963) (lf 253963)) (node (lf 1499191) (lf 136347495776314) (lf 1499191) (lf 1499191)) (node (lf 1531274456545771540) (lf 828753600296828940) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 17114800375)) (node (node (lf 18143619768341) (lf 1026943867054456856) (lf 18143619768341) (lf 18143619768341)) (node (lf 1144019320927797406) (lf 1026932872340865100) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14832804045) (lf 1071957878195994672) (lf 14832804045) (lf 14832804045)) (lf 1157564758855778496)) (node (node (lf 2617548835) (lf 1117018059967332392) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 139654620758136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13134568226422339960868) (lf 3522869))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 3288719403) (lf 1008906379203444790) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 134702926594110) (lf 14027448519) (lf 14027448519)) (lf 13503516619794991923246)) (node (node (lf 1695919) (lf 13691347020) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 8265123235300205346880) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967005383) (lf 8191264172823892541452) (lf 14967005383) (lf 14967005383)) (lf 16712016057)) (node (node (lf 12684845197) (lf 1026915279751708712) (lf 12684845197) (lf 12684845197)) (node (lf 9445602264933595545776) (lf 125358553464916) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 140202833862863) (lf 3195149)) (node (node (lf 3020234789) (lf 11543199788) (lf 3020234789) (lf 3020234789)) (node (lf 13490512069) (lf 1130494775867523092) (lf 13490512069) (lf 13490512069)) (lf 108203214782563847118798886) (lf 3408193))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 105560230330426) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502259728) (lf 1130531063375659082) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1007699)) (node (node (lf 11879587985) (lf 1138794) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 112163608428616) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 7453250302382673575962) (lf 1794139) (lf 1794139)) (lf 2056381)) (node (node (lf 6375612447) (lf 7114014760) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 125358956118106) (lf 15235375299) (lf 15235375299)) (lf 15101321377) (lf 3490073)) (node (node (lf 100617059360931) (lf 954857686116761644) (lf 100617059360931) (lf 100617059360931)) (node (lf 15638077641) (lf 1130514567211335702) (lf 15638077641) (lf 15638077641)) (lf 9076870068535266394278) (lf 3342667))) (node (node (node (lf 1663115) (lf 94567328481320) (lf 1663115) (lf 1663115)) (node (lf 105564995961004) (lf 1144030862041055290) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586627) (lf 7453151215494289850380) (lf 6107586627) (lf 6107586627)) (lf 2056403)) (node (node (lf 14161240211) (lf 7114014744) (lf 14161240211) (lf 14161240211)) (node (lf 69823216672799) (lf 136352864600136) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224362949183415074970) (lf 828759099599880230) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14093884496544902398014)) (node (node (lf 14966841503) (lf 1008922871206674472) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 136354475212896) (lf 117111747322053) (lf 117111747322053)) (lf 15504023779) (lf 3195179)) (node (node (lf 58827831861283) (lf 139649520484396) (lf 58827831861283) (lf 58827831861283)) (node (lf 981897982089117834) (lf 1130507970812559392) (lf 981897982089117834) (lf 981897982089117834)) (lf 13282128667113555558440) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 8043699250522946633782) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 1130531060959739942) (lf 1695823) (lf 1695823)) (lf 7315742797)) (node (node (lf 647199) (lf 475147) (lf 647199) (lf 647199)) (node (lf 11437512780695877238806) (lf 1144050653250650170) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 117112149942421) (lf 7453250294686092181516) (lf 117112149942421) (lf 117112149942421)) (lf 17114783975)) (node (node (lf 50031738740763) (lf 1144039658134208536) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028256) (lf 13691076684) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701915) (lf 936856486981271620) (lf 69825498701915) (lf 69825498701915)) (lf 3252619)) (node (node (lf 11208532131) (lf 1144040757645852712) (lf 11208532131) (lf 11208532131)) (node (lf 13490512067) (lf 1130484879725854732) (lf 13490512067) (lf 13490512067)) (lf 125909316706469) (lf 3522871))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 138003608961118) (lf 14966972619) (lf 14966972619)) (lf 140203773452495)) (node (node (lf 3288473613) (lf 14228217940) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 9371972915721065496640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568218308758) (lf 828759098391920660) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1007723)) (node (node (lf 14832377997) (lf 1116987273641295912) (lf 14832377997) (lf 14832377997)) (node (lf 1597507) (lf 14227947604) (lf 1597507) (lf 1597507)) (lf 14967070879) (lf 3162383)) (node (node (lf 125905692565637) (lf 864785693569187884) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035271) (lf 138001058529300) (lf 128107132035271) (lf 128107132035271)) (lf 135805726957799) (lf 3547567))) (node (node (node (lf 13422952580) (lf 3539325) (lf 13422952580) (lf 13422952580)) (node (lf 8781505959783715651750) (lf 13422362682) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085556937) (lf 1103512766159634536) (lf 123709085556937) (lf 123709085556937)) (lf 679987)) (node (node (lf 1543675923) (lf 16644137080) (lf 1543675923) (lf 1543675923)) (node (lf 11585104749883086422042) (lf 116561655005256) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909905947) (lf 828752502127362080) (lf 52232909905947) (lf 52232909905947)) (lf 2105533)) (node (node (lf 4228112407) (lf 954868679756480552) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 14630600794) (lf 46734412161093) (lf 46734412161093)) (lf 123709890896033) (lf 3277083)) (node (node (lf 126456052375714) (lf 981879283881033772) (lf 126456052375714) (lf 126456052375714)) (node (lf 58829979623499) (lf 1130493676758532122) (lf 58829979623499) (lf 58829979623499)) (lf 9076870067985174806694) (lf 3211601))) (node (node (node (lf 81000834017446539126980612) (lf 327691) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 14630469690) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 8781316788803793485836) (lf 14295916739) (lf 14295916739)) (lf 1728691)) (node (node (lf 5704458261) (lf 105560230330392) (lf 5704458261) (lf 5704458261)) (node (lf 106115691372719) (lf 954875278302806092) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241869909) (lf 909828290939273254) (lf 6241869909) (lf 6241869909)) (lf 140203773386943)) (node (node (lf 53330676293657) (lf 1144030862041055272) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571875973) (lf 15301689444) (lf 125907571875973) (lf 125907571875973)) (lf 15504007331) (lf 3457325)) (node (node (lf 783720904639398026) (lf 954863182198292534) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 1130534359092019232) (lf 42336231399437) (lf 42336231399437)) (lf 136904835915977) (lf 3539291)))) (node (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 8412670160794827784246) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 1130514568553513002) (lf 7449747535) (lf 7449747535)) (lf 7315497005)) (node (node (lf 1302673) (lf 12885426187) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 8043699256020504772672) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 882806691430170636) (lf 1728711) (lf 1728711)) (lf 16577781943)) (node (node (lf 14698143899) (lf 139646433312792) (lf 14698143899) (lf 14698143899)) (node (lf 106115691323553) (lf 8265123246295321624660) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913288357932668928030) (lf 936859785516154954) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3318163)) (node (node (lf 11476983971) (lf 819749694074175532) (lf 11476983971) (lf 11476983971)) (node (lf 15503843527) (lf 1130494775330652172) (lf 15503843527) (lf 15503843527)) (lf 9003056068993060733092) (lf 3473723))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 7449468967) (lf 12214681654) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 1130525565012131902) (lf 16040845519) (lf 16040845519)) (lf 131407076245678)) (node (node (lf 5436219409) (lf 14630871130) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 1144019866924957760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843401) (lf 7674755343157132083220) (lf 1843401) (lf 1843401)) (lf 2056411)) (node (node (lf 990895282853200020) (lf 981884780365135912) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 5033746499) (lf 9372062998708729348180) (lf 5033746499) (lf 5033746499)) (lf 17114587295) (lf 3293455)) (node (node (lf 125355399856260) (lf 9371846803936382615596) (lf 125355399856260) (lf 125355399856260)) (node (lf 15638012103) (lf 1130534358286712852) (lf 15638012103) (lf 15638012103)) (lf 128108608413863) (lf 3211591))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 26941055115281) (lf 112157300195386) (lf 26941055115281) (lf 26941055115281)) (node (lf 1008921229322191048) (lf 6051198665889813790732) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2007267)) (node (node (lf 10134659219) (lf 7113867288) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 8412724213885960978504) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357895706) (lf 828753601907441700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1941725)) (node (node (lf 10805829783) (lf 13422362664) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 1026943867457142880) (lf 55531042021381) (lf 55531042021381)) (lf 141302345375905) (lf 3277089)) (node (node (lf 57727112241189) (lf 1026915280154820652) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233317385788735498) (lf 138001058578458) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 57731273498665) (lf 3342673))) (node (node (node (lf 112711552868493) (lf 864785690750451723) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959840787) (lf 15033172026) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 7010456379322219577356) (lf 1728659) (lf 1728659)) (lf 2007253)) (node (node (lf 116558232961156) (lf 1026930672914726936) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200686117023) (lf 981896876067078220) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 1071957877524906022) (lf 6241820749) (lf 6241820749)) (lf 9445881521099197104318)) (node (node (lf 12953329823) (lf 1026943867054456872) (lf 12953329823) (lf 12953329823)) (node (lf 125908377182341) (lf 139653278580836) (lf 125908377182341) (lf 125908377182341)) (lf 57731139264581) (lf 3260721)) (node (node (lf 95668988559498) (lf 12214288438) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082885) (lf 1130511269615927332) (lf 114912724082885) (lf 114912724082885)) (lf 136355080093896) (lf 3277151)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 8412697182392592056374) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 134702523875376) (lf 6375989319) (lf 6375989319)) (lf 130307430383788)) (node (node (lf 1433739) (lf 981896878281670732) (lf 1433739) (lf 1433739)) (node (lf 135802102669479) (lf 112163071557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826967) (lf 7453340366678639755276) (lf 1826967) (lf 1826967)) (lf 206716307161192)) (node (node (lf 10805797005) (lf 94561892663336) (lf 10805797005) (lf 10805797005)) (node (lf 106115288670369) (lf 8412724220483030745172) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862875) (lf 1071984267011932264) (lf 140202833862875) (lf 140202833862875)) (lf 3514795)) (node (node (lf 15235113123) (lf 9371765739143089799212) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 1130534357749841932) (lf 57729259987013) (lf 57729259987013)) (lf 61029942616135) (lf 3244351))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 139650191573046) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 1130525565549002822) (lf 53331750363153) (lf 53331750363153)) (lf 974947)) (node (node (lf 14026940557) (lf 1144037459110920203) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261814) (lf 7822338331533634011208) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711950549) (lf 855785094336987158) (lf 16711950549) (lf 16711950549)) (lf 208915397443676)) (node (node (lf 1302559) (lf 112155286781992) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 123159932829786) (lf 15235326147) (lf 15235326147)) (lf 1585320401457348688) (lf 3277079)) (node (node (lf 88858040197222780681601030) (lf 8412634126500250615852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646789) (lf 1130496975025029142) (lf 1646789) (lf 1646789)) (lf 135805726941383) (lf 3342663))) (node (node (node (lf 614411) (lf 119852807421963) (lf 614411) (lf 614411)) (node (lf 11215908654132681310224) (lf 1026937269984591930) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1008921229322158224) (lf 828743704692031500) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2023651)) (node (node (lf 10403111059) (lf 11543085080) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956063) (lf 9150611991234194735176) (lf 69823350956063) (lf 69823350956063)) (node (lf 120410684874907) (lf 8560081973902582349860) (lf 120410684874907) (lf 120410684874907)) (lf 2089087)) (node (node (lf 12819095707) (lf 112157300195368) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 1035951066711900256) (lf 125907571876035) (lf 125907571876035)) (lf 7181475939) (lf 3260711)) (node (node (lf 1333122667527872548) (lf 126455380754476) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 8043708269824413548682) (lf 1130493677161185312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 66527500738601) (lf 3424597))) (node (node (node (lf 13758734477) (lf 94567328989228) (lf 13758734477) (lf 13758734477)) (node (lf 20669939748) (lf 15301640250) (lf 20669939748) (lf 20669939748)) (node (lf 51132995625029) (lf 6272613637970259607564) (lf 51132995625029) (lf 51132995625029)) (lf 8121147447)) (node (node (lf 10256632915856606773254) (lf 13690830872) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1144019871287656622) (lf 8486511192379956658252) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1810651) (lf 882806693846089776) (lf 1810651) (lf 1810651)) (lf 17249067201)) (node (node (lf 15101075617) (lf 1144037459110920232) (lf 15101075617) (lf 15101075617)) (node (lf 8412670170696942895236) (lf 9372063008604333998182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13134568226422340206660) (lf 3391797)) (node (node (lf 24741897609229) (lf 864791191127326774) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 1130534359360454692) (lf 130306155323533) (lf 130306155323533)) (lf 61030076801067) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p27528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3136019804a9893092414b8dbf18872edc0e54c25905e1cf207dc22d17862f945eb804501aa02cc07d8c250e7a20bc3994c3581261ccc387873d01fd1de6049873704ba1c5e38b8778925330d40188928986b025c3744867808a219a612cbc3185e01142118092983b092414b81ca9823025c5dbc01500951d3e410874e9253092435a8307052e012c36386c10d6a025c05d8db890331ad449589310c4624a20f2c19703ed02360468bb70dd102360468bdd03ca1b1c362881917ff057c09c4819811a2f7411f86b510320c0a3a5c8410e952f7636386c31797087c1118065048a248a5dbc08d0d8e1b0c35a8095012e026418182630172087c5cfc223124706440fb487b907e1ed243cc0930e661c3c3dc838484cb210439841e582b21ad411f83170605023661a86b503ca023461283130606025c13248638d6a056418a8302811b1c3460e808d03f62ffc0fe8863173d219e06a886581261ccc387873d01f9218e01d873f8172012a1e9c15f1a65079e06b810483cb02643868c1d011a08fc61281fb17fe07f45cf803b009506e639f88210ebd02360f28c350626309404681b91b761ad40d98bff03aa30440f38297060d079604686b503ce0c0a046c1e50119079e0dc8dbb049208fc6088c2503aa06cc5ff408d8d6e21ec43c808d0e1a3074333865d012e059c0b1815f02b231345e58bdd01aa0f4c0f34819862630d2386c0650e190f460338d6886031c5c3b041e58d6e199c32e816702c60c020dcc6b70cce197449181b903ca059c180c15f189a2f7426881e7989235f425741e59256247c433870d183a07940f38dbb13b218342af886310ca1adc49186b51262023416b830105fe0c0c1438099049208fc6088c25037e1d74387873307a2024c0578b9f0dd300c402543d18d56310c1e886e90c0621541fec84710310c0661a83091256247c433870d183a07944318865011a0c541898bef184a02cc3bb840f07f906e643386c70d8a1b040b187c5037204e409b80d706022edc1968dc3853204125dbc23f017a09a24d0c76101261c5c39b43018d6a0c0417f47c58d6e1f12386c24503e502366e18bef011a2f740a48bcb037306d461a41b3836600540dc41b58d6a0a6418a82fe811b370c5f7813f010e02146dd89d90d6e018c08d811d023e004c00f8bb7173e00a403587270e1a1dcc04681b503522ffa12cc3bf00a102366e18bef027e023404286b513420c0c184831704b230926e1c13f0d6e05040a18bdd1796312e03187c4987306340df49a1827e1adc35a809f014e2684626853918720bfc6258bdd0236037c5e581430a8e2fba625c14906022f2a61cc13f18722f740a0817f17dd30e635b811b02fe037c5f781431795268635b8151029a2f2c5ee87c581be046a3bbc2590e27024c3b8883f0e5d0ff635b86b5016609643b887770e121c4c39787570126310c62685390a7605d21e9cbdd17de310c02d86c70d8a1adc26889cf134207940898139026e1d2c3a7803901021c3438983e90e621f141e98093066602d461c83fd1895310e35b841f0836310c6be8c489b8336fc6db804a9b7f1ad404b8099060d36f60c781ca9b771b0c33286551b6e01441e483bf0b2536e619683029b6f1b0c3328655006a00dc2cc4db58d6a279a6d9c017004606c26a7c0371a9d1c8e42887231087210c35f4db1818609a2699c6b70f1f018c08d478b8cf634ca180c29918690bfe18080a305fd1c86390878e8e370b2c3c887930e461c6c3be88310f1609fc34f81d70515366e6cd87909b5f06640cd86709b1b0b4c2858d8c8e3f121c3f186a10e3e20ea6d6c075081936ae1a5840c9b5319ec6ce4d939b261e426d3c8330eff211c3bf471d906a1c743d4830c9b4b064c01247a58e461e92373c6830dcd368e0b7830e9b431c8c3d2830e8f13214c3c44d9f8fba211c3fe4d9d8d5a1b9a3c0c781061e1c743d44d9b90a61df26ccc2811ad71afc6b587809b2f09c40de828a8fbf20dc3ef4d958d6a1a1c37947478e3e1d1a3f6c7ed10061e623f3c8530fcd364e42988309b2320dc3c04d8f803e00842b84d8d82f601d409c4d8b85a61b720f7c24503dd07c612181f08fff14fc230c835106e1ffa22bc457013611826c4c6fb0d51361e34182dd05153616009802106f5360e25684a701d13606061804a9aff0f2402845578682155a6bec067085a0d041f34d7b84b61d663ac883f0ee11e7641f879c9af31ad437f8d7785a21b726bac695073135ce3dd85b590421cfa2d5c3990b5616d43384d71814200926b7c5871adb1afc4048d6b906e21220c9c193032a19c26b4c42f07cd013606483c50099359e28184089acb03040254d6381820efc02647f1907e1fc26b0c5030819357e1e3804e9abb10a422f4d5b8d6a2a226acc0c3009d355e1e0804e9aab031c18f826a9aa720fc3e6455780ce10b41ef454f8aae153c36e4d4d80ce0cec6a64d51884e0ec41cc4d4f818a0eec0264d4d87ee10941ef4d4b8d7e0c3442288470f4d35262858d4785aa1b726a2c8531085350e12381f29a831a7c2c08d3f9066201e42388069a7b199c32c861d1a77140c36e4d398d6213c41e784d89a6f037407381369a6b113422a80a89a671a7c3728d31906234be42988509a5b092c0e54d2b8bc61a8a694c67f0d41349e23784710049349630889909a471acc13a82d90591) (ReplayFast.packedGroup 6 0x177c0d1859514592166614870f0d6a28ec4c886550cca1aac361827305961e44429877d106209fc0d181a9145a16542e8871b0d4e28e238dc67b0d3d1c3e35582750e36068c6f440fb97aa1c3c07d47e980c61b1c35b86c104a20cac0aa8db902351e3642387e88e372f14341827513221aac38d82cb0f221e543cd8853106e1ebc3be878d10b209fc14581a9037a2d2c5b882c11b8230a25a5c6ab0dce195433286c317e22f7435b8b4b0a1e12e45af4bf18d6e2d1428784b916ad2f762f585948e371a0c4c886ab04ea1c6a5e2c27513221aac35a8bc5170a19fc38d4bd387a636fc5e3c01300952f1613a86b513221aac165879110a61df45e38c2917ae057c1838249047e30145e28c20978f195433286b50d8609fc0d181a916e61a9c2ca487f8d6a28dc5c186ab04ea0b2c3ca88370f1a1e44429877d132221fc6c38bc583aa09fa5e1c6b714421ad451d850f0972289a5dfcda10f2120d641b88348e6f1cdc0494bb997b21ee45e24b9797861ee45eb47dd908e1f725cac10717ae06d45d74ab7820e0a024e7c2730501218e18489cf10c6356a523c9cf148d27d635a89a513c60b8c4cd49cf8d6a273c16c82e3156d273e35a8a3b05b627fa43fc779061a1e963d2879090c70b744fa485182fe0caa40cc27304fd1f160af83068f7305743e2477984ea0b8c165473d90a621446d4470984e60b2c3c8885310621a7a046c42b0151015e128808d00ae093439e877900661c223bcc24d10c61b1c36281368e7b094402b824d07a6004c38441b581b20f4a046c08d049a218c0da87098d6a012c04d86388dd3058c6e1410f8e7e04f2046c6e9027e1c3c69980131aca1ba4387813f0d6e1f14087808d03761c34332865d0e1218046da86230e7a35f42e789de8e7b2fa40a18bc68e1f3734387410f8dd21adc4e7892b134a0754087873c8e1f359438782991b7e012a39ec9a505ae1aac399c2731bd11c3e6178bb902822eea384c13f17c605040a18bd30f8a2efa374c25101f7023402b8047045a03ec332865d0dd202cc600877900be024c39787090e4a1dc43dc85cf0e1e009c0188035006e2f743868733103207545ca8bf707de01ba399c73d1bba2e62387c0fb0cba1994374808d00ae30043bc8047016608b402f80930e5e1c243b887b90b9e1ccc387875d009601446df80b9050e2f743868b9703b20f246208dd118351ee60598057011a08b407d86c30d6a199432e86550f72012c0288097013202e41db83ab06062f742e3859306121c3443f825f03661cf40ea8b948f730ed46db801701f61ad4332865d00a6025c04c809b1b7e0c0c1cc82b90bf2171a3bcc08d00ae011c11686b70d6a2fe46be8bf1076a014c0288097013202e401a8303173a1ee418480590ef12fe602b80fb011a1b1436186b70cca19742e78c0718122fe403383e707c6005c19d873f08192fe661d898d03aa07645fc8c47181700d46bf4c098d8a1b0c35b809b0142012c00b8031006a00dc5ee840d07ca1ee443f4c0781f6197433285cf011a1adc062804b0022005c018803517ba21fc3dc842507cd300635b86b5081e105c20e842308422fc461f8c3d02ce151429c4bf18d6e35f462280c50762014a374c0570dd202325f5c30904bd2ef60c685a503892e5e0238c390386169460a4b91905e1d723dccc1717f11cf610181fd17e11ba637481590182012c6e680131a651ba6023822d0d6a06d40258097013202e4062830317ba2e445f583090e1a01643bc81fd17c506d636386c5002600c41e9813880af015c0b18299036a04143e286c70d8a035c09b405781f6015c374808d0d6e2ef439e813f028605245f08bd110c6018c699811f014e09140108bdd172e30041f381fd181618044f0405780ae016c02e8bd11802057c60946e981561ba239ec0fb177a3794022808d1bd608b435a80930e661c3c39e87b9180e2f8418a82ff050e30d2603c0451bd637b40838ba7006601441da83bf079230246038c0f0662167c1c64ded9bca03f602280fc9bd71adc20e8421181635f46044c35808a30d2374c0af0dd22e5a6f2c0cd01aa37926f4c27f1b360b2a6f3c8530f2131062d085a5188137466e8887e982f07e40fd870d182d37961e98bd09bc702941834de184fe377e6d3869e985f050c0a48bcc8ee71d9c3b9825a92531adc35a8929185d37760fd8b949877302c2d28c3a8e4f21043934ddb8e26096a6a2c6510d7e351441447238e4636a26b4c05d008e06346b481eb1bb31d6c6ebc8410ecd37560bf832c9ba7011c6b44dd19abe2de26e7c72f107e1c926e6c6c70d8a00c4019813a9b971efc38cc0930e321ce26e4c7330125371e41787b89b8b1d843fc87bc9ad306340e04d5f83c62a0a624c3370719304e69982451737007c0fb492982fe14e23e2c0630f8921fe35a89df13c2188c4f340fb92522f743868c491826023462482490d8e1b0435a805d1ad221fc19682ff06060a1c1538097027e059c0af8bc317ca03ec083804b00662eba43fcd69011a24a46248bdd04921ad40ac8303060e0a1c153887f173530ae01a8d5e8ef302dc20b877890ff2f0c6e2814901aa011405781fd0466017443f8c2b0152103c61a4c2b8d6e1ad404d81810a7230bc4f389d10a1e275243fc06710fe18046154dc597ae36ee6998db9802605ec025477390821dca6b4cc491841)) (q (ReplayFast.packedGroup 6 0xb3e35982ce859b1acc16642cb8d660b2a372c6ad0dc9200e41b88088f93211c41647af908e1f223b6c8470ed91cbe41f872e8f5b1ebc3d6479b8f5e1e6a3c3c7af0f0d1d263d787489003200c40047e390061f8a3e5c8030f951f0640187c09037209c40d4811904e2042405c82710151c564298714902f214c40b47a38f46209240ac7a310291fee3d187fa8faf1e8c3eb47f98ff2208a409c7f9102511a641084688fef20843fb475790421d5a3d9c8410f651afe42786be908b213435f482d908a1afa414c84b0d7d1f6642486be8ca320b4328471590521942234c7d908d1003e38a800e8e231c4400742e9858e052c11882e897b3011c5ec4111828204420f8c06503e107be03281ee985319cc6c443df80ce0f7a040c0610101165633a859487c3019c1f043e580ce0f920fbc06503ed07ce03281f283eb01940fa46f98d6a1be237bc6b50ded1bce35a86f28de31ad437846f58d6a1bd2271c6b709c5139635b84e489cf1adc27344e18d6e13822c9c6750b25166e33a859a8b2f19d42cb45998cea1662249c67709251aa633986a889d31adc274486380ca218a5f7c0351ab12fa60628c2a97cf00dc6b14a6d8dfa1b72417c24d01191f1e30c86dc8223016c06881108f431e0c3b7c8270edd04d60ab8104826704d436d81328f3f055c5f7479183aa096a3b0c53908e6139a3aec7f90f411a7e11a8047029629b434f8c3885db08d40a582c718720bb434fc75d105e1e7a18ac7a30f8d046e007869f0ec1043e5f480630d6e043c0aa8be70235043e5f483150f221b1c362810e98470884610c0bd04d5307600a801f1a66025c0254c1b80c605845fb479180661b1c3628790982f06a46a04c15847a09a239ac39b009d024e049873510421fdc2894c13806a3602607c0651a8518ee123863a97f300d40274b9f80ca1b1c3618b9f03e529d60528a7497d32fa45fc4c098e6a024a5fcc73f17f1301e01a8d6498030ed41cc4bf98d8e1b1409c4bf781962fc621480a897df2f9c0824be99b9a35925f3c0131ac92f961da805280ab00dc02a473f80621cfa5f1c01302092f8629e851297bf0cdc43c4bdd80ba30d25cdc0631736046a5edc33716e12f661178c3897af1edc3e1c8410f852f56032823b01510f8e03383e297a70a9c1834bd1817a2f125e7c6b707cf019c1f347b58f6a20fc3e68446979b26344c8862313292f1611e80a89773052c02d8bb89787026c0538268977710dc1258638977303545d8c2891869083611d820c975714ec28b4ba9813609aa5d3c7cd08852e9621886389747093431c4ba1848e18e239cc73901252e5e3708518972b025c051826896e318041eb4b5f8a7a27d25a5cdcb07151cbe3978092934326840e04a75814618e215fc6a7057d20ae423882b0ca129b616382e8948f0c2c12f4a3b8a7a111a385c097014609aa132c00f0126099438547698ff21da2491c0651245082e0c8820a8f7f1e8c3df4a39862609aa106c061041a07ca516cdcf012528860c881b08e631cc404949ff863e0b124fac093088e354c39742e180ca0b82105c065041607d2494c18f183907a616381e8922f057c11f830291c301740f448cb81b204f2464c255062121fe16d830c90c708ec0fb4793908e1e4a42cc0331ac920760198d808fd3031c13547b98fae1e8c396472b8ed21fe43954767906a1ea238cc7190fad1d9601b80508e3f030c32a46ab818219561e4805285c3065c12181f6823f00ec09d40578d821b1c02b8863148e0b5c08f816906561c7c54289910d8a0b8409e80bd0ca91a7e3fc87148c5b1a7c1e6c6bf1066211c42242e185c61ad45c141e5904e1d9208fc71f00ae2a144318a4705ae264436386c50d6e1ad436087e905c20b8c5a888cb1192047c1958bcd0f722eec1448be1047a07440f280fb039616745f18bdf003e008c0c281a70236278c0f5813d014a01fc3b383e70c722c444208be917de0f3440e862c823f1c7c02b8863148e1b1c36186ab17461ee40aa8d33023e2e8400f8b8f05122ebc5d3831f0396090c5d5885917511aae02b8863148e1aac0aa8dba90b3087c0fe89f48d572a1402b82e30d6a2f5c355885916611aae02b8a8501de1aaa42cc4b505811fa63f4871f150a015c4c880c10cab1b1432a86670d56012c01a80371b6e124c5168a19035203bc5d247e98e3e015c4318a4705ae1b1c36286c10656030c0258791806204f218ac0d9062a34ca38fc05710c6291c16b86c70d8200cc02580c30e1f030419546ab8d6a23841718916862b025c62641b588ca13bc38f40fb847a36f202bc0fb00ae2ee45ec8c29062a2ec447382bb020e06d418f8be6862b1adc5368d5b01b234cc0b08c370a1e29d425c82c0836b1fa461140578d6a03ec17f8991111a015c5e986c70d8a2f5c18a813680af1b1c36181b517ae1aac5ea870f179e069c0ea805717a2086c12481e48e1f36fc01f804a8d571ad418982fe81f71aac07d81a30e6503ee42c86b510fe1c3c3c880fb02be0c1c12289ff0626264436386ab0d86086c4cd8273034e37a207dc9ff062624a412680fa925336fc35b8a210d6a28ec183816717b6143c51384b700a51e4642c887f0e1e27fc4c886ab0d6a09cc165879110a61df44188b4b147223845cb8bd7172a057c5e18be5060e029c4944b4b8d6a28ec32a86650d8619ec34f827f0ba2) (ReplayFast.packedGroup 6 0x1b5c09c81370072020277ac5671de93c1616a861d00fe087a781c35f06de0092780c2dd061d3bfe2b38efd8726172a77dc7030d513be607582829def1f646c8827e9deb17b42c94e9f89e609d41718e9e9de7080c6454ef180ce018c27f84e49ddf0d3c71c4eed9cce1502328c6511dd71f8c2424ee980c20064008806301ee04ea773c50b08113b9627c8ec69dc720cc3bf89ce9dc33b741404edf90323b763c3883d0d413b6e03080651db3087c10c861b1d4d3b5e40587829dab09c41404ec585a601840318ec49da71fe439b4ed185c61e2a767cd6b10313b364198ecb8efe2062764c55f0b013b1e03380630a3e1392762c50502fe04e275ac06700c613ec75a4ec380223b0604a804a9d7f11942434ebd89ea1f6275dc4871d730a0475bc7870fc9362603080190022018c6c481329d6b11b42734eb38022006c0d84eb181f20a32757c6ff0de93ab613582188b5316a43384eab85a201840088065003635e46f482209d53159c3384ea78022006c0db4ea583c63a8e70186049d431acc3e44e9f8d663a2a74ec28d0e431c8441e4e9b88be102274cc2731b313a5e03380631d2b11cc2734e93813e02541344e399c721212748c243032e0732747c23d17ad3a3601e80809d1718440f188431bce0b22744c19d033e19c25ebc18f03990f5e20c8337071a2f5c1eb4e87883a0cdc2d2838c9d0b16941c54e838d021b92740c159015139fe063815b015139f60ac823f1cf70c5c17e4e798bba2b8a73bc5d90ba62b7239ec73d106139d669f869c9ce7157c2c24e7187da0fac6314e6f879a34a2736c4350de139ae24d83430de216e41cc433f8c020cfa734c03f01ed399e40088449ccb019412280a89cc70ffc71e4e6181ca1e3a432c04510c9397e02180249cbb0bf417f824d0a46396e37e86f09cb315b434b86709caf098c168861d00ee087a72ac4210b3e0e1a729c0a70136073400a804e9c7f10b471f4e5182be091417e4e4f842609b605e808084cf09b404c82669c9b36443d4412b865204ac36e4e4b85c634a46988d9c9c93142c03f813c9c8f08fc1834e458aba160242bc5411002215a721c7030db9390633d81b49c7f0d041cc4383850619342c2437986f2005c1c14e3d817e020271dc03d07f60cec1bd4e398fc6211271bc50f09da150271ac60d1bf538ce3ee88070afe192c2424e3188da124a717c2db059938b61b884929c571a642574e298d320ac2713c27105ba0a32712c8291036181a711c3710b3138863ca8d91139d387e0bf83289c3b15ac01244d78a1e135a70dc7eb0fbe121a70cc67b0d41385e12283029c2b20cc3504e1381ea124a708c56b0ad20092707c46d09c1383623984e29beb13bc6fa4e0b8ece0c3a704c17d02f202a2703c1690ab1381612686369c07206c4144e018d7e18f43504dff908609cc6f382ce9bfb09cc1674dfb80be01746fb4df9879a1a826fbc55f0c0d37d623284d88f8b09143e24df3808e1ef46e383011b9200140e04df180be10743974def80c202ec0544ded802606c23aac50b1b1a0b4c0548061027105c60b8875500d537ae1f183e706763582410c045104235cc07f4de98cea06da6f2c5050279328665485a519413776120842b0c6d04d606f81348a5714ac6e8c47309c1373e30e840a9b9b026c04c86389b97167c3134dc5847e09a26e1c0c31aaf00dc6ab4dc188e613e428d84e0867f07ec19f4dbf84d2029c22d4dbb812e09a22dfc5b90b7e19c26dcc5090db936de0618db5878a014a6d0c33d06f50c76192831d0db9362607b85090271361e248837e9b030ed40274d7f819609aa6bdc4150e5d35b60b180a89ad308fc6104d638a92060a18dc31b0db9356e34886fd0a461bd26acc163047e0c4c14c82fc9aa713b43ec4d43848209a2699c6ff0de5312628386dc988f08fc0b38bf6988b0cc41c2482f82c620ba0b9c17300da1d56393875498830cf41bf4c3f838200341c342a985520a8c3384c3d84e60b2261dc8191b360b2261cc3f100d90f061e08050842f03f42da8710842b085c10a86dc986f0ce41bd4c2f845216846bd81c087131d8c3df8388974f1cbc5d34beb837e0a1c5f582fc8c531fe43144bb997720bf2615c6ef05fd2f6e3778306977b00d40254bb9849a1bc25cbc5a316e30cc41c34a478d221bc20f3c16303cd08760a480d501f9086610e86d9043128ee6b685848ee7093417e433f844e06243b981ea867b0cfc19e867093431bf434885230de1219e42288010a7d214e0648458909f1d7c2da80fe856b1a9c2fb42ad855a198c15a484d9b8a0e1a425c0d501fd21260a68866908f011c4d047098cfe1c22176c04705d907a602e81e89083105451d483f8456291a41bc05f16e120b602f8bda904f108c5cb4825846a2ee2411c0491779208620d8c488e471ab43914809845e35a2399c6b30e651de635987788f171ab43c546e78d5a1b9a304c6af0c11181e35786068c0b1abc30246038d5e180a26bc6b109ad134e35884d2837f011c0df406f80b201ba0f5c05d03d5044e02d8112822b016c08a438980920e221c3c049070d01ae02c806a87ab017c1ea438580920e121c6c04907190e2e024838a838b011c0e241c1808e07020e1c047038503fe02280fe80db0164036407180b201c21ebc05f07ad1b8e35686e285931acc16444d98d62136226ac6b109a9))) (q (q (ReplayFast.packedGroup 6 0x5fc78748c785e6231a7d5c01f002606da699c6911a653ea614981ce9f4f19b42e54fa584fe193c2424fa38862091c31b4fa1886e059c3778538910706344414f9f8a5a38327cec6fd0de93e6e7cc8b6f0c262c3a7ccc60f0c1a2c227cbc90d11fe0d544814f958d2e159c2e24adf818609aa56dcadf1cee2b6a26dc0e709b53e4e0c38235037d3e4623684e29f1f15bc0124f8d8b6236aa0f8c19703e13e2e07384df0f1d3e2601783a30afa0d6a7c3c0df0dd118d634a85c48c6718cc05386349f0b197c32b86650cd636bc7c1c23d039927d611580b713e93e06309857e9e3719f42ae8f1b0d39381e2d28e069eff142c09e4f7d89de11942424f7989de11947bc4f55830e3d52733ce670a853dd632c8653095d15362a68f7482e302b40b84f7b80b2017c6444f798fba121207ec143019e03f27bbc20300d53db62848f6c825b04b436e4f758aa21b727b9c0ad00d93dc633584929edf141c7b6c46b09253dae34a84ae80df080c0374f698ace164a7b3c8390d450c6e190831a8e331c642224f65830e06fa7b1c1e31a453d863c382849ebf19bc33184ae9ebb1a746d382809eb706344234f599dae161a6e9c22f1ba53d5e39e871a9eab07547454f539bbe3b5275fc4ef1d7d3b7676e89ce9ea320cc3bf8ed49e9f1a7438a88309e9b1eec6e385b51b92000c07e4f4b8abe18342c04f498ace16527a3c5f90bee159c2cc4f4589ba1e3a2e6c77f050917262e6865f0b913d0e0a18c509c5b11ac2838e2c9e8319ec3714f3f8c3a01fc2064f3d85b636a279dc8331e731dfc13f4f3783522062771cee30d4530a63438c289df71a3415c8efa9e6b1a2c3544f338c361b72798c0ef09193cbe76b827e909f213c0e24f2d8d163bea724c2d51c913cae3bf82809e4f13fc36e4f219d6e273a78fc8471ddf00341c64ed38c36166a763c5670b953a2e11488469cbb13fc09e4e57830e381e11b81c08ed700c43b54259806e09626d5c43507312f4e1248bd29a8f0cec1ef48c78d261bca26dc4db0f1d229e6d781ca9133134408a484b8292212a448c04502a21cda443c475068e19c2441c22f0389211627e83d90a551dae05c804e84af01242d2805f0c02063412b81c1108a1d8a12bc25703d61dac422c7a30c4d095e12b8ed30c4d1e5e1bb803f0b3119e60b780779c161a8a00ec67d0cfe1bf46ad89a10a46093400e807709622a0c44889f714c618bc17d80a9150a12dc527867914b2114c72e46798c8218f427b860f1ddd01de275850309f2188452c8a6f1e422a1200ec67d003a2de46ad867f003a28dc17d80771132356c4d0824d0c5e231c05485230dfa190431e85051c1212c42ac8b2f096e114c7038ae5161e27841a786171c71007603b88991ab62684126862105ae148c37e867d0cfe190c31e8e8b003a28cc4438a23133a18bc7908a150a0619e40af815900fe0b5409c46798a060bf405486098302114c2ac401d8a0a356c321863d05ae226474580771342188433e801d085618bc21889df169a3c84585807f0c3a359a00ec6790962356c17d86430c7a0b5c44c8e8b00ee268412686210a461bf435a86370c122114008801d00c2220c45b8f21114e1e5c6e7861d089e0dfc33a8d46908b19e435a86fd1ab6148c4d0824d00ee0bec31b86090962190c31e82d711323a2c31088451b56395c72ece090ab1395e6ad89a1049a381e0548e09017e35b26d5c9d11e42270a6b6c2d502723794457c0d90f1d211679387978c8218f42ac8def1ace1014305861d0696211477589c88c13019c1f38d7d07c615b423a84af01520a8c22986710ab21b446f78dea80ef22646ad89a1049a188416b85230dfa19fc32186410c7a18fc27c8e971c1a3704258810d02be0f2c21882cb0f2a1e5c3cd87930fbe206c35f87a70c1622bc74586090c1e078470382f31ada15640b4830f154a26c454f80a9090a01dc6d54e0785fa267450a8e57015122be291867f115e2acc7578a36915f356c27c85231c1a057c16b86fd0cf20c247038e5c913326846ad82d70a461bf433e867f0c8618fc35e84eb096222bc2638e0d021a0b2c3cb879310361e9c44c8f1f1c0f35b4703830e9adb19e476384730a4638344d08dc10862356c0af84b1049a154c6b684af068202a422983e09adb26842188d5b049a1ad433c80df054635b422980bf1e4a19c436a8de501ee005c1f04f2588620d1c1f048af849a1bf479284f109de2bc450d88af165a0bec3178f299c123c3c793c45301513c9612686fd14462d3458d88b705f618bc27b80a915f2114c791ce091e1d3c8631e863f079e183c78ec8291036180a558c8170ef922666ad89a10a4618841268f1d11323abc17b8a33110e18bc0548a370302180c1e78a1508a63c3a44ccf1d1ab62684126862115622264500862f05f602a45598a490c0618141e783cb03c62a7c4d8850308a601dc30e84089e3b26843108d5b1e3e0bcc5548dc11e3a2aca78fc9a10c42288c6e08a371e3b0f2c3014f1b9066201c2bf4f198d1e1bc278bc46b1e171a643384d778c263c2a3f0c7051aed1226019805087070d4c1c184890c96193c2c28ed705010e0e3f087e510161e1c1c14f1586a63c4e2af857e9e2319043218eba9e1f14142ac4eaf8d260bcc7574f0d88e6138471f84ae9e170d442ee857e90a31b6436588509e1305647324f078db2) (ReplayFast.packedGroup 6 0x42d61a58f7ca16713b458d50b186de165a857cb2109ee2c0a856c6ad0d5e2e12855c42f07c142a627a8af0a14f159c69c50a581de3afa77ec6951df9428e6968634a14309c46cc507d8ace165a69cc3930c692bce28686f495d72bcc5754aef8d5e39ba0b8c51102e1271e3ff86a0937326e430b860f138d26e65778611137102ee09b813b0176020258bc4651a712bb600a802306f52bae57684f509da2baa576caed09e22c5a7bccf7920f9427e3208e389d5319d47544acb957e13d45654b518d5e2d42700ce010f0e09fc32486431bf1427684087c8a1372cbc30889c89f7f142c30c807b1f7d42664bd85e315b1425e2858619002e01ec1ba9028a12b09c433f828a968313cc2778b40a12709541864e9b80c2019c04a80a11d352c762768b1ca12303246a24a358cf619fc33e8a34a11f10bc218903aa11b025404e81831b11380641e8e00a1171a8c41a8ff50c921f62507c4f509da283a814d0290815422642187e71a71421e19d83e0a10b2e0c30889e6a0df41bc30786111385420e21e8ad4a1032d3c30889d0a0ff2e0430889e4a0fb41bc3078af8a0f718444ce507788c6193c83b50798c22275277ac6191de941de80a8492942328742788a10a0eb064c0d844d9821a13625a8c6ad0d622d42839c1a7160d4136358904ca0e31f243d383109adf06ac6b7506f961e185c4f0506d86760f9281dc6fb207541ae5b7861513c13f067e0863d0c923b82834c71b1a833504419864d1e71419e3218f2e95ef13d42768af6a0cb13d46fc505f834e417a492c1ab03522492831c6970ade19c2497c1ab035224ba830c66b0cc24182582c12309252bee58284ed09ea2bea5a1c2711dc1287e51284ed143d2c1658284f116852a9e21e853e9533418c54c84f1154d418e27684f5152d41860e485cea0bf19ec815505d81d63b527e0cdf90fb2190c7e04fe78d42068c7f34b0d8cf619f4586505b834e25da82cc34b01d6124a82bc2711fe9415627d846d008600fc249471d8e3a1a72829c60d1cea3c4a81ec25120793bae30a87c89b5b3bac4064921835606a44904d458a1636b2243c0ef090d15de2bb8d44a0a30d4c242504f8cfa37e2826c4651c713856138882b1c29412e1aa8e3295e713bc27b84f315e541260778ffa92d3069c4b44f1581863c52823ceb90919411640987bc926306a4498504384e21a1438a4e1d8b3616541ba8e1c9ccf05bc73350418ab6068c2ca4ea98d323aa281fc1ab1e773cec694503d82d20c42742c5dd1d0940ee34386f0a06719f48194f6183562c1e138827e93af3d8435f49bf8c1a26fa4e0c9d70c2a184c4e049d793ae185c58349bf8c22183c4df50378cc2138a407c80d101e1e1c3f19037050540e6128821a9ff73c447fd50378c9e122a1a3c3470ae139160d48e44a06b10941f050338ba61a72818c341085a0f82741c6231d0540be30687c89e7709c479d4f1d8d5e157c3068f1c9c4b1a5433848c19c4a2302813c6b5204d40b6212845e9303178c2ec8980a0573f9c350502987ce109420650278d2219c2812c02107cd384e28383731c25408e1688e429f8b0b647e250218df63eca80fc2dd1f8940767a3859aa037007c01081f7014e0f9a7fec0a3014a3ff280cc10d1bf9405e010801701ed40560758280a02709c4141501188a202a2807c0ef05011c0633987010db906d607781b49bef18346fb500d8c9e09fa805c43b1e7d4026075810d0275401e37e8f18a00b1bfc37850038d2a173a7a7c6af0ac219f47a750018d261be274cc6b31d311fb63f68df49b4f273c6d3871a9fff10c41238ffc833f067c0c885949ffb07dc01183e69deb0da477a4ffb8d423ebe419877f0fba3eba7fcc64f090d3fde064845e9feb3cec3514ff390661a8a7f8c431110e0f9a7f7c5eb0ace3fba7b4c5eb1ed13fbe34485c49fdb188c5b04feb8c462cb27f4c105095d3f9e2e688329fcb11dc3384fe388ee04047154fe18c461e2a7efc1011fbb11dc0744fdb9c9a0c42655ccaf195a07546554c178bbe305a7ecc017036d3f5e32986dc9fab03bc4734fd384c6088a721c6731c853f4605181829f9f11843514d9b9bfa366c40c473d8e7a1a827e6c3690b313f2e021840c9f930dac2064f519ea234a27e3c7e50f0e3b527e2ce0b1a513f0e1ba81af0b313f066c882809f7f0dd4206473385b61cca7dec6ad0f9220cc38d4fbb847609aa7dcc92304453ede419869c9f6b123475b8284875f0ebc2e785f29f671a1c37a4fb18c1a2c9a712c6af0c1a38927d7c4870c9e0a026ffc6b31bfd38962af8e249f531ab433d8df8879b0f343514257844e095a6b6c5051ad939ae2508e6a9c971a0c72547098d661c2278dc5d31e353dde0598f769e2f02dc12f482182a220826e5c4211b9530be0ec8c2e80df00ac0374f15847a310a44cc14d11313a163068f149cf319dc78b4c3988423a12420c5d31cf120fe0588c3889af13b426b41e9846207a241bc0b5108120b6059883e883b107441b4827883220b20a9c153104d208e11988229f0b06647d44f7380523dca79fc50b1e7d39ce3068e7297a7058c5e94c1581863052463c6ff118d136e0b084da9c0716b47c24d958df636526fdc05b00ba37f2103c2071189220621b82470151081e6fd86af0c162204414805900ba1dbc10381a710dd37ee357860b0c3623047018dfa9f5b)) (q (ReplayFast.packedGroup 6 0x3040ab8182a36f159c2f58594a36b065c12181caa36736f401a8099009546c601980f6a35f03040c148158b42395c3b188150bcd46b66f983871d1f001c00688469c07380c7478598a357184431351a98846105c29f51a7808a011c14751a589f2147c27151a384960742833c4fb1f3d35066a0863f20cd35066a0869ca3431044221519fa26a12ba8cec42f07bd1fce28981130e961fca3bbc0b7082a1dda8cdc52d2239344e2d285a11a2546664c8812f8c1e2582096c12f02593e261f58f8897e303140b38bf0a32f106419b8384a32b054407f518ba3161e9a7c8c4fb1f21464e17982c095e70b5c5794e73835239ca8c8c4f31ff5463e16c9188a31b13d43e4518b8f26462613982caa30f09d414551858a12362a83bc77f0d6609cc38a87c909d641da8c1c61b1ee216628a9c24721df3a240fb4f938b86446208dc18702363e4a7bbc0291eed3c5e1168f1681fb041c07e4dcf80fe373a7e1c60d21dd3eb63828fac9e2718747e14e238c1a3c4a057c6191c4501be057806e9f671bec7d9514989f2452287dc4ff21f53d3630d915294e31ab4538412b85a604aa424c05b1091101e0228f4c880b101c36b8404a30316944268e069fb73f6c4e7517f84c60984054517d8dfa148c2ac517b89e21f628b6c6fd09f245b27d9c6870de209347d951798066013a8bbc68f0c621bca6eecddd0ded45d60c0916e9c17382c34e517387b213828b8c2411cfd45be17b82f50151214637e82f50de60904428516d8a3e1562808d011225d45ae2f18990a2d32e043078b12a2cf088c110826103ed459628786e69fa701cc7e9516380c2019c205516180c6019c273515fa236448a8aec66f1c511e0613982db0f01456e330866301d12a8605c8080952f15a41b28592952b2a5454b84f7154145662cd85950ad20dea826c4ef20992af627f8abca2af1704338515585a605fc6f24f7990663de44dc4acb959613cc27b8ac288e311b4238878e97ff385c0ac8bfea2a715ac0d68594833f067c0fb4fd181323f428a8c1550f1d453e09e813901b239a28a6c27b0f1d2af674b8d71004929065208abca297056409950bb8d3242ea102c1e30409452628d8e0c952b13bc2788a94a28f078c8948ab195621812880c1a7220145160fd830c94e31acc3578a8894d31ac43598a7088df0d94237849294ab451453484f114a9451627684f514a52a7630b86111539450e0f08c3c9fcb1a547f251418d9e04f2779c2db2125336667c8ef319b144c60339130a27f13cc4b7513b8d6e44ea49fc93f09ee250289ec2c5055d44ee88d8f0aa1f7046487d5139847607ca785c4731e151d863b084e488b3025c22c51378086164a41fc02d107d44d60ae80df020944ce0af878e9bdb007c6f6513186760092892c24503ed1e063c0827e899f1e4c41584cf059525564aa81a71365389e12481cc93d344944f44a8f8d06389a520ca8f05b22902897c2db061d44068498e4d103135c627f847b023235c485584e69ae313fc88084e307c204646b8512d822e138a74ec67b1d3a3862501c697223619c24fcc9f9140527ae16d89ea919305bc4644e6789ea399a895c1a71b3544a60d38818a24f026404b8302a24b2e140f18a8ea2471a647f2511b84f2446a890c2950ce1447e25284990ce144762399100a23709ec012511984960732698c67b1a61445e27a91169407292c1718a02a22f10f42a151158232139a1d2c43d0749444e34c847704f619c2888c2731fe9443e40c8a66a21b01fc773510b808203da4fcc2dd05b627e2884c4ff022e139a715c1031c551c062828700a20f036c06e8670a20b026c0528182a207058409c4dcf8a16373a880c4ff09c10d2623a8348a15f3b3438d50a9a15e13cc85450ff8d4e343a87ece09015201cc6b650fb88f6138a87cc2d500e6098c10f50f788f20f8287ac2410de543ce34a85c69eb33d6413f4d778abe35da878c67b0cfe28fa834c1ab20d1181e0f083cb0c0d43be2af8602a1b710c486d45d58baa2dea876c5dd0bbe255a875c23f060943a633d8b5496631ab43578b30a1cf2c6c2788af0888b1ee422250e589de2742806c78720191f9e3f38842a1ab17844ba445388a6112c0544b0189e22c02844c6af09e24222833d0670b013e3e34a86710adb15b47c74f2f8c2a435239ec67b0e793b26764858092cb13cc4b24e739e5e39ca86ac1ab0fb2200e4018d91050a09fc075864d21aa124a69fc60d1a7d3a561e58e94a1c71ee42204f67816e110a31ac66d0c693b264058f669c2b19fc70a4d3f8d3a34fc76450e19d6e122a86fc70f015143761aa8353158d256e4ad84f112e1436e03380a89fdb3fb45b4500f84e2403a498c1ab12613676086813690af215c6ce50d981de3fe63ec8d990fbe3fe286bc4f301de275a835d06b0c2218344ec50d586961612859c4f321652c6627984ed1631434e0d4892ca1a312d458d50cf835643367978ec8900b1d244024b458d621abc5a250cb818204f2864c6b10d5e2d3a863cda32023393414045a7837a169a224c449202143160d58ef69383030402949bf937e2702861c137027200e407b48a78496229a860c2711d7142fe07790469a631a8469886e488b3029422c50bd848e34ca1f1c42f07c542ee23a86708fcf1f9c26a50b9887a2b3a85bc0bb007a04ea75cc0ef1d723afa733c43d1ccd) (ReplayFast.packedGroup 6 0x95c63548138fd21e8e18f8c5e8bcb0cc44298413070a15f419887b70f663e242f28c668bcf076c4ff8c5c8bcb1ef440988530bca27fc2188c5d0bce167c63785a318b2092c6e38ec30826012405b87a3018202a409f81591b9208ac63045e98bd20e1a4ffcc5f0bca09046aa45e597ce318c198885318de09742cf8e5518ba1ef460988132412179434d89ff18bd111e05b844690a70e7440fcbe718c51e8e2ce805f18ce017462d825d1f4631ba3c8c1fb0f211c8e14e8c5e8c5710841c545e9a08a179a288c29718bd0cce19b833318ca318c1d5805485bf01747ad404d893e3142006c0c5001a0e6c5fc400d801a02cc6038c54801b2fa46368237084216942a4800d103e18ac3ba80c504a246b412f813f05be31842888b8d18d6460421483371cca0134633454983b207546368c57049e2fa4634424f84ba302c63641ef99461f42006c5a50842371c5c88387001a381a026c42518ba316c117818d0b4a07045c887750ec61e8c21086210376019c062803517d231b4315804d18c2093c41686e1015231540ad8c6a809b10840f78c6b07ee013462a43f78166051c42341ef83de01342f48c5484af10642098c6718d2019c5f841ef844e06342d181d903821d8c3df805d04ba108412b81ef18d2319c059842918aa152461c839b073e214c1fb8c628c4f1c8c62d8dd30ec61e8c313860118ce13746be47238866059c73280c118aa050c3914511845207642d08b8d03821d8c3eb87bf0846211c31581470a223154223838b18d231941d889c0971b06140c6912518b527d6210842318ca215624d8c6a908f16840ec81ef00ba001462d8c2f048a07e40f941ef8452011c4238ddb030a06340fc81ef18b5205e1f483e08ff331442568c6a8e4712b462845e9827e050c0a08c5118a6037c7a2425d845a02dc2098049074248142f48f1703b2076c62f8c5918ae301c4948c5518c2051412e8e55065e001c19b89f5174e319c29e83e9215631aa12ed2050bd23c5c0ed8c5718be301c62a81d918b224a46308145016e08b412e81f9082601246e38dc900ba07c462d45e98bd207640ed8c5f18b2315c603892918aa0c2c63045e9a40a167c1d0822d016e104c0248b8d04b61c8c1c387bd1b8e204c3fc87d10bce17a46e5862b23563d9c22384f51dd6210c42a88171c6a372416f85111b511c8e11680b7240a096c2cf83a108260124003838b0f7a371c40987f90fa237242f4862b23563d9c22382df0a2213d439152058b3e0e8420987751947371c1c5484d893e31aa411c82318da075c6098c56904748641cd8dc318c60edc1e38c6519461694198884d1b86318c061805d046e011c2d2882308420cc4143879f18aa317c6ac8c6100a60e6c1e38387240a31a25fdc5a5066210841c645af9c4246222d4c5af0b512abe1d48f8c948b0b54039813c948328c455782d9150127f652089fd05c62912520c2dd05b627ca250c4a1092e19c24fcc9f914812fd66948a3097272fec5fa83f1172544b627f912c996f488c65b83ef18d1488e1f883eb18cd488600b8398a3430fac8d0497d835225f23dcc7b90885386e19d837e80172194203800b0709134e2328e1b09a5487e062917893d70b744f5521d9242254290dc0c300a948660618052a113183c8444e2588d6389290bc4f71bf1223635986af111922d630c88b4a42b34a46c98d22916b141c1b8916291431414536489f916a2284276889e916b13c427a88b4a42709cc75c47618d6e028404e806700c61d82908c011012a013a907c2f31ab5352630e8d48a02309cc808520d9b8e465a74dc6191d360da48b1520b85a2087a7d3c6631f4d482662b857d18c5481e6e38386a40b1efc8eb4e1d8c323872901c023004209f2900c6190b253dc628383711ee202ba8ffc22117aa088a73ac5dd1ce947f635e91e98bbe47a286fc2d521bd29b635a8a6c967b0f6428e84e096031874130917f08a60f646b34af795ee2c0459e4a478a5a291a8fdc2db231644ba8fcc3551c45416e0608bf89e73201c79c864d0b052496492905b13a547de326827ea1bf45fc86f51eb8c2a47aa8fac87b0f61382e33f8e0a8e2702dc38951f38d2e0ada8f8c27303c60b3a8f7d0f320060e4c2fc51ed835242ba2d3c6850b4d40e616c8d23061a078481c4db98cee0b546dc51eb8356350287fd0ff1a4138ce7198fb68b9f19c42e78daf04920a840e551e9835235028f3c61b1b65479630d8594a2bf457c0125171886e45c28f1c6910a6e1bd2390c2e30cfe176c8c387210e35461e0de9186a3c314f40ba50698dae1b6409c4f418cf618548344e858a1e3d0236dc6d70db6087a550c031154139d673a8e84a3bf0b8c13a82c8974710dc5d151dd8c32166a8edc0d901ba138a8ecc5090925332602e805b1991475e0a280b50e7147563198637086e1bd28e9c24703ed47468e88ce31a0a075467a51d1a3a2076c0eb8ce6a3a333740ec8cd6a39f1bfc8b786f4a39b005c02745d38ba647344c945d3a39e174c4c249998352069c4cc45d38ba626328e7c5db0bbe2db28e6cb750bae2dea8e5c5e116e90a7e0e881cd053e36ba8e4c2d30271471e0cb85b30399471604b80a508b5470e13a82caa383273c4d34c7580ba016c63a4ca3882e10846514713845a1c4c78b51bf820e317a6dac0c51b6946f601a81b7036246ee30d8592a373)))) (q (q (q (ReplayFast.packedGroup 6 0x52c02d82310472316402382ab18120064048840f054f0a9c05443ad971e2e2c20a841f18ca16fc1d68daa8557006404880ab02ce02a42158c688337037c629823918b200640488c6f033602ac0b380a918d2109c214842518ca31ac63384d105551c8e0fb8c5a85573a1c4278152833731bc06f8c53029608e462c804700b608c41558dc91b8e128c6328bfb033630e2155c0e101be108c2108c6b1b06319211cc72304710a9e0628c688473007c0e54231996e089400f81cb196e08c46378239182108c665b8225019a007c494842b086a10dc2188c6918ca31ac633823103a60a1c3de82a718a246546b99196854f007c65b82250462074c5c78b8b01c60aac1538c6122a62f82118c9290c5e16742188c67086e31ac21a8c65196e0894066801f012207dc62d823118c20c1c5e9828710423142494ccb7044a006400f8091015207dc62d823118c207344ff89289aa316ec8ab4cb798b208bc62d8225188b007c0fb4c43a0760b0a5afc14716bd2f9613c906120c509ae12080a904d610dc7574be18462316a5d3c417047237223d1cc650f46167c1e48c6c8f473194198841307360e1c6e387d1106d151e6318c650662104c02480670736059c048842f174e31bc2a38c5501862f9c5e28bd5047e316462d8c610b4a05149038bb68a8f024406385470f46060a5d3c091085e2e861208be6947328e42ab4b97886a02441208ec317cd224611480b30286061c0e0875f06021fdc24d8c6b082a224429e805f18ce35f451cc4c70a250ad62ce85a318da0f2415a4237849a030c51c404d98b2061c6328e070ec62e4418087bf084208dc2d280470bca31545fd838d18c6001c01b8b9718d636d46348167009a1cda5cbc5e518aa051c6e480ab009d0236120808c8eb3090431b43bb880e0e12175c091044a08b40b2cbe718b9055e0eb81d918ae2fbc62e413f8602220a048c09118d204fc20a8c6b02ae126c632413f82ca0eec0488c6902ce055c63282eb18b204fc04b83b517f2486462b8f5518b908d611a800887770244634816705d6316402d808918a605740af8c51001231820b3c0b5094d05962ce815718ca0ed40ab8c65014a025c8e6839882af055c0b24163873a31120abc09118d2104c0b38c5102ba314c02d813f05d63164023815718aa02d40b18c61046a37246e381c387360f241df8c6d172e318a0b3c09118d2070c62a80b508260bac62c8047027e025c3ac8c6102be314c02d83bb02ce37246e3838b0f3b0e6c02941678776024463481c318aa1d64630816718d614f420982eb18b204fc0528237045e08a46378c5b18ba48641cd838b0f761fdc28b86df17410eee1758c59012e0eea3acc09118d2070c62a8413016a0bac62c8097046a00241ddc5a30caa31b20e1c2eb0eb102460488db718b902460e18c6d0bca31541758c59027e076411480b30f3a0e6c1d883bb18ca318c2d18331235a0e24048479d85d631640e18c6d03b2025c027801700262fe40e18c6d1a9e482404e91c51c3a26120e1c3c702cb025c029409181220bac62c85a3083e070c635816502ce31441448c608bd302cc253c5e518a90bae04b865517ca31bc5d3809718da0bac632859f0bd10bae5f08be5014606640e685e70d2e16f462e8c5f18de08b42f28c55050e2e9c09f8b8f17160a5c1498c610ce20c2c41687710f3a0bac37084a718d530462888c6097cb2e9c04b80a3182207347c9859d0b6631942f4cc6d0096014c01a80370736318c9048db5066231a420985e8974f2e9c5f0c0970146310a5d3c0970caa31b42f38c5d03b62ef462b484f8fee1eea40fc4a318c9204e0038c5b071a167474847b3850e072a2f3c0c30096179462a8ca318da005c0138035006e48246da8c6318da31a41d185e518aa030c02983b518ca104c1988ba70f6e1eec3d987f706b60fa465b90ab07ca31ac2638be08bcb17944098c650d5631b46038c570bce20566da8c68902703045f24791876247346a8475998b21aac63680c10eb231bc3c88c5d1826014c0258c57073600dc0eb920910291d6662c875918ba1e463558c6d03b217963558c6d018236d40298c0718d20ed462b85e518c91d6612088128bcb179440f4009829e011414480051b9230d45c88009038900160018005109d02de05b82250492091462c8c5b049e152462b8dd30eb21e425a5c59d07360e4c632804916953556112823d047e3164630818d051207140dc884a9947050c0a28c51054e31824ffc05d0b86319402485b318da02ac04d80970132025406280c117ce31a462a8c5d0826089c0fd81db13fe376a617c249171e2e2c00f80e5185e19c4891869503a530be00f82490b7614440e94b5f882a2d7a1d6c3ad18d124a662f892918ad2fc61db85b71ca60e625f3c0c301512ede02e82311b910cf619e8e5e974f0e1c72a859d0b4631bc62c8bb722312e3605b839d0fa24682208c7bd082101360a1804c882302d4024841100be1c7c62e8853241a37244ffc147028601346354853844a089c114822d18b631648e38c6e8f7b0e740cdcc63006e0e6c028413583aa061c1148413009202dc04d8437086231ac633805f026a31540a38e8b1b92168c6e38c6d232e0e746ab8c62826b017c209804910a6465c3de8dc7060237240df8151029a0a1c628813518a506665c58b8f033606642504257883e) (ReplayFast.packedGroup 6 0x3340df8c3500ba0b8462d41bf803e06fa0a5c11518b2007c0a582370bd2317411e81bf837e16740e6423798c208dc2d48c65019a038c628814b232a1d0c3df8c25022a31640a8800d18a603940228231003e30d45db800718b60e34121859d1c52074a11bc5a918ca03340718c51029646543a187bf184a045462c8151008a08c411b8c35176e204a11bc00d18a6039c5c78b8b0bd2317411e829f0b3a06fa0a5c11518b20a1c07185a90a1a003462980e7003e3dac0e7411581c6314408a82890472318208ac11518ba16a4632814b18de169411b80e318a2054411880cd037e001461a4239822a31742d48c65029631bc2d282370a1a02441438c5f0626310c182423781c63144066823b047e316c630828909d246520a5c11518ba038c62881510462033404882410556070c61a814b050e0a2462a8e7b18c1070e00f805d0e45052e08a8c5d04820aac0718c5102a208c40668865186a46fc144823718c104560718c5102a216a463280450462004c2f4811518de052c0cdc7390f7e070c028414b803e052a08ac5e901c631440a885a918ca08c42d285490229052e02e91d318b504566f98e8f0719003608a800d18de0064048824105562f9c0068c6f01c631440a4805b0b5231940228231081e10c4215873918ce31a43df814a822b003463780e318a2052402d85a918ca01141188c5d0bd208e439c87bf022a10c42158c6718d2052e19b87bd0709045662e85e901c631440a4823100b6011411c87390ff6045462c819b05123184143814b001a31bc0488bdb18d60c1c0718c510292008436f8519098e13444ff423981c6314408a8c5903360a24630828718ba052c0068c6f0b523194048841f17b631aa0cdcc5d029616a4632819b18c2095c62e85e90839066e0a585e9022a31640718c51104a16a4632801901220a9a0a5c5e9001a31bc08a8c5901c631440a485a918ca08c40668021014e09341238c6118b60a24163819b17a61072006c11518b2038c628814900b616a463284210296003462e414b829616a4632811518b216940718c510476355462d414b8b52319408a8c590b4a038c62880910472052c2f481bf18ba0a24630874d18bd052e2d48c650842045462c85a501c631440a4805b008a08c439b873906021efc20d8c5d0a92052a20dc0e318a2045462c841b18be0a24630823901221d3220dc5a90b6a319211cc5a918ca108408a8c590b4a038c628814900b608c40668287186a06fe2d48c6501c631440668019012202ac0b380a918d210a42128c6b1042319a08ac01f022a06fc2f48f8318b906fe0868115037e007c11c841c837f16a463280e3003e1084637824b037e074a08ac01f022a0eb61248511039504561d6859d18c2106c63685b3022a16a46328c6f0b6b108420ec0e318a2016c0a480cd046230d208ac5a918ca31bc21080e318a2052402d804504620334010801f050e107462e85e9039646d43988739014e316c3a587bf058e045426383e718ce0cdc1c6441b821a16a463280e3003202442e887510496106c153c40f08260a9a20dc0e30b5204342e8875104960aac628814900b601141188c090b6a106c4254751a2b618d42e2866b01d11d3618982fc8b5316a41c9801300a11cd6062849b18d21054635463981c6314400c8091188e032c6308bc5051231622d4c0211802004c04d8d8089d306e4441441d847a106e00f87b285d308c4066801f186a08e614381ce837f09ec7ee419b8ea21d743b4874d1722063414481e9037e095417440e381c602645e3400d8bd216947aa8c57049e0034634414b9dde381a071c81f01c631bc20e80190122066c05480ab0472316406f8c5300b608c42d284210bca31540a08df31e3d038e071819b0c71038e00c8091033602a4055814b18c208e462c804701be314c02d80e30462008436f86ef18d605344278c670836134460487f70a31107600c819b0472316407180e100422e3c5c5816518da107463283b30b5510760a58c610472316420e84e918dd107607080e3033600645c78b8b047231640b28c6d0b5218da0cdc14b18c208e462c804701be314c02d82310032026c20783ad0336107463284e918de20bc21b8431113231a2274c54909d1107611c8c59075a311462d840f0136011c06f8c5300b608c4219842d086a31ac6338c6f029a134439c831506670ccc20e44e998be356462e419b988a316c06f8c5301c6066c6328433085a10d463584e918ce31bc268860112e5066e39a8c69047231641d68c4518b6103c02380df18a6016c118819b18de10dc218889998d6319c0a687bd17bd066e0c6840f01be314c11880131c0e16943b182df0f7e05340cd8c6b066e10bc6334735875a311462d840f0136052c630823918b2037c62982310032109c417842918ca31bc63585a5029a0b7a1d6c1671029066e207809b0e6a0e1a0a5c0df18a6033400f819b075a1d3c0a5843708622264635414b875a1d3c0cd82ab01be314c11c8c5901c6038400c801f171e2e2c494859d0b7e16a46328c6d02ca1c8c0a58231019a008416382df17a7045420c84c713ff0f9c6334165812207640b249298c6e066a44ccc6711320b1c391484f87ce0f8427e84e2875b066c15580df18a6052c11c8c59008e016c07180e10462008460483ad18d6213c20984ad18c9213e0cd80df18a6)) (q (ReplayFast.packedGroup 6 0x371c63587d10a8e4684633404d800a31b4026809b084e10b46348c67010a3174047839117de015463184051ce241f490483a31589023e026800518da021462e808f076a055c7298c58811f26342168c67084e31a404d800518da0e445f7805524121014738907d12b90216026842d18ce017c2f28c55086631ac0a3842718d214f40b3840f013608b4042898d10da0e4438c80551ce10216128809b014e001463681d903b6316462b811507222fe2026c00518da3b0c006804d010a31740ec81db18b2315c01a818f004a0ce41a191bc810b01340028c6d1d860bac2f28c550122030c5ea8be7178a316c11f8c5900ba06344118c61008e055c628814507620a2463481c502ce2e445d3404d9d8602440268c59010a31740618bc4810b013462c81990bca31541d68c61028a0c2c6da8c69082e31a4437886d0e25013676182eb0bca31540268c6b028e023c630814b18ba17a4042882c82970134635808f18c21b842f28c55028e108c76182eb0122030c5ea8c5b1ba60b7c3af81670fee31a41d88bab08bd023e211800518da3b0c2f28c5501220fdc62e823f17cd013676182eb0bca3154026808f028a0504630862718a501360028c6d1d860bac2f28c55009a31742f48085105a31844fa8846810b011c761800d0eea1dc45c88df10382395c633818518ae0d0401a8024809b3b0c175809101862f545f38c5b047e374c630875f0fee0134144808518a101366e9875b0f86030c00680910296054c176804c82a70c246e9875b1bae063416d88e103f2099a0a5c00d01221a7c026cc530f1e131c26e833318cd002e2f28c55001a20b463086e918bd002611484130742168c22387d11b8e2e4461f4005800a31bc0048c65076e3e3400b805080130014637871f18ba214c6da8c6902ce179462a817518a2050c0228413079200248df87651816318c62b839d001637246e38153032e0ad462c400b80ba21ac62d81d518b216cc74840098bca31540ba8c511b6a31a40b3871f18ba214c1e4841302860134004800a809b1c7c62e885302ea31446da8c690826179462a814302ce0f2400383bb00130e743b28c62800b1c7c62e800518ca36d4634814b18b2152402640059b6a31a420b86210e3e317442981670bca31540ba8c5102860edc62f81c318b2074c02e805f00b6316c6338c531c7e1674002800918c2126c143823683a721546da8c6902ce105c0ba8c51008a1c7c62e88530bca31540a187390ff60edc29e871907d2074c51c8c6683a736d463487651ce1070e5c78b8b0b6e2fc47c28199068642ec0e7417582ea31a41e380c500a505d62f28c55001a02440ba8147028231ac62984ad18ca10447a28c6682eb2134251841502ea31746e18c630336059c632839d06621ed41c241bf88622e820bac00d01222e3c5c5817518ca317c1db8053020a014404d84ab052a005c2d5417582ea318c01b83c08337179462a853d109905d620985e518aa059c1ce8331093e31ac29e8c5f0bca315400686e918c20e1418587bb0eae05d20cbc413073a2dc20a5c3c90bca31542088c6708261c7c029825900a2054c62e809b18c6005c6e3839d0fa2205c7b3404d98ca097463683c90296093c0268c568297097463683c902961dd46e381538826014c12c80510132318c00a839d066207342ce83868297179462a8f17105a0c246308c5f052e0afa09fc5e518aa104c21b8c6b0f7a14f4223413598ca316409f8c57026a31bc12e8c6d0792013209fc2290092059c207824f18de10c421b8c6718d6017c19b87bd10f2051c253411598ba17a421a842d18de319c0e6818f032e315c62d81db067d038e2d88636819b041424c84a5224102de19c8aae810b00340488105095a0a1c63586e102a60bb42638084811b06640e640858f1e314a00cc0cb0119003601085a918ca00346298019081e107c20c8c6b18ce13741f34019894e02140e1811518d6052c00c8c590b5231940718c51008a08c400981430335021600c8c590b5231940718c51046206fc04281d318de16940048c61047e091462e8c5b0a9202dc6e98c690ec61efc7438bfb18ce35346314085814e006462c811518d616a463280e318a2033404281670bd231a462e8639048208ec07f8c6f18b61d042d2813e83a7006462c80e318a208c4066824d048e318462d814f05122f720dfc01918b20454635800d18a6038c6288231019a1374633805f037e074c637824d18c2053c5d841d3837e0034629811518d6137463384c7003231642d48c6501c6314411885a500120f5c6308601048a316a0dfc0a7022a31ac0718c51019a02140b385e918d2317431c8241047603fc6378c5b0e761f0c0e94019803206fc1218c5b00ba08c411e8c5d0bd2038c628824918c2053c0098b4b00a1074e0068c530b52319426384dd104e319a0dfc019047a31742f480e318a20924630814f0486316c02e82e880330454635800d18a6039c07280e318a208c4066801f171e2e2c0a5801918de35440e181d3050e30d40a78c2f18c100660df800d18a6039c2d48c650042004c00c801f171e2e2c0e581cd140616b463685e704ba31720dfc11518d600640488c6908520314054414b803202440558167015210a46344115803e045462c814b04921ecc0df42379ca21f1437f8f18837f045462c814b0492038c62881510462) (ReplayFast.packedGroup 6 0x6fe29d81be8adf13e459e454980c22f42221c5030885097637e825c8a8f13ec7074521878a487a28cc05918e905760ae8c4a899f1acc26743af875e17e228bc2d122cd144630690cc89d3004c6b844d18c22433a256c2f52179129e35b8f0a894b09e483144438e0a1822216c03f1b49109e11e8e7e87f700f419d83fb06f910760af8e64883714543f887528807140c30c844f04930da420141d18492074211bc6a31066201c41a8fc120b208da20cc4f506aa38ca208d12f0ece3862203c17b0659093e37f824e87ef1a148c343d78322474a1e3c6891fde3b1c7a4824b1b790f062b38ec7177617121ddc1c903410ec62818a6c875b18746dc43a181d636721cfc567015d0e468a78222871713dc82543898cea3cca09acd5b026a26821c3cf1b069640cc419907710610e165bd862317010d8627e861907b60d8c20543458a5e44b21a1c56f03ed0cfe0208d86866f031c0c14333808212446c280f6865f0ac41598249000d093e12786f4860b19fc316430185ae1be2176c6b304ea20aa175c41308850ba630a81ab100e1dfc16fd1f70b010b1e7668e18857f13cc86c42b5821a47c2155c47102650a9e86e8acf06a22bc2150c4f5154d0a563778ba284bf09cc7ac425d8d1e149c12dc62f0de1095e1b491dc849f1bfc194832722e21bca0fec06903fa3362123c68f0de9090e5dc86f484730b641718a92807304e401c8136823f00fc08f42378fb219142bf4231a1062be2006c00d046217744c042318baa2dd2115c521225907060d481c10509089601a8050840738442cb41ef835209cc6f041d986aa39ca0e9c3551f0107162b385ed2161070e16a813683833b5c2c141bfa1d2007459f40918122325464281fb1921066e36586d9064d06662278d60832f2be43098b46830f05843c741858e0a0b4c70f41758f4209fa0b3c61b0b3105966b5907282af078c8ef4153804a349c1b091d882972d0458e8b2282871874886413f8cda197c1574135849a3a0207dc2d3065502460488cfb03fe337a048c20303fa336a046c6cd228102160af914a809b02d46bd400d95b62104573400b8a7a145a004d1b501f60882003cdaf03990016042859d000e00140a98c5c800b001c042859d001631940268c6f000a31b47618091001231a42158d4f0152318c1258247073e0cc462c8c5b03b20e246e94009800e02142ce800b18ca0134637800518da3b0c04884130742023412580a9086204fc63387d1066e481a003c0850b3a002c632804d18de00146368ec3001a2e3c5c580990186031462e8c6908260e840048c590b82001c0ed8c5718be00d46de818f052600946a8833d065e0d14631838718ce371c5c64007810a001463680c318ba0314634800b18ca0e84209859d000e31440cd8134800f001463680c318ba0314634800b18ca0e8420980850b3a001c09ac1ef088d001e042804d18de002462c85bb018a31a40618c5d015616740058c65000a31b42f28c55171e2e2c29d853d18d6001c113822b18b631848da8fa105423c2a003c1430742104c024813510f61cbc0038386826b050c1d084130ee2097c0b78407071500260058c65000a31b40628c690742104c0618c5d0156026c04c80850b3a3b0c2f28c5502ca08a40a58008810b002c632800518da3b0c2f28c55010a31642d181350132026c05580c3018a059462e8c69001208a420983a10297066c7a191ac826b002c632800518da021462c85a3009a31bc76185e518aa0244046814b18b9023662c800b009a31bc0028c6d1d8602440ec808d015210ac09a8c68811b001463681d9001631942d1804d18de179462a8247049a316c630808d1ba5054e0058c65009a31bc0028c6d1d86179462a80910297006412081bf18d202a4633816708260e8421b833718d60e1c29e8dc70fa211047388115806e012a042c04d18de179462a824b23463a4488c8bd71946316c00a8c57009601740058c650092001463680ab0186031462e8c69044e07ec0ed84131bb5002e0268c6f0016021462c8199223102160028c6d009a31bc5cb8c5d010a052c62b81db0bca315408a87d50e2e20b463087d1172202642f480910452061c5f5414b806a0ed4028411580160014636804d18de2e5c62e8085018a31a42f48435022a3002005c00518da01346378b9718ba02140628c690bd23b0c006859d0b86316411481d900161dd43bd8b910fae07040c2818718ae00d4012811586720d046318c6707464682005c11518b601346378b9718ba001463685c318b20764114859d010a031463485e90bca3154005825b18a207e40a5889118ad052e01a8a20822b01346378b9718ba001463685c318b20764114859d010a17a42f28c551ba62e443ba800b18a2050c39a82de810b01346378b9718ba10d40028c6d1d86179462a8091015208941258247049a316462d8c6103b20634042859d038202365c88775105902162f28c55009a31bc1268c61028a091c62d805d172e31740028c6d049631640ec8047044a17a40428c69105a1dd43b88b910e5e2f6420a82890ff101360028c6d009a167c63285a118b2167408a8099011904560028c6d009a16742cf8c650b4231641da808f809e394c9104085818a1e42026c815009a31940028c6d04ba317490c804d18ca0014636825d18ba0e840b385e518aa0efc63181970f46))) (q (q (ReplayFast.packedGroup 6 0x1ef426782ed1cee177c17182750cf61a847708e9d106620c407787930f1206e484a42ed89fe15e4171867b0e363d5c41988310a1a1e4c3c4877923be0434271846305da15742af85a1207e15d64049094899f293c2bc87bd04ea2b7433d864d099e2b5423284ef0ae91ef656e8a4f0af21d462d089348af30b2c57444cf8596282c33f869d0ea2293c26782e315d1133e56782750cfe0b2c5748e4b15aa1a7441987dd1efa13bc26785791f791d46419878d0fba19345668ad309de119475f8f7d079a1ef4075834b0ea2136628584d892771a7438d867f14191ef641a88330c9a22443e487bd1592212c55f475192762b7211cc75113f61d4411c8a428ea31d4416c89eb14192e3674481f4958713c45614b8b8cee46121c3c55d0cfa0e1a562cdef043128e68ea86f285970b2c25a881715ba293c57386a310661dfc79b89569123224451c8ac496e314d40544b4b8dfe0c5c3dd43ef87de0fae5a583ed07d6325a5a5cd0d07e232621f7cc9b1a2e0fbc6874b419d8645ba59ed1330f1e14a47ce425b8d2214d412d4189831204ea591c0fb23260cb258ed13323c61e3a579c78f23912b6e17a90fc95972c1c76a81a3158303ac5574abb85f216f23b1c2730ec52abe724903d108d24a616a892894a3023412180850de9190e611821a87ff3c8c70480a9017e379204ec09d014602940af81590c863c8c1ff906891e70d544794a398c262b1a49dc61513691ef627784f71581194628f91a521ee13922e2c52d0b890b2e567893b0d6a194452782cb0df619cc6a48add15b226d430a84f30c9a1ef22e2c47320420bdc757868721f6466c08285c4927712e416547719f5a00644324651859619345678ac7112212e456c82bf11f1190e05291c51e450b2e1658ae68aef18746bc42cb927614b416545758aee15d42bd865085970b2c5678a3915ba24ec3268eaf1416190c56c84f3157639ba321c89d09fa110c4ff8770859724ec2968a4f159e24ec51c84fd15ba19345288ad909e62abc50586931596190c2398f9f09c22b9408683cb0c1a3c7442186211bce0b2a565c817159e24ec5278add1472294456c84f30c9a18b455dc60d15c92abe548864d1a520b64419883d0f263bac3d68d23136a2a9e18681e104a23c12528c6fd152222745288a0b0d26220c7ce82d7049a0bec229916d02d201dc006825d1e45294600e8d2910661e4c8c7810d234a118c572855f05d91dc628f8eaf0ee128e65678add0c9a28e45658ac715ce0a9c4488a419c7219046fc4a398c9a2b1c573801d1122485a510c52d1d5d27fe347825d239d27f630e9022883313dc1aa84190c7e19046d68f8087170e2c7db49f5a016150a2f2c4ef08ca03bc2f28486930307dc8e982450de5136616a807f1b9e04ec1e584d892772b3c5278ad5242623e2494c61d00fe0882203c923043d0c0612782f7108245fc20342cb86020b2a453ce610ce122661c58ff29123184c56e479786ee1e5c24948838a3e396a3b8c6911c1a44d4786472b81de1dc4140464d8d66293a0f4c68f048e1bc416b8621059219343024189a2a204f2035c02b03fe0624035872b03d122060638fba90f33adc809435986620d62435c1a31e75219638282d31ba9092630c824890ab13ec71848538c3636e2427c51b1e19213616c91451a45212e358917a8ebf09c43af484785aa01fc30e82228e030b5430d87008833184c20c45778aee38e2420d16f049d20be33e867f127518d633686630cd219bc2e588a70c69039e1b492008177039c05d482d8d7a3ed2413c56b031e1652412cf7f0a161b6420648239862205e40b8821a1da2b7440fc5e31309205e57391cb132507ee0fd8c82902b0bf480283069027023c11247fd80b2017c63c47fb93ce095455d44d384aa27921e7c3cf09a51fde85d915e8b7b1bf48bb45bb88f611e401241eb947a2ae416c8a8a811f00d4025809917ae0efc0c7808f0b6616ec8de408f8b7a023c0f545bda36600d4025809917ae063c3fb81b683d700d4025809917ae0efc0c785bd237906360c6822f03d51fe67f68b628fef17b47ca43b788620f82047c3b717e216dc011808f013207323eac06511011f1633b8c488f8701140238cbc8f7f43cc34a8dae8f7b06ac76747bb8de645c437a47b5826604f427f91328f67099c68147a38196117a1c2c385170d1e4630a861313851dee0d188188eeb1a4c28f8f9c861f043418747718efe1d0a3b3c2d9177e463a3b1c2d9218d1d7e33f8f5c8ebb377c4e7475b8c863caa3a8c9eb14a11d362f68f488e730b6c39c474b965e183c57847438ffa1e9c0b78da315e61502187d18b061d1cf62b085a68e7709341814739861e1d9c38d4737950a183c52c473581de3b72399cf211d7d1c8e336832e8e2f09cc0d485108e272cd42798b688e1f1dac3b28db508191ba65c1860d16ed1a7e556860d156518e6486860d1225189e25984888c13041c65f460186ee12cc02845e983461cca2f3cf2509c1179675b82828bab0b6c39e45c793fa29022e2d031095d0876331865b0cd219bc87741b9a3860b2410e81b91ba5170629a8e6c8b6b19b433186690cde3a2417091d30b8d16b617186e68717184c1c545ab89e64142269c4ef09a516a633b8e248b4b0b4c38742058c2208122d0c5df23d9167e0ad8d6289d3007c274458385a63f4a0b1c41302c5) (ReplayFast.packedGroup 6 0x69c79d4b8f813a178c4108641811e17445c7864109e613dc520801d0d4220cc41e87930f5a24f479d81a31e92186454f89c3109a2962520cb63155628a44ea8bdd14ed19065f58a410cfe28dc4ce86110c8238025f5c6b30d5e2a125c7c08f0ba243c45388a410d7a2e3c79d8b430346120c7a4861917d52e3e047893c94831a8441987dd0efe159c6fc860b0b263d241a581a31f49027604e89b5011e282c79d8851834e255a320c1a314820d2c83e409d97e220842b3808f0ba202740d18f3b17f228dc4ce86af0c222e3c320801d1c7213cc514409d85a62fc437f868f1042023c76185d120fa3d241a5860b0c32413456b825d003a214435088330fba30bc27b8a1515f22d0c28f80eb0dea02741ff4c2f97c22902611c6af146d30465728611136930060478a0a97f73cec5054bf1811e43c45f881a3171f2e3c79d88e297f30d2c1a792011e7628525f8c8210ba2023c7a486190c1641f41a58beb94e243c452086a109ee20cc50a8b1513862c3c3c9815714b12f86323848497bf11cc7c74bdd83c648525edc2710cfe1abc6948f3b1dc220f40d180eb0f5a2abc5848f99242d0f3e07783ce97af19fc13880ef1dc12a3e76a8a8f020e407a5eacd9302ad1bc635986af13490f461e886f08bcf19ac28f85e711052f4e16a838897a30d8c9004bb79d222eda5d3c96d0bb62cb23dec03b007e04f22b7c0251c2242ea216c693147215bc379408f885a12cc047456f84960ada047c42d096e023c5d387bd12da0f0682488d88393425c0d8408f885a0f0434986b50ade19d476185d10ace0e4c8898ec703923c0c0474bc796f2183c5854bbf89ea13b457c4bb98a5a13ec7864ba181e603d4101493b97423c94523442d8bb20f0434986b50ade19d4761856722262ee423584a5085a0d9449d442d8ace174483e859323ce10b25ddc37124012ee676183c1177e2eec07791911ff6426427b86fd04ba2aec55b801d0e6a2ee452c4bbf92da178c5674bbb91b2178c47c4bb98a461bf47944bb18d5e45ac3264ba18a5a374255ec675094e15ac55e4b7d8a0a1c146c54a97921213cc481498f9226184446f43c1931e12c41e04a8389ee2be21e0ca970bb60f045968b7d0cf6176c488873515050f0654b856f1742186c2f1856f07822b3c47c8ae9136a03bc82f4ba18ade17442b38a970bc60f0456788f915d203bc33d8fe70b292e3e077902a952f2a5c2ec84b7131d2a5e54b81a3177d037606e910a952f15bc2e88f490c32182c4b0899512da13dc7d4498f952e17642598bb103462a5c5d08bb1006a012c04c8bb90d360b14609873f03462a5c5d3856f0ba22644357898f033e482c5c74bb99762068c54b8ba1152e17641df8a971762204c5d3856f0ba226445dd86af05ae04fc4c7859297632a5c2ec83bf0ade17442cd860b152e2e9c5d8856f0ba2166c3058a97174e2ee2566c02315992efe4ca82c71291263e3058bb1131d2eee4ca8bcd1a612ee6538898e959b008400b8db30c362b325dbc1cd047a086a5d8c5db1f522df25d5c67d16f9263e7d48df90cfa263a5d3cba30bb62cb42798b60971f2e845c747bd8bb6244459687bd16c12e8e4bd84f312d92e862ed8a83058e2df25c7ce0117073494496498d96f218444ef45d98bb2255c2ed8ae28bb3178c2ec898c95c32e0c3078b14952f15bc54b83c18ace1a5c76185d107263b1c0e4808f1e060f047f1408f811e165a54bcae10ade2b5c33a85d10ace47940d78ec30c362a5c2358b8e972f126c1e04ae18ade159c34b86751d862b846f68db315ae11ac2168043171f043c501442d8cea3b0c2e885930d861b5c2164ae18ade159c76185d10b2a41f43618ad706ca16a413c893a95af1a6c262493b8ace0ddc49d4ad381e64762566cec30ba23c0c70885929593040415b473b82be1cea563d11b1cf10ac633682b0957f08943b2859a8563197c15982b1104e389a55bc69305f614a437a4a938c264632521c4f90db9283600980808e131acc3844a09a2ba001a503c46b095d28160bb82d309fe045c4fdc039010247221a2c473068927ae0bb83288a5f11cc2978e2a938f0b4c72e49b78cee1adc2368670927719dc6938a02854b19bc15284ae926b004c03c87b4912319ec276850f138d212627b9048885b10b4249456f8d3615bc25b88168adf1a6c2b785df102e25ec259896d0f7a2362404ceaf086e231a2b7c69b102e12dc404451d9032393443f43dd8a3a13842b78fad07ba40d2404cb590d36205c48687bd09662c9a3dec4f320911d4616d8d308e131abc53e46e785e202a22bcc1431e7e010c70d447588ea3e3a2aec4ef08ca43844e744cf85aa118e03f850b02710b260dc8ae6845f0b8c6978de70dce143411791c284731eb4557422f821a3e420dcc81703721424165822f05a6293c11c82c915d20b8c49d8f57106a14343848da71e82043407589b51f2204ec03f8ad51122212c56342c98ea22832145ca0509ea281a11cc2d30a120b2c5708a0905c61c6c3848da71eae20ec08680eb0a1a200409b8f9102d205fc5698e3715ad08be0dc8509059608e456e893b106620c43bf87930f12293c505867f04ea470c164828d0516043411784631da23d5c2118a911c161c7455b80b31091118e33f8a931eba47ac70580eb136e05a40e142ed8e0a05fc07d41b995ce2b3c527857915ba)) (q (ReplayFast.packedGroup 6 0x27433f869d10661dfc5838ed5034603ac7b8838b1482318c410438b8a1218048c1402f8962254c284800f013a19fc34e88330efe41cc4d8802f0e223b54583837101d6068c8c1402f9556003c04e867f0d3a20cc3bf86af1cde3b5458384f501d6068c7b88a9e801f00bc00784cd164d00be258802e801f0e2c04e867f0d3a20cc1fe88071c463d2c30688310f121e4c3bf86af001d0e2e556809d005e19fc34e8833100e388c1a58f4b0346157c30683fd0efe254430381a90cfe1a744198807071612f44a54469896617e2069c3c90bf100be34d80d3098a253401741a580a61dac24490ca81a711a404e867f0d3a20cc40386af119212cc4a7906b01a60c147a581a509e624924a7ca9716763ec48f448c989662e8c577896c88d3027433f869d10661dfc403895108d223244a6c50900a612240608a44919312cc234c09d0cfe1a7441988070efe25441fe88c908d22a8a464cc6912990cd607a80f31c21034e04e867f0d3a20f43d688330f26034c19a89a3128a232453944cb9e7e44c40a1400f9bf23d84265800e929b157c306867f17ba12cc60b838b929e0e2c4a64bdd8abe183460b894b929a35dc4a5495197ba254483989ac97bb24847a54a3393ee28cc51f82db1d05286647189f7143603bc77147698a1212cc2588c5915ee05a43b48fc5203e28625c7cd8f204d26ae30789aa951f1abc33f809d148230fc21a8611131e318c4d34a49966a2a3c48148ed91e21cd452448e18c2226c23b4c69109d20d148cd852d020a3152388c60f153d133604e867f0d3a20cc3bf900f1219132e3068d2910621abc33f827108fe37e2234c09d0cfe1a74419877f201e23b219acbdd05b219e44e941a58d5e0274182867f0d3a20c43c4883307fa1e4c3bf88071c463d2c7b0800e805f00bc5c740d391ba3d8c472402f88d6027433f869d1066201c711834b23b203ac7a8400f805e38d42af86af0cfe09c476a81a51c2a469c19a80d3001e1c443b48469099613347e18df7231e08cc4704b718a6e2dc2634c60d18d130be30b84f7069e30ba636c60f11fd31ae3078a1498d334fc2af905318cf068c632c34b0c0d318e16c867898c317047354ac39dca2b0a152c663054916d632d85b4801710540054c5d816a31722eccbd11c39123e2f685d881bb123c06e45c18d2217022cfc0c90b3d13a601084e8956f1bf455b4bd18ad22f423fec05b0ff9317e36386c310c7088c362c863044100c600986c70d8a1adc01880330311046e3578ea2808f011c08d41ef8bbe07ba21ac4f30c59038e21a80e28fe705343f943c78bd60f1a0fec25103f901360a3804c8017051c0054c5d828e478262dc6b31d9d181e49486071b9d31663b5813c98af0b644d24bb189fa2ec4262407d802e01f4020902898ab40c45034c53813a31468648c4b95d60f321c0c041070123ee1a9835111f5312631788408e2b227c1e6447f8abe414c23f8714988f28a42798a1a987f2a9450d8b2f13922f745314bdf8d6e3a5c5ef4c35965613cc5ae4bfb94e20f32512ca1709e6289258fcb19163d2ec6347839308e62ec25edc17f0a0a455406c91c881771b5c3618671220e02ea26cc34b09b12cee5b78aad17b62c9a4bbc4f312ed281604b8a049507176469690a68bc713bc541409d813a12cc2f14a9795de2f5c54b4aef97ae18e457789129587147c5614ad18846024a561c25d0dfa401c3188f228c7f04648a445e38bc630e42de8bd7187d178e047809d0ba22b4477a8b3b21522b0c5fd8beb1bf22fac04e808f0ba218fc33f8a37133a27dc2f190a684db08441364ad1974e2b445eb8c3498872fac3e447c58c161f147cd4c3f91b2177c4864c39964e177c4b64c359222176c46c4c1195f230063078b4e97f73bd4561906e977f2d8c3078b02976314b48cf8e0c972f03ac42a4b439bba0caa568c08f15a224f22dec08f145e177c49e4529889a11548b789ff0a5216f469a4b3d885210ac40a4b3b896e0272569cd5b1c0a2682568c5db14652b0e1c98f4d0ace428c2ec4a7b84e227da515c67f0cfa28aa31ac65b0c69296e35986af128d289e3358ad31c21286653d84f514b51efe51384f3143119061a2847321f63fa22f3c03f0049176634a8efe813b02742ec45e38c423a922d4c4f109ea2cea145c2d50c360a2a0dcc4f903710a2e423822300f245620dcc65f0bcd027604e85e3011e1a6c2e88b3d0371039634d81b8813b2ec42f1869b011e174404e81b90c822fec3df846d0d6e1a6c0dc86410516159c33b86950b52480c274827d1b5e064c7d38f4920621b648cd80e48f7f2efc5618ad081cb1a6c0dc846b0d2a19fc28486410ace19dc5a18f3b01d6068c8ec8f49216e2e5c36191350b52281c072827d20621efc88e8a751cc12fee5fd85e30c9a30447374bfb8bc630025fcc46b1e5d2fc630e87c4976312c404e4b8f96de28bc4ec8a7f17ba2ab22f1c09d0962178a350c01d21e10ad676e86a101d620cc09b8793056919062b38bba8bc7178c04e808f0ba219042b38bbb127a26445d8909912c219fc097906490432fac8378a59103f13d473746418bba207a04ec8210ace02742e88641167b023c2b391e503462fea320c5d123ca068c04785e31e7624f204ec09d159e02742f1896c876319d430c83b084872cf408b851f04850276410809d171e023c50589b50c82) (ReplayFast.packedGroup 6 0x2b823f0c4ff0d6e186c33a87e1001d11362268b170cfe31e258bc44d162e003a226c09d19461134837867f013a1bc421ac9c9086a2752226c69b001e34c41698d230a3e1132698c00f1a5b05fc38282d30d36268e16089a2962f05fc28282d30cfe027434e8ca310661f743c689e11386272458b89d09a570db466f4d278c36160c33a8b7d1a4b19940b38d5723c9348e0bf916d13ea345e1608864962f2c5c1d08ebe9a2b0b8c8b24d0d9e223ebc34e4cfb8c8e0f3266fc5ed20f9336e061822299970b5c7584cbf8c36088a65eca2914ee08bc5b44cb78f923ef43578b1084fb09f46314ca3834e415a4dccca313722bc44258b1a99473df457c8ad5185e2742242c48513723ef459a4be197c21f220e3ce91038e190a3a8c7511549290e7608e1092bb17dc2cb49278e0a290a3a0d07b146d18a631487408f231e44493861712b9229e45389a689bf35fc26f81429933275427989c889a7134c4c94c9788921032508ca11132106860d08670992b01940308095013e3ab2648c69301460bec51c41a18342349a642d06b0799320e2a2845305f23e725ecc73f1826087a304c6930c120ada0c6cbd91bb206324adc42b08521bda269c4d3157119061b1838a8a533634054435d86ba357222ac691233614b4320444d9d8a05fc37f8fad0a5211542268a0e84db00ec136495992b2256a63cd06f013a4324575862c914f185c52c45378d6a14dc26d88a694a7294c4c24c758dfe0bd48bb4c6f8c262bc252ec6131429294e309896092b313b427a895883a71a7431688330d6219143598b45100e29740e98a52987f30fc4f24c6991be185c47f4c6788a6359a631c473204d31665c0860d16e9315e7d986368c8340c43204b8f88ee2e3a543c6b30d5e2a1a62acc0f0e1a1bca61fc6171625305e299912c97bb3df457845018a0223e23a8cb3515de1d445314b9794fe18544d34b4394b213dc5314a7389e629ca59dca7709e6298a58fd0b3167e13bc59047f38c261afa06ac0d50fe52c6611580a8951f44d409b48f5951e2792479c8f511e623da57fd02d08152bd60c48081012e1e3a3fccaef09e61fe2577cb351fd62cba565c6b71e4d290e35b8a42954705446654a978d9a0c948e44a7d94fa237a547c61516e92a0e4f28b8115162d9c51e8b331d3e2e1a53ec615121929b61d984ae949343bc10c4439887202a2520ccc11a120a246784a3383fe2792183c097060d151e24d90310a8d289e4d0842b15a5286625085ca88eb3f9423a8024852b1a5414a84ae942318344c247b5811a1ed41954a0fa2de2d0a280c909087a23fa1bfc5010fc10106020837e93eb032c6df49df9abe277a4f6c4f90ca126c621e8b128b9f029c6f14295852a173a2d1cd1519ee168c68f4805900a042a405c82910160d4c2bf864b1c71268e19683291c8e08fc6dd49838d6e13fc1c445e38bc6439a4b9ce11158d25461bb80f510a9253e45a8371144d16a62d48af509da2bfa4a5c693110515b672c856d140524de4238929047643ba230d11708c234aa495c1a7126d23be5078a1091db27bc4f889f3083227b246bc6b30609122e325848a91930d3c32644d99d7e3df407584d88443019403082209143157c8298c671e95227e2f68a828b4f158431185a684871bf4121481f963e2c642778b388ed33ad444f471d813207da388c76b1b86088a304c49f0de9133628f900688231abc817438b8c323d1c8ee42378c1e212a007c00f146e003c11b88ef11ae027433f869d10621e24419877f11ce0b643884237846e104404e867f0d3a20f43d688310f1220cc3c9877f001e2c1c04e838b0e2241cc62b438b925621344a34237813a19fc34e88330efe003c8078b2f013a19fc34e88330efe0e2c04e867f0d3a20cc3bf841110621e2400782370e220b0c16c8a7c846f104404e867f0d3a20cc3bf883d0f5a2b2c007900f099a3e6c2848ed501d60b5441a898312be212c4b9846d0ed208da266cb25058625aa208c00f15650b0e0d48b06801f003c47182c3001e0274500893d133a1a8c0efc83903ca09540d381de8587003c04e8a19099a186c33a809d0e3a1a8c4188d2f10661dfc16a800f103e2284161860f08210b0e26686750c360b54450809d0e3a1a8c4188d2f10661dfc00782c3082328544fb8a331032068c1cf42c387d2133430d82d5013a1c743518835001e212c33a88a1013a1a8c419877f0d360b0c51f8a2308da13a4115810513ee0bfc4e7841105b6182240fc09d0d4620ec400881f0d7a183c5148a1502de0dc44fa481f813a1a8c419877f0d5e1f2440f8a1506e228a44fb84ed139e2e5c511481f89ea28a2266c09d001e24f42668a2e8e3b003c50044cd8abe18340d48ec8805f164479f400f805e003c04e867f0d3a20cc3bf88d9099a41cc46f44cd91e2236433a867f0d3a20f43d688310f1220cc3bf82d50c3613342828a6d12360b74388c67f160e1c740ea9094899b242447886af159623fc307881e805f00bc04e867f0d3a20cc3bf84cd201e25b483989c8899b1334388802f001e19d428282d50c3629b404e867f0d3a20c43c488330efe403c52444cd805e1332440ce491043211c44089288e2300bc04e867f0d3a20f43d688330efe1abc266900f151e2b2c3a590a91bf1133633f88ed154900be258802e87172c1c76a81a301d60e2a017c02f001e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a404e8395944241bc628429585da29c404e906f05290a6e1b7835f05350ad68378bfa80ab186c1688055043504ae33586650e45033634e871b175502060b383bd23c901560b3856b224900f61bb836512e500e6074803d05a600e435a86ff05e61a4c463824100aa214c1348e93172a02f41278a2102390156074803d0072231c75782410d36015430d8263203a2bb428b806116e101560748039007a231c120869b0cea3abc34982f30dfe1ad48ea82690ace05ec05e8a210a6e444c83481332216407201cc03d0d3600e430d826300aa407201cc69b007200f407480cd025602f4746808101ea3db2095cb950cea0474095815d08e245340878ea90d320cba095cb9517863a4c28482d30cea2a5c8e4813b02f60c5c08780f501e604ac1348bc51c220904156858d0946400c4ae411d8a120b4c18f91c9027a03cc3c740cd9d26254415a8365203a393c7498bc3140a0ad4236836509d2254470885090a8e0d244ae8697203a1b2c23786b722720b4c33a80cd072a047426e8329055212ba1cad1c91c1a0c5c2138394856b254414dd11b1579033627489511c2211b435b85090cea0c7c18d91c90b1a257434b82b5140603342a3829b09ba0d2223aca0d0fc100e634d803908ea1312255cd0d0e9511d630d83f58cea0f4e0878b7c807341bc04e803921522fea01cc03d13ea2f0c01c85671f5a126c28d85250fc202f42a48d4320050e5e0bf850505a627ea01cd06f013a29c401c8295a1520f3201cc03d0d3617dc4fa82d30e0a14140bf8fad109e146c29287e11c9e004c3c78038834316642cd8e03027d067637f82f30d26231c12091d480cb1a4c51c403d85a600f430d876b044500f60748065007a0f4c1698567013a19d434d819d0eca407436186cb03360cb417782f102f60eec054846b072e0aa414a419d81d2019401e83d30d36027433a83bb0eca407436186cb033a06840bd80528343142416986970ace19d4195829105e20a5c0d043bba0de0eea1e9c6970ace2194176829105e226dc41541a183423aa42388038807b1a6c0748065007a407426286d70d860b4c2b3867510ca05fc176829105e23aa469b90c3094e1e3a01ec67501d2019434b8ad71b0a0b4c282886502fe0bb4861829122160f4c3da803d1b410eee75a888d0e290e5624f82ac856b09e41dd429b88ea00943378395095d067634b870d03e207d46078b8d033a2f9425591f280cb03a434d83f505a60a6c30d821b044601e4032846106ca446c17085f723ca3d3432f8ae1224a2b2214dc69b07ea0b4c28480e90cea0a6c35a86ff05e61a4c4638a390dba315404f824b0bee26ec1b28377223623ba158caf715f63f842d4429b856a1a6c07483f505a614242fb829b0d9640742ca82b106ee290c07980df216d0a6e34d83f505a617dc074829b14e241bc284809d109e1a8c41987c90ed216344dd42b58d3603a41fa829b14e20b4c8378509013a1a8c2fb8833106a1f243b489bb06ee163442785950646290c2748af715f62954098867b05691636361836506ee1634563429b85a6142438288651d8a0bb4148829b052e1c342fb884f11de26ee4ae866b17424762477c6c30cea0ddc2c681a0909f19d42ca86650db921262fb901d007a4562158c2b10b290fd656b80e90d362194176829b053217dc14583f501d20bb4178882b95421f860bf850517b62bca1fac4f9109d05c61798693049d03a60748237013a05c461183f511de0f321fac455013a03a411b817107e91ebe47787c8889b1bfc5c543f5942a28a451f832589ea3ef20b8c4b102e108de6358a3682e303a450d8a151092238a074c0e902e208dc33f809d21920c9211bc237001e05c427f86750c3635e4538809d0cfe03a4192c1c3233218b2098c13109ea13b44dd423782e203a404e867f20de296c31681c392f613d44b0417182e2349c0074171801e027433f869d10661dfc074899120ba05fc16987930a0a04dc086892d23e22522074c44d02e2003c0748509013a19d41fa861b0b0635e46928853064a027433f869d106234bc41a8509046e070c57c8b151a2a2962230c50902ce0cd48c1423796c62cfc11b8b02889b03a435b8171001e142404e867507ea186c4298d79064a19fc34e88310a1232f40e18b15045e29620e1c67f0d3a20cc3c984f503850fd633f869d106a328c118c6f120de275475e89c282e312c40744131939a212c4de40e9801e113430d86750fc2160c04e867f0d3a20c43c48d2516fa20cc3ee830905aa09c40b88d790dfe08c41a581670cd619b432f856b0ace260428b8ec3043604a40988ae104c203a46658a38846330446294171a192027433f869d1066186c0fc827102e20d2c0b3855b0ace0fd44154171813a19fc34e88330fba05c411843f5813a19fc34e883910220fd42328b3518f22bc21facb55169e169c5a6423197ba2be20b8c09d0cfe1a7441987dd162e3044575883b100220e440887af18f23cc42468f7d01e22cfc5a785a7169a1d3456a8231054211840b883f498f3027433f869d107220445978b211636169c4488b2d0e9a42e2608c74b1efa304258bcb551efa2cd2570c61b0ad6384403c85168fc3113427f82d513061f8433a861b001e35e4570832585aa0c9439f822295c342a404e867f0d3a20cc3c981c394e219fc7a98e6f01d6070c08687370ef2) (ReplayFast.packedGroup 6 0xccc0ce8055013a43247cd869b0be6074468b82c106bf47441af436585a605ec2c180730dae41a4192c13d01b244ca0cec0bf03ea1bfc34d80e904c609840ce82471d862dc20cec1f50d3602fc37f80e904c2067434891d4852b0b040c2419d9a6607d205fc05503ea1ad44df819d052a187c226832505ee1bbc62987e1017e3eb2192c2d30dfe1a6c0748e9317861d6434782a58582093a14ac45503e9074e1608328833b01540fa809d0d6a0ccc30f844d064a2bac0ce82a50d6a187c2268aeb219226fc04e81d30cfe0a5447641d395d626fc0e9435f92b220bc316433583a217cc6d891d0817f02fc71e8397002644ca18cceb51dd1067657589bf066a0c1c18c84d103390cd64df91e8866707d437f8a46865f40dc8024325934207d2190d1eb12590c6648f88d712390c1e138827312650ad61fe86048563069c4ec42a58f22251446b8938852b0c144cc8c5a83eb02740fa4231a0a620cc418834b20ed07d611881f5052a47a44ca42958c262c52118c1f500aa2dda0fac0550e3620cc40381f51f360a9414a832504610a967cd8b59064a2c2214aca770b4225ea0fac71b10661dfc4038055052a3e6c1528a7f129206a40fa88071e96161c1a884bd14990a964e780eb05371cfc8aa42958e3620cc40386ad052a0a6c0cf8230853725b42d081a91e96298214ac0551f362c247de84f7164d0a2e762850507ba2c620cfc4f7033d08c64b081f58b4206a47a58a56833f184c3e44131813204c20cec97912be10644b54131860e0caa081c34f0749035621180d481d30b4c160832681c7093419540bb868a391a040c1a9131501de1698aca80ab00f402a856702ce186c3a691e505aa1c4202ac055013a41bc04090c900ed0206040803d00aa027435188330efe03a42b38697052a26da040c03d00aa34ac3b240778d4620cc3bf8835096204c202ac03d0206015434d803d00ee41f404e8081098a00f407486970ace19d455d85231342356c07185e3094e11cc05d4077807a0154074809d00ee2b5c1a5819c80ef02741a5807680ab00f402a8103877e337a02ac03d013a159c074867500aa178c0cf907d2152129c6e0851b2062040c8018dcd00a5067e04e803d01d2015433a85670bc62b5c2538dc10a36067c81882a51f4d067e6e0851b20620cec1f081030862400a081c5b70549024627b834f020501de8378076810341bc1e68e0101221bc202ad06f00aa02020cec6a310661f7441a89b904ba13ac35188330f261dd432882d7021a46245a14077820601da040c6a310661f7467d848480ef03741e6403d807201dc01e819f05aa02041b6908d08c102060cf82d50c3600e4074869b033a1a4c0408167038e19b42b582c5055e0be48928642833b067c16a80770072027434d87070751020601c819f01d200f41b78c950cea1a6c040819d1c21020601e8081033d067632f819c833f00f4259819e838b069c66e419f80ee0274351883520de08c485483cd1c0202460d38a5a807b01dc01c80e90d3600f404882d5033e423423083770d2619d42fb91e5033a38420cfc0910c361a6c80e80910d362bb416a861b0bee2124362828a81231a6c2fb809100ee41bc074803d0d26027435183bb106620d44dd877f06ee0d9488d819f219204c20cfc4e91c2226da048c09100ee41bc34d803d203a257436586d71276314a048c03904ce1a6c2fb807715da07d41a5803d013a1a8c0cf88350462024471d919a820304041974131879a2954098912912b1067e3518f7918a500f603b80390d361c1c0cf81c5007201dc04e82b5007a29541588a9905b62bea01ec09d00ee03a40cf84e90776254470886b70d4620cc3bf8e79007a0a56137901510a90716284861b05aa17dc427419f8d3601dc01c809d0e0e109c16a898315d61a8c41987dd16a2186c1e68c110696407203bc4b10a0a071435a86fd17a600e404e8ad3144e356c4d0917d05ae10c40b4852b0d4601dc8648833033e2a543e441c5896207120e3c1c7176d071625b8039013a1a6c0e2861b203a186c14a82d50a0a3614885884903110a5616a861b0a0a37044c18555203a0ccc71d813c838b1d44538906f079a13dc586847114b1068652c84f114dd067e54e89ab135d067608082c50255040e08188330d3a18f484f41038fba2f8206ec6b30d5e298205dc2a3095d01561e6863d0d3a20cc3168cb711922cc201cc0e9007201542b38cdf0bda07143a691e50dae1b0c1af836d0d2e159c16986751dd2280c88d80dd017642dc5ef8af480ab00e4259805480cb19ac19a91d880ab0674074806505e600e402a810305a60c644c1809d0529040e30d867516fa19940404055833a03a403282ef0c360b4c01c821b00aa0ef40cf4065833a03a4081826103421bfc03241a1807203a4081819d0c3602741fa832103420a5427f876105350c8616983210753260c14ac6a310661f748548a71079a1d2c5e384ab18221cdc824827309023d3c4894103833a186c16986750446040c35a86ff03db04b419541038072067430d82d304363b6c11180791d2203a4319861b0b0619d434c829502ce16541af829b20da0ea41dc911b056e040c08787f70ce207b42548438852b1a643368ac915c10676074819d05e611ba0cec0e9052a0674237447189ee1cd447f446f8072027425b8427a1520ad214ac2ed052a)) (q (ReplayFast.packedGroup 6 0xaae15591d888df142c3e3446986c60dd488d445d9496081455a445196ce11362798b32874b0e9452444398872259c2778970887313b44b24435955613cc55244258356434a20dcaff08ad0ab6346867314120ab2200c1ab0801103e24c82a8880306a446943dd910e0f921cac6cb0db20cb21bfc5331d5d0dae5b584f3166d0bc616982f113d50d7e5b384f516250d6635986af11cd0abe2bf8647055e203219acb6713622b9a199d13f12fd0ba630a8d6e85bf47d41ac42af8fc616aa13ecab70d26320a127d12505c20aba118c77f0f260e1a10cc50b00f63f2a0f3c07f05aa142c724827d027105ce285807b1f9102b6056817283a7015c00740e588a2351202bc1d300ae17742b984b701c9074e02b85df0bba15cc07288d90966177c2b985bd1a5220cc3ee877f18722e8c0778f310afa404a0a6c66107b903de2989172817f40943c7405785be03dc33b80bf0c3a015c087837e80af1a8c41981e7029a0d2c4038e230f260b7c28580f70cee02fc30e807f05a6074c09d810d00ae0c7478281e11bfa2a120e9c0eb03a5079e16f80bf0d4620cc4038e4901d605341a58e2303a71dfc2e681a9139e251a0a6c0f705be02fc79f8dcf084a12cc3d1845f1e0a211c04c8922817f02fc07b857320d60534351834b1066201c711858705d20d7c0d489a50462266a0a6c0f705be3dbc07580bf0d4605343af8332829b20cc3bf8f41238102fe37f8ec30d3602fc0a68691169603a20a6c0bf02f605dc07b86770dfe3b0c2b982f522de1a445b885c1029a281a05fc0bf033b1a6c16981d2817f03dc16f86ff05a6142c17a82f703ce02fc12d8b410eaa1a8c03a88331efe0ff407580f3163a466c52383cb0c423f0c21a82e90cfe266a05fc46b0966067416980bf049e086489980f31efd093e28582d30ed604e210cc50b08022c1207bc2df06d603dc169850b0dfe18741fa8eab0aee01fc0a48263169639248e480d9083645bc20741499e0a0e5442340f786d61bfc35a82df0a160b4c34d857301ee05ec77482c102921b741fa8c311082096c2f941498d3603dc160857303660b4c16f850b1dd205ec0bb836b0dfe0c2436886911696093c4208c5505ea14d412d814d167a0db486d85f3066a468c21c8cfd1a0a332468d8d1d0f8647ac0a48218886b0ba43ae89a4829b04140708434829305245518cb8829305240a68cc2883714d442285c102ba3dd207bc69b05a60dac37f80f705820cb2122c5310c5e3c6207bc36b08360b7c16980f7048a01d46c680cb1a8a3dfc13ec0d92215091617a826881ef106c1b582f7048a0b7c169869b0ae61b446e280751b1a032c7bf80d90f1e03dc8858015080a2ec41a3827c8873466c12d8b1d1cc22e3a0f3c1e7151d10d612d8b8e88370b4c34d836b03a71bfc0e9440f87ea1bd4379816104822fdc3c784dd08110dae16982df0a16106c774817b02ee103c30e807f048a1a6c26286a3106610d41308c9706d6012a21ac50b00fe15cc782884703c2068c7d58e690276043440387931e9617346fe8fd514c1106e16f850b081e01fc30e8e4923920364169841a884f29d400c8ba50285106e8a780f7002a218a20cc3bd07863cfa207c2450ae641ac53890f123d610d21fac65d1fad091616f82450a460eee762817f0e0a0b4c7d6844313fe112c507424582fe0b7c2858d2d00fe47241dd81611ada05fc285807f2392058430e8ec51602137478282ed048a319a1ddc17f1c9214847d643b9858230c218cc70505a605fc4d142df8d4620cc3bf806b0346201c18c82de8753008c7ec4387939e0e848c442318e3620c43c488330f2619ec1718231070e15d461e43a5842a453a1cbc39708ea1e3a1cac19113010d960d9806a8463157c30682310d390d7e8f589e2866747ac4cf4319a0ae2972180c27314f508661138776842723f4480834f11ed083e47d88f283eb3c24562419d8d6a113205ac0b516bd02fe3488bb881630b5449a406b80aa07d435a86ff05a602fc757819d04320ccc2848db9042601ac0bb910280d701540fa809d017e067410c86ff0d6a0ccc6dc8213041e202413188c704820b4c75782f306020c6422e826b023a018c1af8d0b19c6346c67e8ccd193a02c4035435f80aa1a6c234833383ea02fc0ce80550432098c463824105a63abc5b8801b00c23ba436b8862863320247628ab721f90c0627f8533063209aa10cc8c70482027435a82690c3e2e5405e844d144243243f08aeb03a33e6c1e6419d83ea015405f82f30dfe169475788c701f605dc3ea819d0e7e08620cec2f305da027435a861f089a0e5205fc1f5017e06740e8830104c639f4199862f07710cce0fa86b50dfe015404e82d3017e06741808e7d0d36074419983a906261bbc17b8ec30ee20e92199c31304c61bbc37682f705a61b7c18484c71de20ee400c8c49081e17cc68e8cd51a36051c29e841b18b90c060ce81f503a21bb405f82d30dfe1a6c76d83330c5e0b04180433380aa07d404e82d3017e1a6c76d819d03a21bbc37685f323460ccc1b291cf08563e6c8648fad06be1a6c160433385ea18dc218919a83a307d405f819d0666074473e836506da0ee617b82d322de018c030906923fd0ea62848db904260c9409c43a59f36027434d85f31866312a1b6c6910a6a40120e8c1f5017e0674199836505a61bfc76d916f04b6) (ReplayFast.packedGroup 6 0x5f60be8383089a0cda1c1c3831931102635e84268707102435e91e917450cde0be8c9908120e0c20d8b65066e09cc4be85108837106c21a4427a3d210e220dcc9908121af420d91e91285106e0be8c990706106613986a31dc63fd4224883c8813008c0bc43e7965213cc5ad4383813a11421b1c9cf0efa379c13982d51252211c0f08251059e3f6c086816908c50d8616c830e866f29942798a78847716ec88a802482fb05f464c41e7908a14b4298417da15212ac0be41ad89d23d342f88aec82fb0b542758435167605f4279825f16d105f616a825f166905e659384f316b1036e0648241084d032642383d71e0901ee03d8375081502861ba913a805f0bdc8f140238cea02840118e4905aa118c06c806300ce01fc01780c90d82008c72482d508c60364031807f0cea036c0d6836306c2373c4438ffd1cc1036e0118e4905aa118c06c8067108e036c423823b05aa008c23180c90d82019c33a84df21dd032636080231c920b5423180d900c619d433086630cbe3c4c06485d902ce1a941b48f8f0bed043e28581431836138206dc70b0f1d032606480231c920b5423180d900c601fc0d6836306c2373c7fe878e8193008c72482d508c60364031806700fe00be4948f05035a1c2c1b0878e804700bc06480230042005c2a984ca819300bc16a861b0cea0324087854e819301fc30d8ee7005e142c20480c9014e19d416a80670b1a3c145cf855508dd03260be817905aa186c33a8deb1596152c87d81ad23fd00be033850b1d364414064802f03ce0f9c06d8fbf07063d342dd8c17066e060c38e8f0487073cfc03385911041036e033850b1d36167c87d80da83cf01fc285861b0046008400b8bd106c6132c8488419083500be0338675005e1c1c050c10f1a9100be0339105019200bc5e880a08193050c064845e8143142c74d81e700ce44141f38bcf014100be03385f11fee00bc41041e780ce036e0d688208143019c03f850b05aa19d408c847b21f604ec2cf815b01b61a2c79f83370ce2163c423406780ce02842c88be91e7d019e033850b00fe211c230838305aa01fc0f3852487070b5430d8675063a199c32e86650cd2317c60e8383003e442c09d40a180ce01fc30d8f4d09e2145a033c067012a0284762845e89e32f4416a84f1180e392406c846288bf050c6e7836908bd11260d187ad15810c3e18780eb139e1df43bf8de70f4e2a9c61e430f8a1601fc16a8e49027605a4187425f85b601fc12f87a70efe1e4c4e790092311097e897887f02d209442318847021a17a20b9c61d089205cc265400d801a097a141c283101e1e142c2848b8fc6122a328c5d31a3d10860868766870719d42cc86c30ce1044e077882d0705034626e919c805300a4068805b009210841168c090e621d3c393811300da131c1f483de8c9b28f402b8a2e8c9706cc1fb8bfc8c831ef40d843f7925e261c0d389da87631a6c320805484730b4c33a86b50dfe11ba01cc03907ee0274573403987ee2b9c52782730072068c7fa4039949e0fdc3258ae900722a441658ae7113a0154888864d05aa11841d88acf15b2464435180eb047220f2326c851136915be33a856e8073192c57482cb07ee2b9c33a86b505a61bfc237803903464444527464b87ee2b9c32883f715ce1c6c419877f0c96068c40c8a4e8c970fdc573867b00aa293c6d380eb1ee22b3c39a88f887ef0fdc47c45378d1214da1fbca4f097209cc339864d15b20fdc5488703096a2b3c07784f31d72366456a860b00ed0fde1fb8ae904e60b6c86380ef0c950fde1fb8a4e8c6b13cc07787430c5f1dfc3ee863487ef1a1c37d889d04e612e456c83f7141623e437884b50e1a2a421fbc2cb0c5e17ac57185d112ae1a1c37d88f905961ad436287830efa20443c483f705ae1bcc310873d15c918be317864b896a2b3a317c6b505961bec614871115220ae4505895711f21b143c287e30efa1e2425c8ad904e61a1c27980ef1d72121c7988ad50c960d2c523852d0c421bd4572862f05ae26d41fb861b1ed22b8a388c4b915b209cc34386fb11f212d4386cacf09e61caa362d00f0d8a2b3a378c2b909091b168948853136919461658ae90cf62b7452781ef12ad193e30891468c87068c035463d85c60fda31ac2810c9e121a317c61103c62ac44e745b384aa16ca302c1a31d9516ce0d382050f4244a229ac53515590a7e4e8825512e9092e12e8ab7157602a20d6c1af035a0092114c24b053e35442d982930c69075611481d51ec917b609e813901b246c22efc921243a069c4d645dd8976014c028809717c516f64b489c48813018403384088777147c1dd45b78c323f322bac6750ae90bae1ce82ea8b5716ac46d825511bd16ae12a88f08b53218c6b4821a8b1b029c5d4458b910e40d22c3c88707bd15fe39f8cdb00a515d630c8d3a82ab1b3c366808d027605548d7403d807a15261b891dc8a8f023c3c545378bd61aa229ac98504aa27621c8c2d50721149627485248a63315c81d45258c36218a080c6750cd619942b4810089e33d3401281af0bb1040634c911b02020092274c61b0ad606b42cc44d18d6e13f44fe44bd9c6e367c75f44ab8ce612aa230c37108c112ae35a86fb1a9109ee13d8fde82372e144f48b7f0ac2046a242c2d302e1120623686b70cee415483a44758b160192238c8e11565))) (q (q (ReplayFast.packedGroup 6 0x33c4055804919da02e4643800b19d60fc405a400b818233440618ce70172321c0628cf1009233b400580ab013600dc1df806f07d20fb4677833b01a20dec6628491028232b401480c719ed01be0618ce70172321c0628cf1009233b420980a1015602dc66b87b900dd02de00580a1180630141df8037093a127c24a82b30ce2163c62084b5059102d617587d11b8e058a03dc87b02c5012624d800b818a33c4679800b0a7a024a005ccf300f633b405c8c870126016402480c519e2028405a800b018a33c420a80a10186339c1138ce5016e1f443e78dc70e4e043c8cb8cee821f031467880c700de0f5c66b40c787d20fc41db833b19d5002e67b810f19ce031c6688049014203146788151106e1f443e681710fe2189400541718142371c315415199a201640628cf1014202d2087c0590092031467880a1045a02d4049c0c119a101ee06d8cf3018a33c420a807b0e5a1f5c05b814a80f733cc049807b19de0d0404a80c30182339c668822d044e33dc67283b707d235f40378f7309fa335c65691db0322179a03dc0c519e2105408787cf0e4e01ec0a5c0c319cd01ee0628cf118063014116822719ee339405c8c8707da01bc66b8191107e33ac02180c1029601ec668414b8136025419c83ab004a0e646ba85b9220d043e05080c519e202ac22083ed190e02f42238ce68127024c06dc0b9190d02de05080c5088e33c2049c0c519e233cc20a80a1015601642518cbb008a054439780930f9a131c22083e907da036a050c39b018a33c404d8c03180a043c0508cf5074633ac06180b901820ce424d8ce7190e33441cc84a3092e33cc29e8147197601140a5822d19ee02dc2df414b818a33c420a805901561c6404983e907da131c06dc55719dd02de11385b519c90286087839b018a33c404d80a1016e16c4251849b1c7e32ec67980c3017203041f58f7b008a339c6438cd101b61c943f8804d0016089c36f863b19c90286087839b19ee052c679817119d6128c65d804502a2031467884170156030c05c80c119ce321c668822d00b228b40504171829633cc0628cf1082e02ac06180b90182339c6438cd107e2036c29e84448297126c087c39b018a33c4676839d0eca33aa050c03701b60fa41f68cef067602841bd84911959036e0378c0b19ad02860508f770b22335a050c37d067e0fa403dcf731959019e5da8bb30db9006600c8067086a2cec08785b317450066854807b01b605c4047801900ce07e4050814b066647ac85789770b79028603d80db02e2023c00c817d0e3620cc3bf817880f705c40ba8ef50ace13ac58f867500321d84169806703f202846d9807b07b244ec7df8ff70f7901ee03381f91b66159c30c867509d61d8403d913a81432c7c0ba85671dea1864275867502e200643b080db0b320ec4050417181b6027403381e30f7e3cec0d3817083c7006403380db16761c4c6238bd50e35052633a846e803305d458f806701b613ac35e82390dfe31d4122809d00323b0c02b8427144a052433f827503c63edc37f824518ea1e4c1fe81e9059e14cc086852880331bfc169837f05e6231c7578ee9015205ec6c680750b4a046426e89c70032442c202417582ea2e8a0bed1fd186905e603386bd23d244a4213417582ea036c8fe817882eb2cec11c871301b6019c0ba8b610bb61c6c419877f225105d611c87130ff2019c06d86bd09e62e9c596871b021e20cc0f185610569036e06d8451163e1adc33a82d30e0611bc85440db81b605e20a4cb5709e62c9206dcb1f09d60b4c35b80db1c86114206dc45100ce06ac59d8273021e078c06d82d71875036e03381e3163e06ac275814904a2066c06d8d9b0f06043440d8e951bed05c64bc84f312d5052e4a184f3128105261398067035605d410240db80ce06ac15c88191ec2036a087cb2f09e62d8a06dc9ef09e627c2033c38301b6052c0be90a91932019c204881e81b7052464c90a902fa13ac06d8577118e05c432c810f0191036e0a4817d2152326430e8067070613ac3b080db0cb21b243298657043a043c782884701920b840c881b7043208ec1d787f90ba6313a11dc65723dd043e03f861d05a6098c130831f08c6453c08b810f07b247fa10ec07f0c3a0b4c178821d108a45fa10ecbcb064d036e2758761029205f435b90a9193201fc30e806705a62b2c11d80db0cd619b432f89370326093c7828261152e0c7408781190f7a15b41a340dba1522114275817d193242a430e807f02921adc1698acb04761d8406d8067070608741ed84730d320d1489d893722fe086478282e123de0ebc3fc865084770c6c1918390843b13ac3b08149193242a40be821d0cc219bc23d823b108e0d148bf423ba15232646e786b702fa0cf40c8834522fe3c1210ecdcf02861d8435b84e1221245fc34c84a71e0a211c744821d008602641ae823a829305240be90a91932019c1c1814b00ae207a0a4d0a9193218740be84eb06d615dc37f8eab0cb2194c07b8c1722fe05221b5c17d21523264033838307ce30d402b836a87cf0e0c0be83e700ae11421f3c17d21523264033838309d60f9c512809d0cf61a7441987930836109e5398a5e88371adc30e82d305c63d5c28691df0ef207840868f0508c6138c32c831c82e30b4c774817087073264854817d09a22c7a0bec17d21510cde09d81e12031) (ReplayFast.packedGroup 6 0x265409a89750e66252209ac6ad0269058e46c816302d71a2c4b6801d12f61bec31a8953029b21c4378814c82c700744bd896d11b203bc4ca84bd12ea0064356867302c61c0c09ac0770c1604d20b1c953202225220a6c93d12da43044ba802b0b89002e1ce800a8237197c08d40bb814a02ea0a0cacd075104f60af8e6082571abc23f411b8cae04aa05dc0a7167900760a084b112da236405d8953003a265409e893d01de14ec437886d011e046c41987931c8225d48a4810d129238bc39c85d5012608cc0b6816b15a1007603689750972264c00e84b112da06d446c412f897600e205dc14d028202ec4c882d30e0a13dc277896112ea0eec25b86b7132a00e42ba867b1cea261205dc09d025e3ef44ca80bb241e24f20a8c34f007104be50889911706008c09741359b3209cc4a440bb85360a1c07584b112da12e409a82c10fc621940c28ebf12ea01b405d413d827a05bc4bd8bd7028312e44c9413d828204f40a6c4b112d904f609e897509de12e48248992828305044b68f010f5220d470c814b896a264a09ec51b0279050616e868308fa25ec00c816f10ae14342878975027b13fc7068421129104d641d8d291325048e30688a08237023c38d41198bea3bea05bc7dd0f1a02da08bc39b157d043e3fd899481b716ac46c40d181de21e479840cb970e0b6c55c406d81a21334318851f0dfa091c34780cb1dca13e487d8ac300da19bc27091a50456090c22982a320623d7a036c0db01a21a3c772825d00da2b0c065851f1b82043c13e83f914a1043e6e080d11586036c26686310a3e1bf4123825d0d1e3b9435b89ed0b16057c36a83fe81b703442908ac281a30344513916c81a33b94068869300da03444a584311b8103466ad815901961dcc4d040cb9dca036c06581810269032e8b6851f0dfa043c1768f9d0dee090406580d0821f45b406d851f1d5e2d040658865021e40ec160410f9b823b9417a82d301b61bf428f82f707fe2d0422181b91d5e1bb40878141136d043e8b690172069036e087851f1d5e1bf4053809b014a05fc8b6844b12b610ac06d410f8232147c7578ee51f5a045c08782f5023645fc43281230d0e0b02091c51f08e63b947d68119022e043c17a82d10dfa3abc08d83ff22fe2194091817f027a0b020a0d20307c104f637e84f90d6e19cc25f83a4823713e40a68b3c82330b4428f86fd09f24694272832f08f234f41db410f8dfa0bb44ad917e821313d479740af815e015207ed1370b2903e634c913c81ef266448e81ab127103a64988989034e277203dc40100f503861fb8ce280cb2eec1b888b500c9036e40a839701a3198414540c78ed617b2062d1e321bd030e5f583cc817306f4000404d9786013205bc46509b102d628582d500fe0cdc49440ab844a15fa021cf69236e0f1c0218c3681433da41d383c681270b6c2a3407b91ba069c46a4071836601c44ec82c500f501c60498071084a0c846a086a310661dfc79b8b9681270274038407b84ce14d40e2898480e3099c26981b307ee0b1466e406fa0f22d8a036ce090a3e220c1268f9c809b1bfc134916f21e900ae239802a805b0c1c140402b805602642859161182e03dc5f3802b1b1a0464169817b00ea3dfc28586ff065a03ec17981a5058213048d8402b8dfe142c8b08c1701ee45bc054917703ce142c07b8c1722c202a437f916f22ee14b437f86f71d5e1d6407440299d860efc01484bb058a00ac2cd86d70966095c7698aa10976015466f8b7b0db2165c32f855b0cd600a48b4802d0096313400982c1027a05a4543915503120064510838510521afc421811b10361d2469786810dc6143488e83b5079612bc30180f902122452016c0c1154217b2014c02b04ae015425d802d009a165c2cd8cdf1da6197c2b586cb22323e0c713819b0de600a2026c02d0e7e00ac12b805509760dbc08a80c3018200cc0f8804d072a134c66e8cf91466324a026c5951e92209c08081ce80670b5465f402d8e7e00ac12b80550976123c016804b022a165c2cd8ed30dae1b6425980330bda01348e88992809b197c5bd826717860c5c4209155027e42b4026402d96f6026404d80c5018618dc8e8802d12c60eac81883ee809b0064541906f209d00ae01580350096025470883bf0b261b5c25986d9180e012639f85ec805b000468985a28057007c01a873f0096304c04c8ded05aa186c0fb821e80530e142698d068017058c01683f105bd0006014873f0002002c08a8cea801700043ce8c87005600d466b804919ea15f4005804d076a33b2026c3f1005a0cc41ad807b0f6101260008654806f1d14085402b8002012a014cdb519e1002e029800181b600a467980c119a20314678853d082a02840558059001611043e787cd0fa61c9c3ab8c5d00da0004015804d19ae304c673825300e1002e0628cf107e233ac00580c519e2026c1f483ed1a8e33ba005c4c7012602e464380c519e200a467984150016028405580970a7a051c0378ce9009232ec05a8ceb0a261fd461280fd006e32b205ac3f121c620fa037c02919e60314678806f18ba0c2c0a5406f805233cc0a380c519e214f420a87530fe2145436f86e11b9a33da024c0e10546041201bc3bf091100a601b825919d602e4643802d018a33c41f881630f6e1c9c0144037893633b2014c0b9190e02ac036400b818a)) (q (ReplayFast.packedGroup 6 0x17c02e8c8f0006327c893841c8007017c0108059032a020c65480a703061ff40ae8c73003e329c001808b010e022402d86e1096a226c44988b9115222c416c846501fe42243144083814e028c0c1819500421ff40ae801f00be0164653873b193e1a2c25a8083095e12ec23b878f22a211646408ca50a7a078c45f408380be01643fe815d18e60174647863b0106022c02f80590b3a170c11a8c88814f0b540ca805f00b20084255805d191e142c5ff81c9193d028e0c1819500421ff402f805900ba323c05380a5173500860c18021014e02948478431060605cc09e4021803e060c0ca815b0a32028c06c8f050e16008206cc05d00b214645cc81c680431e3c01080d90fd239241ef40a3814602fa09ec1950a32016402e8b99003e060c339903b039a245c17f813d1e0a1a341ee41cd80b2065402e801f20760724646415b803e060c7ff903b02b6385c0b9c173003e40ec0c1819500b6017c02c8c7b18fa31dc37084b503cd056e0c18ffc803f065400f809702c2056c09984bb22f1007e0c1819503da0f8c345867300be016402e8b9d191e1ff43c78e6109b6007c33881cd0a721bec4c041cd80b2017c02e8c8f014e10dc2198343039a230a0f6c4ab0c3a14e421784291dcd073665081cd1911060e25a801903062314011805f00ba23020e4c1c9112d060e16a8673096a00640c186fb040e2b2a0e4c1c911a1079e44988b9116237d43f7879b1bf5078e02d805f00ba22544598a7716421fb47174183830622f20e4c2db111d065603f81948307060c09741c782ba155c339868b1ebe12bc2c380a51f15065602d805d117a229427a88c5111e183c6ff4183914a10f427a805b00be016402e889711a22314447860f1c5e0fcc3e5879882e73ff480d878e82db05b425c88cc82db05b44668173030612d4456418380be016c6fa87ef0f361fac3ef90a51bf621720b9c85f096a22ac077888b1c4237ea0b6c8cd05a61c0c3398acb02cf05b410341418ae6046c0fc813f8d3601c208dc057011e47aa080c2ef0dcd039e37f86b505aa2fc403540c389662532012c6d7036e0882005cec3004a0bcc37f88c703ce002c66f86931472288425690c9192207b440487591d5e143425d84b3047203ec02a906f16ce05a400c8eec804b079c0058cdf09760b1401280c30d261ad433a80e722261664365861919221bd451c852d030e02640c18f0681cf079c0058cdf09760b1401286930ad6046c09f9119093e1be2061c2d502ce186c0e3813e804b079c00584bb05ae009430d84e9224a039a012c0290ba212cc00c80250186263c037867908e1039e16a85a8804b2a1c83f84d303c6352c4aa400b8016009433a81950d6a103c012818f00160bcc13c84bb0d260b14159403b8d4620cc41d877f100215040b84025897612cc00c800b05e60bec17c82d70346079c35a86750076444c07390c902e6040435a867522261a4c2b78141004905ce0b981c881cf1a4c35a867508e614b4631919b05523d7c53680e72061050633782a3071e0d241f184ae820306bc837802903c617441e6400b8966002c2b3866d097600ec37f8eaf093e10b201dc1a300760064080814103d3426c824898e82830064700410180322a1c599907f18b629dc86b88ea8077159c2b581af058a0402005c1e7028212cc0058eaf144212ec33a8495204e09bc0d1827f0f0e20f401d803f811e1a8a01dc1a312322ccc2f28b52801706bc13384bb007e00ec0d186b50cea0b1401485d107660f0c0f881e909a633fc6578d011a06324c48c80ef001507a635188330efe07a20f8d11f1c5107a6137827e82831ad433a84bb03d2050485d826f034612cc00c8ff5150e071477b41ed90121bfc35a867505a245fc30d81ed043d07a635a867522261a4c88d80250ce2063c89e82b709523aba0f3c3bd0051078e26988291a961dbc22e89b2838b31648b4802320fd070e0bb80fa83832eb45d786dc8373260410f41ab98b623a20cdc73f10b217b20c2ce691bda008c7d5418189ee06a43098355050502ae0d286d7015505f639f8bbd044505e6236885507f6139a089c353022505d63c391f682e3206453b416d896a00620b5c1a9050a0704245878482c7352c62d86bf04a2068c3cd91430435055e0d4802c829b14145e9414b834603ac7b88054826b15241cf84b30bed00b64a4801d803a00b40e1813501d61acc13991991b3100b609a80eb003a25ec4a4814b127a23640168787107a34a44c9876312a6053425a896c829b236400e897b029624f409a80eb005a1e1c41e8d29132619cc2798163129209cc75c89750d6e3524496847d0efa379c0a6899102ae26520b1c14b127a2524359813501d61c0c4a98361170642820a5c949026a03ac00e897b139e1dfc3d381631326052c38186fb12a62654897816f11b1052e0b189930ce604d4075894904e61acc00e814b12da006439989750d6e35245c18d988297052c0b1c949026a03ac0478ee2826b04d40a58163129200740e186b302d6023c49e8e6f1e76294c0d1805482d71acc1e686a314a620cc302805482c7252409a816302d6264c04786a310661dfc3c9881903463dc44c280b5084905ae25a813482c704d40a5893d026a074c4c2886b1ee104d609a8993003a25b400c83c0826b25b400e897b0ce6006446c80ef02c605bc4a9870302d6) (ReplayFast.packedGroup 6 0x460128079009a015c01586ff00d61a4404a82f5017600440bd8e7d22de3a9c0fa401181760bd400880a900e6006c36b809f0b05025604e843b0dea14340618019012a1ffc351409f85ea02ec49190f922dd01ae012843b009a015c03c86b50dfe3524329850b075a006403f809d00561a8c419883b100201ac2a1853f02d2143400d86f480d7006459c80b71641009603c804d00ae00ac37f8025013a01ac0b4817b1a661a4437a850d0faa030c00c809f117602543dd8f04813f3f3c2a0409596722bf44838b57079e2c82035c025009a0672031c6f5086e1bca012c025009a39f40bd82f505a6018c784916f1bde3b62031c04d00f2009404e8e7d00ae00ac351883301860064031836d01923e6c750402585ae013402b82d30dfe004404a8025013a096c515869d106608c453f4025804a01fc275804d00ae00ac04e8b4503a1018e4f98a6b14be239433f81b480c30844035402585ea013402b82d30056006c2858509004a04cc030831300d60ea40d18381013a0f941f790571425018636b8fb90db50096015801b0a1644cc7d5806a80370b4c19291c880230b4c031801b002201840128138812b45fc34d816680f30134169802b0d361bfc762817f012a027c03c8fad0a4e45fc56d832a80f31a6c0268095013e3b1401586ff0a8a031c03c86f50176473a03cc04d012a1a6c04f802b02fe35b403c807f0a0a0b4c35a8653024e01aa04fc2f70529025634d804d06ca027c04a89a0813f1bfc17b8b950385025637f817f05a6038c76284531f5a1bbc37582a4809b0b4c01586ff0d2620241798eaf118e0254762817f05da2adc071917f009a0d9204ac2d3012a027c062801b0022009477440c5813e3abc0628177118e05ec3ea91711e0a2ef403540c5813e231c179880905a61bfc6c480e30189027e04a803f10762004419877f1d5e143446382f310121a4c169802b0dfe0d9428581951dd2027c07d80e3009b142c1698b95009a1d5403a88cb030d027e00c81690a81025601f883b100220cc3bf8eaf0a1a00ac04a80c306ca065404f81690a8213b407f409f918e0bcc16986ff1b1203ec5ca826b017a047204ac2f305a61bfc2428327012a027c75380e704d10656492817081c709040714183813a32120b3c2d30dfe2c8a015c52d00560434778818280571a440158eaf0dfe1bd480284ff032a3bc40b34195886214aa0b3c4ff05ae015c0b3916f02f6291407585af14fd00ae0b38eaf00ae01b437f86b51d860b4c27f8183021a00ac4df861f17160fd400c86f505ae1c2435f879b013a0c148c489f2830713fc37f84e3065e1394330847908621bd41f08d8d22dd05ce40c88a682db3cec3a041678472288422a403d807a11d405741618d62354a0afcbef2436166a0aec6111509056e01f8833011e1f247de8a68828b06bc7898054815b1af4188830d04120514056414d90320a1407788e8826f05fc1698b7d026e307432040038006085a09ec00323ad011e001804681bf000c13240d780063022009c0df01ae004c6b2873f026504a606184c4824f15442a682151cc5049629b86cb236d028e25c8b55120a1bec3438b3f014604a455440a3920a04945a3813d144609c409384b516362d5405190bf069e08e457c413d916e2d543788aa916aa1bec482868709722cfc094c63521a1049e868847d024d049625a8125024f12e400c4125824a12e459f4125814604942f0802c824b2d5425a8b1b01460d4c2b9812505d2202c4e884ab032d04961a986450d720aba06cc29f1551028e5aa80a3025e2d4a051c0a30072036407fc6ff0d6a08e45a3890512ea05048fe904913a20eb458d40d994de12dc0358af9167e13d40d18c0118b5028e35a80a314de00e407f81bf0dfa049406c805503463b7a092caf9032e185c0a689d081ff29bc09280ff032d049657c8b3f09ea316c0d1805501b32d1c8f4802c814703645a38a6f1552028c0e9808f0831036653780391dea2d3404e867d0d3a20cc3bf88190346036407f40a3968e028c090c9d123d62d1a07fc00b001d036637e86750d6a020c02a866d0cbe15a42018ff107a1031e04c809b21f902d605a87a5155d02fe02a9097129e02ba053c0ef0c5d028e04781d2811733640fe81ff19b902261ce8038810f1a5476340838b6e015202fc17f05a6141425884b7018d017600c8c5a80b701fc8aa40598bae3912010c0eb0169000e0108003013a1a8a010c88f10661e4c6fd401f834e00b200ec2550059000e466816d0972000a002c0ef1641000e002800300b6008400e8875003e47ea010c00310ee222402d805d00410076002801d111d00866cd81a710d1007616d801c803f21f443b816f10b5007602d805d059a1e4c3d38ef3003900160028003110a224c02d805d225621ca002c0050006007c39f8518803f1bec3438c54800b1bec343800318aa007c010908f0006059c00284dd02c202fa002d08f0df61a1c35a867300b20174810903b1f66057c31082fd1f16322c7c3829118e219c42ad80bf15960494090800518fe041c42d88e910c2193c016401f80061bec343805b00be017400f8c55198d007e001801f00431bec35a8673024e04a40b386dc803f1bec343805f00b2017462a8c8e8007017c02c805d032a060c00f8021191e1ff400190211f66311489940038146065401087fd00b2)))) (q (q (q (ReplayFast.packedGroup 6 0x2cfc57c80a30d5a399c482406380c62d540fc830901b200b40d3851d14dd018e02486df014501265a7804916a602b40118063001e00fc41986af15f2183c3e480c30bc502b68648b5300c64204007803f10661f243bf809d024202b400c8a6f0ef602fa056c9d1003e2d4c031800f007e20cc3bf8aa913a20a1429d90c921021f2441e87ad0eda12c458d80ef01e213dc06c80ac809301245a981d3168d01260698b4700922d4c01f88330efe008c02a81a3016d01264e88b53007e20cc3bf804881a7055c5a9803f10661dfc05bc81914dd018e0318b5300222d5405b8a6e80c72d1c0698b5300222d5404e80630e35034e5a9802300aa068c0088b55058e29ba064c71b10661e4c6d383a123e1031e30986ad147605d43f940c58d060b8c2d687790dca035414640b5816a0d8a05dc615218902061a9803880cf15cc09f406390661dfc4e88049805a44a453740358352044a009c287001d002636886d5001219d40d980351bd206445ec400980ce012400486d30cea1b5433986d1078a0efc39f8223081a0fdc5c980128093018c02480c100121b4c33a86d50ce61b44033817d0e7e04541628365078a1032033c9c1009319dc36986d50091018e03183c9076a30c40048c1f0cea195c32986730ba600b42e581db10262fca031c6750ce617e433986751045016621282b0802719cc58940098012018c02c86570ca6128c38f85ca8013018c009800900b2194c32d82b3062647ca031c0630cea19cc0694063802606ec00482510ce6018c18f829d01022fb45e48067123200b401f883903ca0772033c6d30daa1b243688107103a019a040c6730026018c0478919053a016433a86570cee205c59983931a7212dc0778f75086e305433b801900b219cc0098675102e0e4c0478b331d8600248bf852f151609cc74c8733208e15ec5a4406380261b4c36a86c90ce619dc3688c31011e2ccc48c80ef03360702009c0590cae004c78a83c91df9004e33a86730bf2205c1dc4009810219cc33b8009018a031c0358a3c8013020405d86d10daa1c2c33980590cea195c3298659047e308400491ef00c630ac77e8a6d00260412063c08101761b4436a8673057a01643648c27018a091c8bb8c2100120004144849f178103163398081057a309c33a89f903a6171a05dc70b0ce60af433a867703662fcc1fb85df01ee01ac87580e905ba309a040c6530cb619cc56f823f047a44f2031c6730cea17e440b80ba80b319d433985f30cea19cc2e980c518620c4c02c86c900c6478c0404063818a01640638c3106263b0c32986c922fe018c04040c78cea19cc32540c58cea19cc2e980bb858a30c2040c6730c660e1462740598cee01ac33a809d0c66313c02c820b17fa020405d81a9179902ee5b7862316ed020633a8b6d013a082c5fe81e10cee01ac3198c4f15de1b4c36881d3007e20cc40383fd0102388c8fc8df706962c2c1e5820d0815016633b806b013a18cc6278aef1d86306402c8b790cea2db433b806b15de02740e9803f1066201c8fc8b0b0bfa02742ff81d3007e20cc40385810346388c1a583fd0c0e277a02cc09d183219dc03586750176188c2fe8b7703a600fc419880700b200b205dc67d013a2e2433a8b6f03a600fc419819f018a031c5f38b0f108a02ea063c1d3013a47ac1438c19047a30340c681ef150903161a280bb8cea2dbc5a784ef0cee01ac33a81d302b61ba454280b78b4200b205ac0eb016902a682b814b0ebd029639c816905b60e1a04fc5f700c9025616a825e811706a44a3406b80d600ba043c9c902822c9a03cd129005901ce0ae89a680d701ac0398075803200fc41987dd011e07a41e6864701ba121c1ac407380d6004400c807500f21ae40394079807e310c419407580d600fc419877f011e00640118055034601348454073807e20cc04787c91f361a7c31c80a70832298a035c4b700d600bc35a85050dfa2f4c165839b0a0a1bf403582d500e601b455b80c70496148c56985c11fc61dac8bc818880e71414774406b805e00fc047806d002201ac039807900ea2aa203cc03f011e13bc552807583be00b2039d0e5139101ae01f883300d61ac40f487c880d701cc035803f1066186433a8ab70dfa01b435a8d5b0a46268417c8075111a4272035c03f10661dfc0478055034601aa03ac4531e463c3c218812d1dcd01ce008813e80d705cc845404d90321cda017c011001d00ae35887e68053336404581fb1925006e0d980e08023004400d83c90051006e34880110dfe006c168861b0d361dac01585f71e9a057c0dc402b8022006c3b582d10c3631d42b38145009e098c20382228037004411c801a804b07a41e6401b803600ac012809b014a0e5a012c01b1d8600948ba82f7002200ac02a86ff0a4600ba01dc567010e30dc2c9402f85a614143f087bd1c7a3c3a012cd5b003700ac00880550d6a0b4c7598db31bda0094757850d030e006c284811f12e5006e008805503461a6c734801b02d2059c1368132804b00ac0088055034641bc864809d0d4620cc3bf827f04e21eba00dc09d003200ea008c6ff005e00441b2804d00ae01e40158b45013a0b4c37f86b500d61f1400d80eb0049006e035802b00363dbc1b38373009d01ae008804d00f200ac02b8b450032060a012c3cd1ea2287a00dc2d302f6363403a88af1efd) (ReplayFast.packedGroup 6 0x1c6c419877f00d601c404e871b10661f743bf802f005a1a6c85791290346272485a838a80e301cc06b8a6280d7141400780250012068c1808ef8802712cc0094065896e00bc30c84f90e1d015e01780c30966004c34c8481007900be017806500d6027402b8a7f0e3620cc3c9877f215e0084321402f805a01ac04e871b10661dfc02b802f22522762035c01100ae2dda032c69b00e20194007803f10661e4c3bf8021005d0196008805716ee3e6c007803f106a0194035803100ae212c584406b85aa003c01f88330f261dfc04e84ff014a00ba032c057155900be02b8a7e802301ac017869b0022030c038402f80ca00bc0358077007b02fc02a839f1d6a00f203bc1a300d600fc419877f096205c2032c06b0186004434d8071005e00fc41a869300d6019402a906f090201da032c06b0a121ad434d84b3116a019409a861908ea17dc6d9846b0f2e02e2047d0670061022e42a803080af038c0e9808f00ae2264049808b14b1024e3598057007e20d404585731f36037407380e9161e1f64047803f1066201c711834d06ae3d2c33d8831011604ac0c58277153e00fc41e87ad106234bc79e912f10fe024c21180b3028e08b445180de81d300fc0cf883281cf022c035808f00ae039c44c8b1081cf022c047803f1066201c02b85731f361acc3bf8e230f92120c4e740dd811615cc7cd803f1066017c00c8ea080af022c578808b18de01ac01f883316621f248f4893f011e00fc419877f0f26015c0358b3115262c8402f8aa5011631bc3e491e905aa13ac052896e8117022c0e9803f10660ff406e86bd0abe015c0478d410346201c6328e22811703740e9808f0d7a350401f88330f261dfc02b80210115037606e803903a600fc41987930efe023c02b80e70042030c0458a6106a63ce2073c1d3007e104441940e38186015a06ec0570966074c01f88330f261dfc01083fd100e023c47480dd0cf6048c07185cd01de2982071c1d3007e20cc1fe808f00ae1e4c3bf8021100e037433d8123011503760e9803f10661e4c3bf8057004223a4259806b07fa201c0478a6701de1d6c0918a8880ef0584018406780ee00c202bc0dd00ce015c01f88330efe109440c89a681c3138401840dd8236019a06ccf910061035e23e806b098e13bc0ad40d581ea476205acc5b034602d2010c819139e068c010406d80da00c2004c009026d034e0048a188193002411440078012001a03bc00900ed03160048b7c817b002425040b98012280a054c009094d028e004913a810f0024252407f8012409a03ec0090325018e00486dc80c30024338405b85263e9a024c0250d36004c0d184c50d423cec8158a1b01de238a009c025013a00bc0d190f10d3a20cc3bf881913ee02740548012804b004c02a8025015e152445a8474804b004c02a8023013a012400c802f14e20092024c009001e015430c83d28027074c51780130072016c031805700220124518890f17ae2caa024c057002201f441987dd05a61ab433d80491202237461788fd0a1629f46fc801902fe027448580c911c9012633d8061006206d4024406180ae004403e883310621e246978793098e01fc29d8061142e09c40628a5e80c303bc030407f8022015c03e88330032029c043406389621a6c326803900ae016c031803100c2004403e883b100220c43c48d2f10661e3441a867f04e2469c051816116ee143c725807e81471dfc583879316ba274c53b91df0ef2392c10084c91d4101fe276850f22ca3a144488e3705420b9c17291a9087e04f406b83150e9e044426b84d50bf6119c1ea406380ae004403e88330efe018c4e78f5113e5018e008805700fa018c419407d9c322fd2031c05b00ae03ac00884fb0f260b4c04e86a31062018c4ee8a8116e647c408681790275018e02b8a7f0d3608bc32640618d363d44326405b80b61a6c094405b813a018c02d850502fe1c14168801100fa03ac6f28a4500c20bb416b85cf1eae143422d855880fb0274031871b10661dfc02d80571b4e27cc321901280b70024282817f0e0a0b4430e805b1a9201fc267892700fa30740db886280c7015c0088b768093015c593403b8d1a1aa201ac813007500c6069803507d2012406a8039096a028c21e8457006215cc1a890d506f243fa018c03501aa00e405c834f0062034c02484b50032241403189d0817343440244031809212d401a83e901aa00c45a3861b035a010c0e7802d01aa00d41f48049006212d4021803914462d3405c86a7022d028e0698049096a0064482803501aa00c401c8a1d164209c4077834f208d018e01880ef217e3ed4138892a806b03540518af90a1600d430c870e806b035401c8905168e00b401a8b1a8063012425a804901aa018c01882d30e0603640a482b905e202f406e8af8817b0b4c381814910ca1f8438080bc81bb2cfc06e878514de2c6c4e780ef120903763e080d50092018c77d85d10072040c58d40d981b2167402480d50232018a06cc04900c63bec2e880d9169e2d1c53787170059036602485eb169900c60188050817b02f41cb40ab85aa02aa031c0631551035625d8048814712d4024406381a6018c59f802d120a05bc05181a90f0229ba069c4b9009102de880802c815b0b6c0b140a381460122031c04909722d1c024812f00c627440118af91802018c02489d10046)) (q (ReplayFast.packedGroup 6 0x2401782b9001a010c004802f05720282024c009005e1a9c8099041208500fe3b28db500a601446588cb50136005c0448399196500de040816a805f00dc017817b0ca900f685c8af0806f3cb4004402f80120b4c381832d005e098c005832922f202c4027402f80121c0c1698329065a08fc6d8402580121c0c03340218972002200fc0090e063df4033401b801212ec00486c70d6a3bec00487032432014c4e081308027028c4ea401181de029c01b400b89760026006804d0d66002c00c8013005e1afc3c3879b0042002c0088009009a0064017809118b500460178013009a002c00c80230021002e02f800a8027012403284f7005e0094026400b805e0124034801b00aa002c009804d016a006c02a8049002600bc008cc5b003e004200dc0690dbe0124017804d013a006c03284f7004b00f404f401b809a0c3c05b801080270064277806c801f156c8dd400b804a0134139800d00920194007800b0dfe1ad401681d90012186c04f8eb900c5003e02686b3003614ec0068019007e1f646c880790021002e00d804d0d6600fc0058049057e027a005c01b0a760134049803f0d66002c28684b30106219a005c00b003614ec0268093007e1acc1398d9901d6022c00788431bce036405f810d210e462421882d7200201c2005c01b0a760134049803f0d6609cc35f87ad1086379c0348ef700ca003402480cd0016055c004400b80ae004416a804d04e600fc00d86b30a76024c77b81a30c36002c81c801280af0134139803f00361acc29d80931dee02ec42680090016004a00dc04d00ca015c036800d009212dc00d81510ab9018e169803100c501860a88f7c803703bc04f400d896a018425988170186018425a84b3001a17e400d4061896a003416084b3138212cc3b584b5013e189c2588e2d0106115c65a800d19a6041c6609135026500ae3078ab2801b12d400686010962030c03b802f08d64764075802b0d3201840d181b100fa02cc4eb84ed00ad0186258807709660034017846b23b203ac0798699203a0e2c361806500d61624030826f00ae13d46cc406b9d86080a015c00d08d60ddc06a400d8966122425a84b1018601cc004846b00d6004402b802b04f6023c02a86ad00ea12cc249834b01220424797806509da384c0a980b3010e003402640758962030c03a408f818612c404780758a0e01d2047c4b100ae00ac04784ed0d6200240618bf9002100ae2588057018601cc004869908d600ac04880d701720294259849310063abc070809f0f5201a41fd8da305ae055437a40d78012030c04884b100ae01cc27680d6805704342588057018601cc004805501ba143c27680910055037608680c3002201cc004846b017202444018795009a47c40124075812601d4008802d034e035e62d804c819b0544826402b8d621afc806802a80370b0400d40cb89ee054424640af815e084a062ccc1020e334a05fc0b901c100e62f08038806313fc01840b989f600c2059c6b7006102562858094808b1a146cb4003808a000a057c573041d02a61a88038814b14b401840a3887a00e2004c00916e9006e004801a813f002448c409d8012032a049c00906bd0246004892e8107002419a407780122a1a03ac009187d01ce00488f480e300240f5406b8012233a034c009157101960048b1280af00245b3405580122e1a026c009151501260048b32807f00248b4403d81de3a62017c009038900960048b808027002451e401180122792007c46d006100260088009001e00bc0128567015e068c0098a7101861a5c01f88330efe02742408171006213b402a8fbd103201ca012c00f00ae00c4009802f001e00f40d180090d360094259809e804b00fc419877f02e220d402681608027004c007c02f0012012400780650c3600940d18019013a422c82b8023046d00963a6802480cb00bc024800f001201a42b3806480d300940d18019013a05b484540658106227c0c7848e801f002400c8011013a29c4032800f131a0f32007c077001d0196007801100920024017802d004602740668839106220443c4806913c201944ce863d13cd01a65388a35003202740348a850c5a42143908a3680d30064034400f80220024007802e80d318441e640659352169c4cb400f813a03344198a7100321dfc0074049802200240178019009201d202ad0850f910126538803f10661dfc011800f80aa068c02687c880130244008869b00120c640074009805e01c430c800906d20664034850322c60394227824901220194008802d007e20cc3b6804904a2043c1768fad085e0402024d08513ce069c104400980e200bc258801100ca186434d8009212e0dd435b838b018a068c007803f10661dfc0a6910e801301c401784b1002201940488503005a1a6c024803f10661dfc3ee800907160ec41a5806b00623df44e5912914cd01ae74b863f00d5002601f883d0f5a01c401784b10022019404890850c3200b434d8eb31b6637b40d88e112236063c0518031001203e406b82d71396424c55240098a060614004409180e201de011802e80e301940088071005e01540d1803f10661dfc40c8a8c80e312dc024406ba2363844054406580ca12dc01c802f00aa068c04e90af0e3620cc3bf867b0d5a013452c80910c5a298c02b81a080cb12dc017802300ca00c42588619013a) (ReplayFast.packedGroup 5 0x3c01489c2807f01dc6da80010e7e09640108079002e01ec1e486ab0caa00fc4128097013614041f080ef07de0aac578407b8042019639f807700da019203cc00b00a101de0058488802706cc03d807319b9003e05180130092003c016825519fd01260a880a3164100ee027808102a20122015c6cd0d9e066a001c0030055002601d800880eb049400440738006036a038c531001101b6001815480d7000c44040698a6e0022033c00308e1019679a800880c7408400440619b2a002202fc6fb00110176346800880af1a2c004405589820022027c0031549012e0018a9e8093000c54d404780062ab2022c00311e1010e2f58008806317bc004402f80062802013c00304cd009600182ba803f1a9c004401b8d520022007c0031555001e40285428003002425d89c104b200342448d0f001200043b5808d104a3cd40578c0b0e3e00cc0074001801212ec004873f1936006c6698c2d09121d941128053243232d46878ce10132340c0628f770bba128c24f8729050e1a346888d190932371c5c88331083e0e340ea859d000e000200dcc2d0036008400180091382216439f8fd1235e46e40aa8159007617bc156401b8012000c060873f10b21e7c4e08c070096045465a8cc119c200540138d0f019e130c1e483b51fa246bc68d8d110396021419880011a1229040eb8046801f000c06d87b28007002425c80090006142c16984bb0349000e0048025009e2424001805d1219000e027800d003200b4001877d0f0a1f8c00788df18d2069c0d5400f801200bc15c88e3001a240c353801b0e062f4c30d80310086007c358846512220d2c00790428007002401782b9009e238c0068903004a00b4353801b0e0641cc46f8bd30c3600c4021891100061f6c25d806080071a1401681bd08ca1ac430d82710f1201248218045051e03b407885630aca053c001404f8012003401782b9009e1f943c38055143603bc4e789f680ab0024016804f0fca1e1c839800d00aa403c02b89c880ab0024016804f0fca1e1c8398271004a0154077818113b212ec0554055805a013c3f28787001a0b0c593404f80120094006804f00aa2c9c590805d89760024016802f0d4e003422b80a90072028c1bc8d2080ab0154004404f8012013c02bc61b0976002401786a7157d013e0048025001a015c02780551391015e004800d14c6015607784bb0195013e01681a7004a185c006805c804b0024006801905a600b401786a700360ae43818af1142a23fc077804f00aa3afc7988031004a182c25d82a716120e240b289c280ab002401782b9142a23fc0068af101de3f1a027c6bb009b19243238eba8087))) (q (q (ReplayFast.packedGroup 4 0x5c00980250cd619b40078609053212bc37785c90ae10096000800b0036014c04c801f00be01740128063092a01fc02d8a38804b000400580530136007c35a805d05220a5c03f80d3092a01c200dc0010016017c35a849b18c202f414880628027000400f800b001a270455f873f0dae1b642f6400f80021ad414b80c900c1002601280018042003c00480010ed6096402989c10912025c155400180121dac00d82591b6a27042448001104a14040148cb1009200ec0138b028013004c02a80310056002200dc01300ba01a42b3804300ea1b2c36080fd0b26204c069801b242211a2007c013001a002c007876b1816416c00486cd0d9e17b2014c00508ae0004077803c801f019403b871f00161dac00682591b6a014c4e085f5104a0264019800e8037015c00d86cb001a00d2009c00b005a00840098db50002096439f921900a6089402889c10912026404b8015104a0aac0e58501000a32aa009c03f004200a4005802d001a36d40138013005601a2009c02f0082004a013c01908ae0004051850115e205bc0084013804e06cc009805902de2704667404180d6050c79f833b008100be2bc81b280571cfc015806c805300bc014800d009d00a6022800b09e600fc016802900d2011c04081a901a100a636686cf0349003e0f984570002) (ReplayFast.packedGroup 3 0x140b78019000e1ab416a8009164e186c0118a630e9602b2004c00d005a013c0d4878114c5001e006800301de000459a400380420034003804f003200b400180470016005a001c00d000e013c00c8009001e000c011804a801f0034003804f0032019c0044007801600540b78021001a0064008810b000e1d143a3843b21721dfc3d5800f15e20a1401181a300810056010801b002a01ba00dc00d164200640044015801a00840168b210032002c00a8b59002f00e401b40158042008c5df4009809a3fe2000c0010011004e0279071009e00744e4400f809e272400e83108003000400d800b003e017c02e8051002a)) (q (ReplayFast.packedGroup 2 0x246c35680190012244c01182d518da02b4474400980060112002c00d0002000c48d8903121a055c00288ff1f2e13dc063400580062434000891b02ae01140028073000f147447440058006000448d8045012a23a2001c021001a001c356800301de013c00c800502de002484d80128013003400180ef009e) (ReplayFast.packedGroup 1 0x42002400080031236001446f802d00e6069c0034005801a001430d80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27528 : (runProg 6 (evenMask 217) (s27528,get4 s27528 0) p27528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h78 h84 h90 h93 h107 h108 h117 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s27528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1083,(R (R Z5440 u56 56) u120 120),Z1083,Z1083⟩,⟨Z1969,Z6404,Z1969,Z1969⟩,Z2735⟩,⟨⟨Z296,(R (R Z4243 u56 56) u120 120),Z296,Z296⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5576 u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2145,Z6940,Z2145,Z2145⟩,(R u57 Z3029 57)⟩,⟨⟨(R u107 Z535 107),(R Z4862 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1602 u93 93),(R Z5734 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2386 126),(R Z7690 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3302 126)⟩,⟨⟨Z804,(R Z5178 u84 84),Z804,Z804⟩,⟨Z1763,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1763,Z1763⟩,(R Z2582 u58 58),Z3566⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,(R Z5484 u117 117),Z1127,Z1127⟩,⟨(R u7 Z1996 7),(R Z6496 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2825⟩,⟨⟨(R u71 Z326 71),Z4528,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1378,Z5609,Z1378,Z1378⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7016,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z681 78),(R Z5060 u84 84),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1650,(R (R Z5771 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2431,Z7810,Z2431,Z2431⟩,Z3339⟩,⟨⟨Z859,(R Z5227 u93 93),Z859,Z859⟩,⟨Z1824,Z6104,Z1824,Z1824⟩,Z2620,Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1165 71),Z5508,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z6648,Z2052,Z2052⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4683 u56 56) u120 120),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5655,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u108 Z2282 108),(R Z7252 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z707 7),(R (R Z5105 u84 84) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5821,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2477 u44 44) u64 64),Z3428⟩,⟨⟨Z940,(R Z5264 u117 117),Z940,Z940⟩,⟨(R u68 Z1860 68),(R Z6194 u28 28),(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2657,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4035 u76 76) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R (R Z5547 u93 93) u117 117),Z1210,Z1210⟩,⟨(R Z2082 u120 120),Z6892,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z4809 u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,Z5697,Z1564,Z1564⟩,⟨Z2342,(R Z7526 u28 28),Z2342,Z2342⟩,Z3231⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R (R Z5844 u56 56) u120 120),Z1743,Z1743⟩,(R u57 Z2518 57),Z3505⟩,⟨⟨Z1023,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1023,Z1023⟩,⟨(R Z1920 u117 117),Z6300,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2682,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1102 u30 30),Z5448,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1974,Z6424,Z1974,Z1974⟩,Z2745⟩,⟨⟨(R u7 Z309 7),(R Z4371 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1358,(R (R Z5583 u93 93) u117 117),Z1358,Z1358⟩,⟨(R (R Z2160 u44 44) u58 58),Z6965,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z4886 u56 56) u76 76) u120 120),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1606,(R (R Z5740 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7736 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3318⟩,⟨⟨(R u1 Z817 1),(R Z5182 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),Z5947,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2587,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R Z5491 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z6536 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2849 u56 56)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4551,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1386,(R (R Z5629 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u107 Z2228 107),Z7026,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3119⟩,⟨⟨(R u78 Z687 78),(R Z5068 u84 84),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1655,Z5777,Z1655,Z1655⟩,Z2437,Z3375⟩,⟨⟨(R u26 Z879 26),(R Z5234 u93 93),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1847,Z6124,Z1847,Z1847⟩,Z2640,Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,Z6672,Z2057,Z2057⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z369 71),(R Z4719 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1469 u30 30),Z5664,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2299,Z7341,Z2299,Z2299⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z5826,Z1706,Z1706⟩,Z2489,Z3439⟩,⟨⟨Z958,(R (R Z5274 u56 56) u120 120),Z958,Z958⟩,⟨(R u108 (R u68 Z1864 68) 108),Z6226,(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,Z2662,Z3672⟩⟩,⟨⟨⟨Z247,(R Z4139 u84 84),Z247,Z247⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5559 u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2105 u43 43),Z6896,(R Z2105 u43 43),(R Z2105 u43 43)⟩,(R u121 Z2960 121)⟩,⟨⟨Z436,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z436,Z436⟩,⟨Z1574,(R (R Z5706 u56 56) u120 120),Z1574,Z1574⟩,⟨Z2347,(R Z7588 u28 28),Z2347,Z2347⟩,(R Z3235 u64 64)⟩,⟨⟨Z758,(R Z5151 u84 84),Z758,Z758⟩,⟨Z1750,(R (R Z5851 u56 56) u120 120),Z1750,Z1750⟩,(R u121 Z2541 121),Z3524⟩,⟨⟨Z1044,Z5312,Z1044,Z1044⟩,⟨Z1924,Z6328,Z1924,Z1924⟩,(R Z2691 u56 56),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z5457,Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6448,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2781 62)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1368,(R (R Z5595 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u108 Z2177 108),Z6980,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5749 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2411,(R Z7749 u28 28),Z2411,Z2411⟩,Z3323⟩,⟨⟨(R u65 Z843 65),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z6044,Z1797,Z1797⟩,Z2602,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u7 Z1143 7),Z5498,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z6562 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2869⟩,⟨⟨(R u7 Z338 7),Z4587,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1390,(R (R Z5644 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7129 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u78 Z696 78),(R Z5072 u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),(R Z5785 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2441,Z3384⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5244 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1851 68),Z6136,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2645,Z3632⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3880,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1182,(R Z5531 u93 93),Z1182,Z1182⟩,⟨Z2069,Z6884,Z2069,Z2069⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u1 Z392 1),(R (R Z4727 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1541 126),Z5680,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,(R Z7413 u28 28),Z2310,Z2310⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z723 7),(R Z5121 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R Z5834 u117 117),Z1724,Z1724⟩,(R u108 Z2497 108),Z3447⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5289 u56 56) u120 120),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1885,Z6244,Z1885,Z1885⟩,Z2666,Z3691⟩⟩,⟨⟨⟨(R Z271 u14 14),(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5565 u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2119 121),Z6905,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1585,(R (R Z5714 u56 56) u120 120),Z1585,Z1585⟩,⟨(R u62 Z2356 62),(R Z7592 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3258⟩,⟨⟨(R Z779 u14 14),(R Z5165 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1755,(R Z5858 u117 117),Z1755,Z1755⟩,(R Z2556 u117 117),Z3545⟩,⟨⟨(R Z1072 u117 117),(R Z5424 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1937,Z6356,Z1937,Z1937⟩,Z2706,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1123,(R Z5469 u117 117),Z1123,Z1123⟩,⟨(R u7 Z1990 7),Z6486,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z4460 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,Z5601,Z1373,Z1373⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6995 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1641,Z5762,Z1641,Z1641⟩,⟨(R Z2427 u43 43),(R Z7760 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3328⟩,⟨⟨(R u65 Z851 65),Z5216,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1814 u67 67),Z6056,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2611,Z3595⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1149 7),(R Z5504 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2024,Z6628,Z2024,Z2024⟩,(R (R Z2875 u117 117) u120 120)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4647,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1427,(R (R Z5650 u56 56) u120 120),Z1427,Z1427⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7178 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u78 Z702 78),(R Z5096 u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1689 65),Z5817,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2451,Z3390⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5258,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1856,Z6172,Z1856,Z1856⟩,Z2651,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1203,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1203,Z1203⟩,⟨Z2078,Z6888,Z2078,Z2078⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1554,(R (R Z5690 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2320,(R Z7502 u28 28),Z2320,Z2320⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z739 71),(R Z5140 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,(R (R Z5840 u56 56) u120 120),Z1734,Z1734⟩,Z2504,Z3498⟩,⟨⟨Z977,(R (R Z5300 u56 56) u120 120),Z977,Z977⟩,⟨Z1899,Z6260,Z1899,Z1899⟩,Z2674,Z3703⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4221,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u121 Z1276 121),(R Z5570 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6926,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3018⟩,⟨⟨Z493,(R (R (R Z4846 u56 56) u76 76) u120 120),Z493,Z493⟩,⟨Z1597,(R (R Z5729 u56 56) u120 120),Z1597,Z1597⟩,⟨(R u126 Z2377 126),(R Z7633 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3263⟩,⟨⟨(R u78 Z788 78),(R (R Z5174 u84 84) u117 117),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1759,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1759,Z1759⟩,Z2566,Z3550⟩,⟨⟨Z1076,(R Z5429 u93 93),Z1076,Z1076⟩,⟨Z1954,Z6380,Z1954,Z1954⟩,(R (R Z2718 u84 84) u120 120),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,Z5441,Z1088,Z1088⟩,⟨Z1971,(R Z6410 u28 28),Z1971,Z1971⟩,Z2740⟩,⟨⟨(R u7 Z302 7),(R (R Z4244 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5578 u56 56) u93 93) u120 120),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2154,(R Z6949 u28 28),Z2154,Z2154⟩,(R u57 Z3031 57)⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1603 u93 93),(R (R Z5735 u56 56) u120 120),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2388 126),(R Z7692 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z809 u76 76),(R (R Z5179 u84 84) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1764,(R (R (R Z5870 u56 56) u117 117) u120 120),Z1764,Z1764⟩,(R Z2584 u58 58),Z3568⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1128,(R (R Z5485 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z6500,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2836⟩,⟨⟨(R u71 Z330 71),(R (R Z4541 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1379,Z5611,Z1379,Z1379⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7017,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z683 78),(R Z5065 u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1651,Z5772,Z1651,Z1651⟩,(R u107 Z2433 107),Z3341⟩,⟨⟨Z864,(R Z5229 u93 93),Z864,Z864⟩,⟨Z1830,Z6108,Z1830,Z1830⟩,Z2623,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),(R Z5509 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2053 u56 56),Z6652,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4699 u56 56) u120 120),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5656,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 Z2285 108),(R Z7254 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z710 7),(R (R Z5108 u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5822,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2480 u44 44) u64 64),Z3430⟩,⟨⟨Z942,(R (R Z5265 u56 56) u120 120),Z942,Z942⟩,⟨(R u108 Z1861 108),(R Z6196 u28 28),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z2658,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4121 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1222,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1222,Z1222⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1566,(R (R Z5699 u56 56) u120 120),Z1566,Z1566⟩,⟨Z2344,(R Z7529 u28 28),Z2344,Z2344⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z748 71),(R Z5146 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1744,Z1744⟩,(R u57 Z2521 57),Z3506⟩,⟨⟨Z1032,(R Z5309 u117 117),Z1032,Z1032⟩,⟨(R Z1921 u117 117),Z6304,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z2686,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,(R (R Z5451 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1975,Z6428,Z1975,Z1975⟩,Z2772⟩,⟨⟨(R u7 Z310 7),(R Z4391 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5584 u56 56) u93 93) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2161 u58 58),(R Z6972 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R Z4890 u76 76) u117 117),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1614,(R (R Z5744 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7739 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3319⟩,⟨⟨(R u1 Z819 1),(R (R Z5183 u84 84) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1790 u43 43),Z6030,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2589,Z3574⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),Z5494,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z6548 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2850 u56 56)⟩,⟨⟨Z334,Z4559,Z334,Z334⟩,⟨Z1387,(R (R Z5635 u56 56) u120 120),Z1387,Z1387⟩,⟨(R u107 Z2230 107),(R Z7085 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3124⟩,⟨⟨(R u78 Z691 78),(R (R Z5069 u84 84) u117 117),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1656,Z5778,Z1656,Z1656⟩,(R u107 Z2438 107),Z3378⟩,⟨⟨(R u26 Z882 26),Z5236,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u68 Z1848 68),Z6128,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2642,Z3618⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3877,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z5519 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z6688,Z2058,Z2058⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z370 71),(R Z4720 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1470 u30 30),Z5665,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2300,(R Z7359 u28 28),Z2300,Z2300⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z719 7),(R Z5115 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5828 u117 117),Z1712,Z1712⟩,Z2490,Z3443⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5276,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1871,Z6232,Z1871,Z1871⟩,Z2663,Z3677⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4143 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5560 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6898,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z440,(R (R Z4824 u76 76) u93 93),Z440,Z440⟩,⟨Z1578,Z5709,Z1578,Z1578⟩,⟨Z2348,(R Z7589 u28 28),Z2348,Z2348⟩,Z3254⟩,⟨⟨Z764,(R (R Z5153 u84 84) u117 117),Z764,Z764⟩,⟨Z1751,Z5852,Z1751,Z1751⟩,(R u121 Z2542 121),Z3525⟩,⟨⟨Z1046,(R Z5419 u93 93),Z1046,Z1046⟩,⟨Z1925,Z6332,Z1925,Z1925⟩,Z2694,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,Z5458,Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R Z6456 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z317 7),(R Z4419 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1369,Z5597,Z1369,Z1369⟩,⟨Z2187,(R Z6982 u28 28),Z2187,Z2187⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z621 u14 14),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1637,(R (R Z5750 u56 56) u120 120),Z1637,Z1637⟩,⟨(R Z2423 u43 43),(R Z7752 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3324⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1799 107),Z6046,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2607,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3859,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u7 Z1145 7),(R (R Z5500 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z6563 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2872 u117 117) u120 120)⟩,⟨⟨(R u7 Z342 7),Z4623,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1391,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z7130 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u78 Z699 78),(R (R Z5088 u84 84) u93 93),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u1 Z1666 1),(R (R Z5786 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2443,Z3385⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5245,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z1852 108),Z6162,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2646,Z3633⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3881,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1184,(R Z5534 u93 93),Z1184,Z1184⟩,⟨Z2071,Z6885,Z2071,Z2071⟩,(R u121 Z2949 121)⟩,⟨⟨(R u1 Z396 1),(R (R Z4751 u76 76) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5681,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2316,(R Z7448 u28 28),Z2316,Z2316⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R (R Z5835 u56 56) u120 120),Z1726,Z1726⟩,(R u108 Z2498 108),Z3469⟩,⟨⟨(R Z969 u67 67),Z5292,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1893,Z6248,Z1893,Z1893⟩,Z2668,Z3692⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4187 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5566 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6911,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u78 Z473 78),(R Z4838 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1586,Z5725,Z1586,Z1586⟩,⟨(R u62 Z2360 62),(R Z7594 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3259⟩,⟨⟨(R Z780 u14 14),(R (R Z5168 u84 84) u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1756,(R Z5859 u117 117),Z1756,Z1756⟩,Z2560,Z3546⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5425 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1948,(R Z6362 u28 28),Z1948,Z1948⟩,(R (R Z2714 u84 84) u120 120),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,(R (R Z5470 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z6488,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z322 71),Z4467,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1374,Z5602,Z1374,Z1374⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6996 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3071⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4902 u56 56) u76 76) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1643,(R (R Z5765 u56 56) u120 120),Z1643,Z1643⟩,⟨(R u107 Z2428 107),(R Z7761 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3331⟩,⟨⟨(R u65 Z853 65),(R Z5218 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z6064 u28 28),Z1818,Z1818⟩,Z2612,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),(R Z5505 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6632,Z2030,Z2030⟩,(R Z2877 u117 117)⟩,⟨⟨(R u71 Z362 71),Z4652,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5651 u56 56) u120 120),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7217 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u78 Z703 78),(R Z5097 u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1692 65),Z5818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2454,Z3424⟩,⟨⟨Z917,Z5260,Z917,Z917⟩,⟨(R u68 Z1857 68),Z6176,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2652,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3983 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5541 u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2079 u120 120),Z6889,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z421 65),(R Z4771 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,Z5693,Z1557,Z1557⟩,⟨Z2334,Z7510,Z2334,Z2334⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z740 71),(R Z5141 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,Z5841,Z1735,Z1735⟩,Z2507,Z3500⟩,⟨⟨Z983,Z5301,Z983,Z983⟩,⟨Z1902,Z6284,Z1902,Z1902⟩,Z2675,Z3707⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4224,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1277 121),(R Z5571 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6929,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3019 57)⟩,⟨⟨Z514,(R Z4849 u76 76),Z514,Z514⟩,⟨Z1598,Z5731,Z1598,Z1598⟩,⟨(R u126 Z2380 126),Z7641,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u78 Z798 78),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1760,(R (R Z5866 u56 56) u120 120),Z1760,Z1760⟩,Z2572,Z3551⟩,⟨⟨Z1077,Z5431,Z1077,Z1077⟩,⟨Z1957,Z6382,Z1957,Z1957⟩,Z2722,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3764,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1098 u30 30),Z5443,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1972,(R Z6412 u28 28),Z1972,Z1972⟩,Z2741⟩,⟨⟨(R u7 Z304 7),Z4251,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6957,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z4880 u56 56) u76 76) u120 120),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1604,Z5737,Z1604,Z1604⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7695 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,(R u126 Z3306 126)⟩,⟨⟨Z811,(R (R (R Z5180 u56 56) u84 84) u120 120),Z811,Z811⟩,⟨(R Z1787 u43 43),(R Z5871 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R Z2585 u58 58),Z3569⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3825,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1129,Z5488,Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z6532,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2843⟩,⟨⟨(R u71 Z331 71),(R (R Z4543 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1381,(R (R Z5614 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7022,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3102⟩,⟨⟨(R u78 Z684 78),(R Z5066 u84 84),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1652,(R Z5775 u117 117),Z1652,Z1652⟩,(R u107 Z2434 107),Z3372⟩,⟨⟨(R u26 Z873 26),(R (R Z5231 u93 93) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1844 u4 4) u44 44),Z6116,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,Z2632,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5515 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2054 u56 56),Z6656,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5657,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z7322 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z713 7),(R (R Z5109 u84 84) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5824 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u108 Z2485 108),Z3433⟩,⟨⟨Z943,Z5271,Z943,Z943⟩,⟨(R u108 (R u68 Z1862 68) 108),Z6200,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,Z2660,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4123 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1229 u84 84),(R Z5549 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2089 57),Z6894,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4820 u76 76) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1571,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1571,Z1571⟩,⟨Z2345,(R Z7568 u28 28),Z2345,Z2345⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z749 71),(R Z5149 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,(R Z5848 u117 117),Z1746,Z1746⟩,(R u57 Z2522 57),Z3512⟩,⟨⟨Z1038,(R (R Z5310 u56 56) u120 120),Z1038,Z1038⟩,⟨(R Z1922 u117 117),(R Z6312 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R Z2687 u56 56),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,Z5453,Z1105,Z1105⟩,⟨Z1976,Z6442,Z1976,Z1976⟩,(R u62 Z2777 62)⟩,⟨⟨(R u7 Z314 7),(R (R Z4408 u93 93) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5585 u56 56) u93 93) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6973,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,(R u121 Z3048 121)⟩,⟨⟨Z599,(R (R (R Z4891 u56 56) u76 76) u120 120),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5746,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R Z7742 u28 28),Z2401,Z2401⟩,Z3320⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),Z6031,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2592,Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3840,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R Z5495 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z6552 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2851⟩,⟨⟨(R u7 Z336 7),(R (R Z4579 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1388,(R (R Z5640 u56 56) u120 120),Z1388,Z1388⟩,⟨(R u107 Z2233 107),(R Z7097 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1658,(R (R Z5780 u56 56) u120 120),Z1658,Z1658⟩,(R u107 Z2439 107),Z3380⟩,⟨⟨Z897,Z5241,Z897,Z897⟩,⟨(R u108 Z1849 108),(R Z6130 u28 28),(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2643,Z3619⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3878,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u71 Z1175 71),(R (R Z5528 u93 93) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2061,Z6708,Z2061,Z2061⟩,(R u57 Z2946 57)⟩,⟨⟨Z387,(R (R Z4723 u56 56) u120 120),Z387,Z387⟩,⟨(R Z1471 u30 30),Z5666,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2302,(R Z7360 u28 28),Z2302,Z2302⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z720 7),(R Z5116 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,(R (R Z5829 u56 56) u120 120),Z1720,Z1720⟩,(R u108 Z2491 108),Z3445⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5285,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1873,Z6236,Z1873,Z1873⟩,Z2664,Z3689⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5562 u93 93) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),Z6899,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u26 Z450 26),(R Z4832 u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1579,Z5710,Z1579,Z1579⟩,⟨(R u62 Z2351 62),(R Z7590 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3255⟩,⟨⟨Z775,(R (R (R Z5154 u56 56) u84 84) u120 120),Z775,Z775⟩,⟨Z1752,(R (R Z5854 u56 56) u120 120),Z1752,Z1752⟩,(R u121 Z2547 121),Z3528⟩,⟨⟨Z1050,(R Z5420 u93 93),Z1050,Z1050⟩,⟨Z1928,Z6342,Z1928,Z1928⟩,Z2695,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,(R (R Z5461 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z6468,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z318 71),Z4443,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1370,Z5598,Z1370,Z1370⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6990,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z625,(R (R Z4899 u76 76) u117 117),Z625,Z625⟩,⟨Z1638,(R (R Z5751 u56 56) u120 120),Z1638,Z1638⟩,⟨Z2425,(R Z7753 u28 28),Z2425,Z2425⟩,Z3325⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1805 107),Z6048,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2608,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u7 Z1146 7),Z5502,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z6568 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2873 u117 117) u120 120)⟩,⟨⟨(R u7 Z343 7),Z4624,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1392,(R Z5648 u117 117),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z7132 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨(R u78 Z700 78),(R Z5090 u84 84),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u1 Z1668 1),(R (R Z5787 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u107 Z2444 107),Z3386⟩,⟨⟨(R Z913 u84 84),(R (R Z5255 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z6164,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,Z2647,Z3642⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3882,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1193,(R Z5535 u93 93),Z1193,Z1193⟩,⟨Z2074,Z6886,Z2074,Z2074⟩,(R u121 Z2950 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4762 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5684 u56 56) u120 120),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2318,(R Z7451 u28 28),Z2318,Z2318⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z733 71),(R Z5125 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R (R Z5836 u56 56) u120 120),Z1729,Z1729⟩,(R u108 Z2499 108),Z3470⟩,⟨⟨Z971,(R (R Z5295 u56 56) u120 120),Z971,Z971⟩,⟨Z1894,Z6252,Z1894,Z1894⟩,Z2669,Z3694⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4199 u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u57 Z1248 57),(R (R Z5568 u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6920,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u78 Z484 78),(R Z4839 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1588,Z5727,Z1588,Z1588⟩,⟨(R u62 Z2362 62),(R Z7595 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3260⟩,⟨⟨(R Z782 u14 14),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1757,(R (R Z5860 u56 56) u120 120),Z1757,Z1757⟩,Z2561,Z3547⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5427 u93 93) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1950,Z6370,Z1950,Z1950⟩,(R (R Z2715 u84 84) u120 120),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3820,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1125,Z5481,Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z6492,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z324 71),(R (R Z4504 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1375,(R Z5604 u117 117),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6999 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z679 78),(R Z5058 u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1646,Z5766,Z1646,Z1646⟩,⟨Z2429,(R Z7766 u28 28),Z2429,Z2429⟩,Z3333⟩,⟨⟨(R u65 Z854 65),(R (R Z5219 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z6080,Z1819,Z1819⟩,Z2613,Z3606⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1161 71),(R (R Z5506 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z6636,Z2041,Z2041⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4663 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5652,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2279 108),Z7225,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u78 Z704 78),(R (R (R Z5099 u56 56) u84 84) u120 120),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1694 65),(R Z5819 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2463,Z3425⟩,⟨⟨Z926,Z5261,Z926,Z926⟩,⟨(R u108 Z1858 108),Z6184,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2655,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3995 u76 76) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5543 u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2080 u120 120),Z6890,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u65 Z422 65),(R Z4778 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1560,(R (R Z5695 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2336,(R Z7512 u28 28),Z2336,Z2336⟩,(R u126 Z3210 126)⟩,⟨⟨(R u71 Z742 71),(R Z5142 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,Z5842,Z1739,Z1739⟩,(R u57 Z2509 57),Z3501⟩,⟨⟨(R (R Z995 u4 4) u28 28),Z5302,(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1908,Z6292,Z1908,Z1908⟩,Z2680,Z3708⟩⟩,⟨⟨⟨Z292,Z4227,Z292,Z292⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5573 u93 93) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2136,Z6931,Z2136,Z2136⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z515 u43 43),(R Z4853 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1600 u93 93),Z5732,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2382 126),(R Z7650 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u78 Z799 78),(R Z5176 u84 84),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1761,(R (R Z5867 u56 56) u120 120),Z1761,Z1761⟩,Z2576,Z3563⟩,⟨⟨Z1079,Z5437,Z1079,Z1079⟩,⟨Z1963,Z6394,Z1963,Z1963⟩,Z2723,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1101 u30 30),Z5447,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1973,Z6420,Z1973,Z1973⟩,Z2744⟩,⟨⟨(R u7 Z308 7),(R (R Z4360 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1341,(R (R Z5582 u93 93) u117 117),Z1341,Z1341⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6961 u28 28),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,(R u121 Z3045 121)⟩,⟨⟨Z547,(R Z4883 u76 76),Z547,Z547⟩,⟨(R Z1605 u93 93),(R Z5739 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 Z2391 126),(R Z7696 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z5181 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R (R Z5872 u56 56) u120 120),Z1788,Z1788⟩,(R Z2586 u58 58),Z3570⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R u7 Z1132 7),(R Z5490 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R Z6534 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u71 Z332 71),(R (R Z4544 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,Z5625,Z1384,Z1384⟩,⟨(R u107 Z2226 107),Z7024,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u78 Z686 78),(R Z5067 u84 84),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1654,(R (R Z5776 u56 56) u120 120),Z1654,Z1654⟩,Z2435,Z3373⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u108 Z1846 108),Z6120,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2635,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u56 56),Z6668,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,(R (R Z5660 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2295,Z7337,Z2295,Z2295⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R (R Z5825 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u108 Z2487 108),Z3437⟩,⟨⟨Z954,(R Z5273 u117 117),Z954,Z954⟩,⟨(R u68 Z1863 68),Z6212,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2661,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4124 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5550 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),Z6895,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1572,(R (R Z5705 u56 56) u120 120),Z1572,Z1572⟩,⟨Z2346,(R Z7578 u28 28),Z2346,Z2346⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z751 71),(R Z5150 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1749,(R (R Z5850 u56 56) u120 120),Z1749,Z1749⟩,(R u121 Z2535 121),Z3519⟩,⟨⟨Z1041,(R (R Z5311 u56 56) u120 120),Z1041,Z1041⟩,⟨(R Z1923 u117 117),Z6316,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R Z2689 u56 56),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1106,Z5456,Z1106,Z1106⟩,⟨Z1977,Z6444,Z1977,Z1977⟩,(R u62 Z2780 62)⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R Z5586 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2171,Z6976,Z2171,Z2171⟩,(R u121 Z3055 121)⟩,⟨⟨Z615,(R Z4893 u76 76),Z615,Z615⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2404,(R Z7743 u28 28),Z2404,Z2404⟩,Z3322⟩,⟨⟨(R u65 Z840 65),(R Z5186 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1793 107),Z6032,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2596,Z3579⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R (R Z5496 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z6560 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2868⟩,⟨⟨(R u7 Z337 7),(R (R Z4580 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,Z5642,Z1389,Z1389⟩,⟨(R u107 Z2241 107),(R Z7118 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u78 Z693 78),(R Z5071 u84 84),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1659,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1659,Z1659⟩,(R u107 Z2440 107),Z3382⟩,⟨⟨Z909,(R Z5243 u117 117),Z909,Z909⟩,⟨Z1850,(R Z6132 u28 28),Z1850,Z1850⟩,Z2644,Z3620⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3879,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1177,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1177,Z1177⟩,⟨Z2067,Z6710,Z2067,Z2067⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4724 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1472 u30 30),(R (R Z5669 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2308,(R Z7401 u28 28),Z2308,Z2308⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z722 7),(R Z5117 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1723,Z1723⟩,Z2495,Z3446⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5288 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1879,Z6240,Z1879,Z1879⟩,Z2665,Z3690⟩⟩,⟨⟨⟨Z270,(R (R (R Z4179 u56 56) u84 84) u120 120),Z270,Z270⟩,⟨Z1235,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z6900,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u26 Z456 26),(R (R Z4834 u76 76) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1584,(R Z5713 u117 117),Z1584,Z1584⟩,⟨(R u62 Z2354 62),(R Z7591 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3257⟩,⟨⟨Z777,(R Z5156 u84 84),Z777,Z777⟩,⟨Z1754,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1754,Z1754⟩,(R u121 Z2548 121),Z3531⟩,⟨⟨(R Z1070 u93 93),(R Z5421 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1931,Z6348,Z1931,Z1931⟩,Z2700,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,Z5467,Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z6472,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z320 71),(R (R Z4459 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,Z5600,Z1372,Z1372⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6993 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z629 78),(R (R Z4900 u76 76) u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1640,Z5761,Z1640,Z1640⟩,⟨(R Z2426 u43 43),(R Z7754 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3326⟩,⟨⟨(R u65 Z849 65),(R Z5208 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1808 107),Z6052,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2610,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u7 Z1148 7),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z6592,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2874 u117 117) u120 120)⟩,⟨⟨(R u7 Z344 7),(R (R Z4640 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z5649 u117 117),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7158,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u78 Z701 78),(R Z5094 u84 84),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u1 Z1672 1),Z5788,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u107 Z2446 107),Z3388⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5257,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1854 68),Z6168,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2649,Z3644⟩⟩,⟨⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1194,(R (R Z5538 u93 93) u117 117),Z1194,Z1194⟩,⟨(R Z2077 u120 120),Z6887,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z5687,Z1553,Z1553⟩,⟨Z2319,(R Z7491 u28 28),Z2319,Z2319⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,(R Z5839 u117 117),Z1732,Z1732⟩,Z2500,Z3472⟩,⟨⟨Z974,(R Z5299 u117 117),Z974,Z974⟩,⟨Z1897,(R Z6256 u28 28),Z1897,Z1897⟩,Z2670,Z3696⟩⟩,⟨⟨⟨Z289,Z4203,Z289,Z289⟩,⟨(R u57 Z1254 57),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6923,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4843 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1589,(R Z5728 u117 117),Z1589,Z1589⟩,⟨(R u62 Z2365 62),(R Z7596 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3261⟩,⟨⟨(R u78 Z787 78),(R Z5172 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1758,(R (R Z5861 u56 56) u120 120),Z1758,Z1758⟩,Z2563,Z3548⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5428 u56 56) u93 93) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1951,Z6372,Z1951,Z1951⟩,(R (R Z2717 u84 84) u120 120),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1126,Z5482,Z1126,Z1126⟩,⟨(R u7 Z1995 7),(R Z6494 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z2821 u117 117) u120 120)⟩,⟨⟨(R u71 Z325 71),Z4524,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1376,(R (R Z5605 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7003,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z680 78),(R (R Z5059 u84 84) u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1649,Z5768,Z1649,Z1649⟩,⟨Z2430,(R Z7768 u28 28),Z2430,Z2430⟩,Z3337⟩,⟨⟨(R u65 Z856 65),Z5221,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,Z6100,Z1821,Z1821⟩,Z2619,Z3609⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),(R (R Z5507 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,Z6644,Z2048,Z2048⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z364 71),Z4671,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5653,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u108 Z2280 108),(R Z7248 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z705,(R (R Z5104 u84 84) u93 93),Z705,Z705⟩,⟨(R u65 Z1695 65),(R (R Z5820 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2475 u44 44) u64 64),Z3427⟩,⟨⟨Z938,Z5262,Z938,Z938⟩,⟨(R u108 (R u68 Z1859 68) 108),Z6188,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,Z2656,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4019 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u56 56),(R Z5545 u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2081 u120 120),(R Z6891 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1563,Z5696,Z1563,Z1563⟩,⟨Z2339,Z7520,Z2339,Z2339⟩,Z3211⟩,⟨⟨(R u71 Z745 71),(R (R Z5144 u84 84) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,(R Z5843 u117 117),Z1741,Z1741⟩,(R u57 Z2512 57),Z3503⟩,⟨⟨(R (R Z996 u4 4) u28 28),(R (R Z5304 u56 56) u120 120),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1919,Z6296,Z1919,Z1919⟩,Z2681,Z3710⟩⟩,⟨⟨⟨(R u78 Z293 78),(R Z4240 u117 117),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5574 u56 56) u93 93) u120 120),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2141,Z6934,Z2141,Z2141⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z519 u43 43),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1601 u93 93),Z5733,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7689 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u78 Z800 78),(R Z5177 u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1762,Z5868,Z1762,Z1762⟩,(R Z2581 u58 58),Z3564⟩,⟨⟨Z1082,(R Z5439 u117 117),Z1082,Z1082⟩,⟨Z1966,Z6400,Z1966,Z1966⟩,Z2732,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27528 ok27528)
