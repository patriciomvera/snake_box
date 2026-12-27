import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33846 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 8191327237512327004198) (lf 90117)) (node (lf 2885984291) (lf 1144000075715264540) (lf 2885984291) (lf 2885984291)) (node (lf 5973352457) (lf 963886874261880890) (lf 5973352457) (lf 5973352457)) (node (lf 9003074083391570215076) (lf 138001460625470) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1663115) (lf 2953117707) (lf 118760812511306) (lf 1663115)) (node (lf 26941055131661) (lf 1026937269984591912) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223377) (lf 1035945569153761366) (lf 6510223377) (lf 6510223377)) (node (lf 16175186096) (lf 101165807435784) (lf 16175186096) (lf 16175186096))) (node (node (lf 1220629) (lf 1144037459110920199) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 119853881704492) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288983) (lf 1130485979774369812) (lf 6510288983) (lf 6510288983)) (node (lf 1941725) (lf 90169349013516) (lf 1941725) (lf 1941725))) (node (node (lf 2214830107) (lf 1026937269984591896) (lf 2214830107) (lf 2214830107)) (node (lf 35738356162593) (lf 1117010363385823284) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451359) (lf 1130494776941264932) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162407) (lf 882787995705966614) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3441009) (lf 108863462883376) (lf 1204359)) (node (lf 29139809902627) (lf 1080949679992946716) (lf 29139809902627) (lf 29139809902627)) (node (lf 120410282221763) (lf 123152416636986) (lf 120410282221763) (lf 120410282221763)) (node (lf 1108012517094375590) (lf 1130522267014070342) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253959) (lf 119852807585799) (lf 253959) (lf 253959)) (node (lf 7449468967) (lf 1144039658134208552) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 9150621011627589025888) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 999890383049900040) (lf 2023635) (lf 2023635))) (node (node (lf 47830433718291) (lf 963856087935844376) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651826838) (lf 918834384642424884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 1130491477466808342) (lf 123709622509781) (lf 123709622509781)) (node (lf 3219847) (lf 84672327663636) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 1144037459110920216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 1144040757645852724) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612319) (lf 1130496976098770982) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326257) (lf 7305793443383040573466) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 118759604551760) (lf 2483134469)) (node (lf 56628540153895) (lf 139646432804904) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886822541) (lf 9150593972437638709312) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897103) (lf 1130525566756962392) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695903) (lf 100064886734902) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 126450682724396) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002018649834406036) (lf 137999446966280) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 104458973855752) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 3892674584) (lf 13745439023113) (lf 13745439023113)) (node (lf 532533) (lf 136347495383092) (lf 532533) (lf 532533)) (node (lf 122610245066907) (lf 1130493676758532122) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195149) (lf 93468420816916) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 954848888547016732) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 9371810780636921724982) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738332016672) (lf 1130511270018580522) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424585) (lf 122056528871456) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1237127) (lf 117656804573208) (lf 7969885260326791331908) (lf 1237127)) (node (lf 1333091880732508168) (lf 105557411708968) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449731143) (lf 9150566961834990714964) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 720657306387382280) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879587985) (lf 1035933476472012864) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 126450682773548) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881943) (lf 1130485979237498892) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 655368) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 1144014369366392856) (lf 50031738707987) (lf 50031738707987)) (node (lf 96114251522628260181950494) (lf 1026932871938015284) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832803997) (lf 1130493677161185312) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 122055723565076) (lf 3293463) (lf 3293463))) (node (node (lf 87046201075363972785569808) (lf 1116978477548339228) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 127008023044291) (lf 9150593966940080570422) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007363) (lf 1130525564072607792) (lf 15504007363) (lf 15504007363)) (node (lf 3539285) (lf 11006509092) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286727) (lf 3457381) (lf 7453277332776530870314) (lf 286727)) (node (lf 3422904355) (lf 8412670146501176623132) (lf 3422904355) (lf 3422904355)) (node (lf 1477229061658411016) (lf 1144030862041055290) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 65427854647335) (lf 16845881406) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 81000833945388945089052676) (lf 100064618266664) (lf 15972810832) (lf 81000833945388945089052676)) (node (lf 3288703013) (lf 1008926169741606952) (lf 3288703013) (lf 3288703013)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 974899) (lf 999887084514967560) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 131950455947370) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 1080987063388209196) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401625) (lf 1130493676355878932) (lf 5973401625) (lf 5973401625)) (node (lf 1720444884563640382) (lf 93467883945996) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214830101) (lf 1117009263874179096) (lf 2214830101) (lf 2214830101)) (node (lf 106115288670369) (lf 1144034160575987764) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658228184424395685918) (lf 134702523777060) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309863) (lf 108861718052886) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3359091) (lf 130853695766576) (lf 1335435)) (node (lf 55528894308389) (lf 100059182366760) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982089117834) (lf 1080990361923141690) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1630363545429098570) (lf 1130534361642156102) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187979) (lf 100064886702132) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 131948912394280) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522516036) (lf 1035953265735155812) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056371) (lf 882802288551657480) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 1116978477548142616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16644513974) (lf 1116992771199516724) (lf 16644513974) (lf 16644513974)) (node (lf 1117015867454570708) (lf 1130500273559961622) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3285391) (lf 720657309608706068) (lf 3285391) (lf 3285391))) (node (node (lf 2214846487) (lf 139646433312792) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 1144050653250650164) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 1130511269750145062) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359031) (lf 90170691190816) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 14497022040) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 112155286732840) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1062970472097464460) (lf 9150539935839179931724) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 61030076833871) (lf 16846143582) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1140957193) (lf 963870384875814966) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645491191824) (lf 139646432870444) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775720983) (lf 138000118136840) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 107757508788232) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346057) (lf 125351036813336) (lf 48929945346057) (lf 48929945346057)) (node (lf 434205) (lf 963875879145439284) (lf 434205) (lf 434205)) (node (lf 9224371956933029675162) (lf 138001058578458) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162383) (lf 972878684514615316) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 1116978477548273692) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964839618) (lf 9371864823832450269238) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123709890961569) (lf 1130522265135022122) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260747) (lf 91270471270436) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1677860873) (lf 125353386082328) (lf 13153992772) (lf 1677860873)) (node (lf 58827831877675) (lf 7114014760) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 9150611997831264501844) (lf 16040714443) (lf 16040714443)) (node (lf 1144046262788145326) (lf 972858889278226440) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1812111379) (lf 1080976069815566412) (lf 1812111379) (lf 1812111379)) (node (lf 100067571941522) (lf 139646432919596) (lf 100067571941522) (lf 100067571941522)) (node (lf 122609976533143) (lf 1130494775330652172) (lf 122609976533143) (lf 122609976533143)) (node (lf 25233924184) (lf 15972810760) (lf 25233924184) (lf 25233924184))) (node (node (lf 85232590957989897410068490) (lf 7114014744) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117039) (lf 963886874261880884) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034775) (lf 134702523744288) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522841) (lf 7969714098252183502870) (lf 3522841) (lf 3522841))) (node (node (lf 106113677893777) (lf 8412535038512355262492) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035945575395639430) (lf 9371981917422762115126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 195719848542276) (lf 138001461477438) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359067) (lf 7969786164642314584102) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 972878685991010346) (lf 548883)) (node (lf 15235063971) (lf 9371900838335818137628) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 117654858416186) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526567) (lf 138001863278660) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112710479093893) (lf 123154362794024) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 1080983764853276712) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 8855473103149164445786) (lf 5839151123) (lf 5839151123)) (node (lf 1666396739890462770) (lf 855774093314916360) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670547) (lf 85764591550488) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642841255) (lf 126450951569452) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 138001058529300) (lf 53332287332377) (lf 53332287332377)) (node (lf 140203773386943) (lf 9395896332) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 121506840682651) (lf 1035945568885194776) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115221553312) (lf 1117015860944044084) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202833862871) (lf 1130512369127571492) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195179) (lf 122055857782806) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3408249) (lf 909834889216999492) (lf 1597603)) (node (lf 15302172834) (lf 116553870049320) (lf 15302172834) (lf 15302172834)) (node (lf 1495239061920104516) (lf 139646433312826) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177933) (lf 16443326538) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695889) (lf 116557292929076) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 3892740140) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237843) (lf 1144039658134257764) (lf 121510599237843) (lf 121510599237843)) (node (lf 9224480056518695862450) (lf 11811553288) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782145171) (lf 3892641816) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341787) (lf 116553870164020) (lf 4228341787) (lf 4228341787)) (node (lf 136354476007638) (lf 1130514567211335702) (lf 136354476007638) (lf 136354476007638)) (node (lf 3514795) (lf 6272631656766815633428) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 85765799608348) (lf 4228112411) (lf 4228112411)) (node (lf 5704884293) (lf 981884780365168694) (lf 5704884293) (lf 5704884293)) (node (lf 9371950412022486253726) (lf 1130522264866586662) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3309887) (lf 882793493264105504) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221666949) (lf 85770966892568) (lf 882809985938522174) (lf 13221666949)) (node (lf 1035923583015338118) (lf 125351036878888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 9150611993433217990732) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332567638062) (lf 666609712007053320) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214731785) (lf 119855827861562) (lf 2214731785) (lf 2214731785)) (node (lf 105564995960976) (lf 1144014369366392876) (lf 105564995960976) (lf 105564995960976)) (node (lf 65426780905495) (lf 138001997414408) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130775) (lf 108857020432392) (lf 16712130775) (lf 16712130775))) (node (node (lf 48930482233353) (lf 117653515960344) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823350956091) (lf 105560230330420) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305051) (lf 1130514567479771162) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 891794095449096212) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 918820090991247388) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 8265105215404137693238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709823844512) (lf 1130534359763107882) (lf 123709823844512) (lf 123709823844512)) (node (lf 3440973) (lf 7010555471708161441828) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1138699) (lf 139647037456408) (lf 972886377069412422) (lf 1138699)) (node (lf 90068884532267570048622602) (lf 1026926274868150312) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1071978770998051014) (lf 1080980466318524500) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856716849) (lf 891795194289242120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 1008923970718318603) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 963886874261880876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076770979996205891734) (lf 1130507969470382092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521802424) (lf 6272568601973985820684) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 711654513434574986) (lf 1144019866924613656) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 1080980466318344244) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690001999) (lf 1130512368859136032) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293467) (lf 90170020102166) (lf 3293467) (lf 3293467))) (node (node (lf 864779649745649808) (lf 864776894657544220) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5973270597) (lf 963875879145439290) (lf 5973270597) (lf 5973270597)) (node (lf 195719848296484) (lf 16845832272) (lf 195719848296484) (lf 195719848296484)) (node (lf 3277151) (lf 999900283486847014) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 12349472816) (lf 1138821)) (node (lf 12013887651) (lf 1008892085552283676) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 1008926169741606970) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805189808295) (lf 1130534361507938372) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918820095555379338) (lf 3490021387) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3154468903) (lf 1117015860944044072) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1144034160576118874) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 882796790993436680) (lf 2007251) (lf 2007251))) (node (node (lf 116558702747794) (lf 85765799510040) (lf 116558702747794) (lf 116558702747794)) (node (lf 7010591510958326464662) (lf 136347495776300) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 137998642053140) (lf 8120967257) (lf 8120967257)) (node (lf 1148555359906676926) (lf 7969669061156398088212) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 121506840682637) (lf 1144034160575987736) (lf 121506840682637) (lf 121506840682637)) (node (lf 6644359235) (lf 1144039658134208564) (lf 6644359235) (lf 6644359235)) (node (lf 122610245099727) (lf 1130525563267301412) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211569) (lf 6493992588950267789338) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 972886383511928902) (lf 1409359877)) (node (lf 15302172804) (lf 126450682658856) (lf 15302172804) (lf 15302172804)) (node (lf 130305886871749) (lf 9371900858127027437632) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929895) (lf 138003608223824) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302663) (lf 126452897726516) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 117653515960364) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510599237829) (lf 137998104625160) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 122058139484168) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 131948911853592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532539) (lf 125351036928052) (lf 532539) (lf 532539)) (node (lf 52232909840411) (lf 16442900502) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 90169885884436) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 1116978477548240924) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1144014369366425654) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 1130534359494672422) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227975) (lf 108862389141536) (lf 3227975) (lf 3227975)))) (node (node (node (lf 73735) (lf 9060122648) (lf 12751339582) (lf 73735)) (node (lf 26940786663461) (lf 139646432870440) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 1144026463994724428) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 765688905285599240) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5436088337) (lf 9329000506) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880016) (lf 117653516009516) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610110882003) (lf 138003608223752) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783927) (lf 972888576092618760) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 131948911951896) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 954875276826345524) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305045) (lf 16442933274) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 111060607123476) (lf 3162391) (lf 3162391))) (node (node (lf 87045020344130017658339344) (lf 1026906483658752028) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6912794691) (lf 8265123229802647207990) (lf 6912794691) (lf 6912794691)) (node (lf 7181492323) (lf 1130512369932877872) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 972878685588357156) (lf 3375445) (lf 3375445)))) (node (node (node (lf 614411) (lf 954848891969896476) (lf 118760544075846) (lf 614411)) (node (lf 11476942986) (lf 954875276826345512) (lf 11476942986) (lf 11476942986)) (node (lf 7583965261) (lf 9371927891819419615318) (lf 7583965261) (lf 7583965261)) (node (lf 132507192107185) (lf 10066509832) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 119856096428122) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 1008923970718318636) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 1130525561656688652) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056429) (lf 693631313797922828) (lf 2056429) (lf 2056429))) (node (node (lf 981871590588432522) (lf 1080976068271767576) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019320927797406) (lf 1008923970718318644) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 52232909938767) (lf 1130525562998865952) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 972878684648833046) (lf 3244321) (lf 3244321))) (node (node (lf 1008911880453079184) (lf 1035913683047759900) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5973270537) (lf 1116998268757737530) (lf 5973270537) (lf 5973270537)) (node (lf 130307497435301) (lf 2056376) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408225) (lf 882796791798988838) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 118758396592166) (lf 155653)) (node (lf 2886000675) (lf 7822284264148849655836) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061658427460) (lf 1008922871206674490) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1099008066820014244) (lf 1130522266477199422) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1155085) (lf 9328492584) (lf 999917870841004112) (lf 1155085)) (node (lf 3020251173) (lf 1117009263874179112) (lf 3020251173) (lf 3020251173)) (node (lf 101553901350691461298487312) (lf 9371981935014948159574) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175169712) (lf 891800691847462920) (lf 16175169712) (lf 16175169712))) (node (node (lf 29139004497941) (lf 1144037459110920203) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 1080983764853276716) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769431) (lf 1130488178797658132) (lf 66526963769431) (lf 66526963769431)) (node (lf 137455329968348) (lf 91268860657676) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 15944730714125) (lf 1035944469373550616) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1144031961552699444) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364418639) (lf 1103475378200330276) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211559) (lf 107762206408726) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3457393) (lf 11811815472) (lf 1335431)) (node (lf 55528894275619) (lf 1144000075715657756) (lf 55528894275619) (lf 55528894275619)) (node (lf 927853687049044106) (lf 1144037459110920250) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1108016365720617126) (lf 1130525565549002822) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385055) (lf 9329000492) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 126450951569448) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 9371981940512506298464) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 11140382728) (lf 2023603) (lf 2023603))) (node (node (lf 30238650343447) (lf 1026906483658555416) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 963870381587218484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 1130493676490096662) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227907) (lf 828750302298767380) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489035404) (lf 1144039658134208536) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 136347495776308) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 1130500274633703462) (lf 140202699579599) (lf 140202699579599)) (node (lf 3391797) (lf 107762474844186) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 122058139484240) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 100059182432296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472097464516) (lf 1080969471202246720) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574799) (lf 16443441240) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695919) (lf 864791193073483830) (lf 1695919) (lf 1695919)) (node (lf 62126769446953) (lf 7113965612) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002017000365523092) (lf 134701180551176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800663) (lf 999903577189629960) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945346069) (lf 112155286667288) (lf 48929945346069) (lf 48929945346069)) (node (lf 532525) (lf 139646432919604) (lf 532525) (lf 532525)) (node (lf 122610245001371) (lf 1130494776270176282) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244301) (lf 7969786154746709934100) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 981870486713892892) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 7822338321638029361206) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401054597152) (lf 1130512369530224682) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3457353) (lf 6272640672762163413028) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1368199) (lf 119855827861528) (lf 108864805060676) (lf 1368199)) (node (lf 1333091880732491784) (lf 116553870164008) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449862223) (lf 8486511196778003169364) (lf 7449862223) (lf 7449862223)) (node (lf 1144046262788341966) (lf 101165002031112) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 96767761850508) (lf 1144019866924613643) (lf 96767761850508) (lf 96767761850508)) (node (lf 3959873587) (lf 7114014764) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415303) (lf 1130488178260787212) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716307161176) (lf 999917870841004040) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85231410240267290920763402) (lf 116553870163992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372719) (lf 1080976068271767604) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832738461) (lf 1130494776672829472) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 130851816718356) (lf 3326231) (lf 3326231))) (node (node (lf 106113677910173) (lf 1144000075715215388) (lf 106113677910173) (lf 106113677910173)) (node (lf 127008023109831) (lf 9371954895824997842998) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007331) (lf 16443113520) (lf 15504007331) (lf 15504007331)) (node (lf 3359063) (lf 118758262374436) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548871) (lf 3506533) (lf 792726998274670634) (lf 548871)) (node (lf 11208532131) (lf 954848890023739420) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 981902372551442490) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219142) (lf 1130534361105285182) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 105562176487464) (lf 122060286967896) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 1026940568519524392) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933443) (lf 9371954915616207143002) (lf 5704933443) (lf 5704933443)) (node (lf 811091) (lf 10737680392) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 136348770959466) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505339063) (lf 1144037459110920236) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526426882073) (lf 1130494775867523092) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884563509310) (lf 7969786150348663422988) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214830093) (lf 1144030862041055256) (lf 2214830093) (lf 2214830093)) (node (lf 106115624272048) (lf 1026943867054456884) (lf 106115624272048) (lf 106115624272048)) (node (lf 105785658223678075989245982) (lf 138001058660388) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424553) (lf 999881586957221910) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597579) (lf 3424627) (lf 972881985465417790) (lf 1597579)) (node (lf 55528894341157) (lf 3892674600) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 1117019159478976570) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098538) (lf 138002265931850) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187975) (lf 3892740107) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 139646433312808) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522515988) (lf 8855473108646722584676) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859795) (lf 891809487940616200) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546404981246148614) (lf 1144000075715018776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136352328261814) (lf 1144014369366392884) (lf 136352328261814) (lf 136352328261814)) (node (lf 123159866687700) (lf 138001058545686) (lf 123159866687700) (lf 123159866687700)) (node (lf 3318163) (lf 7969714097152671875092) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 1144050653250650136) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 864791188308705334) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161194654) (lf 1130512369261789222) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3408183) (lf 91270202834976) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 9059893259) (lf 14899675230) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 116553870114856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 9371909871923351961676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 61030076833839) (lf 1130534363252768862) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214731789) (lf 1008906381149601846) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491159056) (lf 100059450884140) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106488855) (lf 138000520839176) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 972885277557686280) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 7113900056) (lf 18143619751945) (lf 18143619751945)) (node (lf 368669) (lf 981890277923356724) (lf 368669) (lf 368669)) (node (lf 9224371956933029609626) (lf 1130507970409906202) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211535) (lf 999900282278887444) (lf 3211535) (lf 3211535))) (node (node (lf 14966579351) (lf 1144000075715149852) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 7896161326730020814902) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709958095064) (lf 1130525563669954602) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342667) (lf 7010528450110397169700) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2751602697) (lf 126452897726488) (lf 118760409858116) (lf 2751602697)) (node (lf 58827831894059) (lf 131948912001064) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 1035944469642133588) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762097385646) (lf 9932275720) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812127763) (lf 1008922873824018516) (lf 1812127763) (lf 1812127763)) (node (lf 3557187621) (lf 1026926274868150316) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571270) (lf 1130496974353940492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775325369) (lf 7305577262904345001996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87421711769747) (lf 136347495383064) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200686117023) (lf 1008922871206674484) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690034767) (lf 138001058627616) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 87970996813846) (lf 3195163) (lf 3195163))) (node (node (lf 123705863938193) (lf 819740901202378780) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035945575865442438) (lf 1144014369366818870) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 195719848542244) (lf 134703463465030) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391835) (lf 96768163708966) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3359083) (lf 11409162282) (lf 548899)) (node (lf 11476983971) (lf 9371909845535072895004) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1080981565829988410) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 1130522266879852612) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 702640716170477700) (lf 125353654517800) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719399) (lf 1117012562409111592) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 9150621008329054142554) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 882795691481792520) (lf 2023669) (lf 2023669))) (node (node (lf 117108525670533) (lf 85764859985944) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841239) (lf 1080990361923141676) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 1130507970007253012) (lf 8120901717) (lf 8120901717)) (node (lf 1148555360443678942) (lf 118756651761676) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 86322065875085) (lf 1117010363385823256) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 1144037459110920244) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 1130514568150859812) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260715) (lf 7305631313796454940698) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 999906881764573252) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 119852807585832) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495239061920104460) (lf 1144046255204073530) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676941) (lf 16845979722) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302667) (lf 119856096297012) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 105557411659820) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 9372026978707803340900) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040053) (lf 108863999754248) (lf 2040053) (lf 2040053))) (node (node (lf 118209782210711) (lf 116553870016536) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959775259) (lf 117653516009524) (lf 3959775259) (lf 3959775259)) (node (lf 136354476007636) (lf 137998776270870) (lf 136354476007636) (lf 136354476007636)) (node (lf 3383707) (lf 6493992585651732906004) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 954848888546983964) (lf 6375596059) (lf 6375596059)) (node (lf 6778626117) (lf 1026920777309962294) (lf 6778626117) (lf 6778626117)) (node (lf 1843297) (lf 1130525563401519142) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 107762877497376) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 9060024344) (lf 107764890763326) (lf 13221798021)) (node (lf 1035927981061849222) (lf 126450682724392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 8855473095452583051340) (lf 5436465223) (lf 5436465223)) (node (lf 110621361578709332299202606) (lf 693631310173929480) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473609) (lf 119856096297018) (lf 3288473609) (lf 3288473609)) (node (lf 131954281685166) (lf 105557411708972) (lf 131954281685166) (lf 131954281685166)) (node (lf 103367511432038939215151174) (lf 138002265882632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130743) (lf 972886377069330440) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573015638421454868) (lf 123151745187864) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823350956087) (lf 1080969471201902644) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 137999044706330) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 7969885233938512265236) (lf 3326223) (lf 3326223))) (node (node (lf 35736342732825) (lf 954848888547082268) (lf 35736342732825) (lf 35736342732825)) (node (lf 1026937276964839556) (lf 8486466144289054965814) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1859683) (lf 138001058758704) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 7969786163542802956324) (lf 3457357) (lf 3457357)))) (node (node (node (lf 106507) (lf 85770967089180) (lf 999907975236288582) (lf 106507)) (node (lf 90068884532267569981440010) (lf 105560230330408) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6510223439) (lf 1144030862041235540) (lf 6510223439) (lf 6510223439)) (node (lf 202317723713616) (lf 82468740972552) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161191059) (lf 1035945571099918422) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1008922871206674476) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1130512367516958732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905573990584) (lf 6493929530858903093260) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 8043492070650799079562) (lf 954875276826345496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019871287656622) (lf 1117009263874179124) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825498701911) (lf 1130514567882424352) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326235) (lf 8191102048734865047574) (lf 3326235) (lf 3326235))) (node (node (lf 1008894837821505680) (lf 954848888547131420) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4765294601) (lf 981890277923356730) (lf 4765294601) (lf 4765294601)) (node (lf 130307497681093) (lf 134704671424600) (lf 130307497681093) (lf 130307497681093)) (node (lf 3318163) (lf 12349390886) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 7305793455477668479024) (lf 1204357)) (node (lf 15235113123) (lf 9371954881531346681884) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 119853881704506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720846534) (lf 1130514570432561222) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 918820095354028164) (lf 9328558124) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4228243499) (lf 1144037459110920232) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 9372026973210245202010) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 891803990382395400) (lf 2007219) (lf 2007219))) (node (node (lf 116558232961156) (lf 864776894657298456) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 139646433312812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 1130525562193559572) (lf 6510288921) (lf 6510288921)) (node (lf 3162371) (lf 82473304375316) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 1035951066443415576) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 126450951569460) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 16443015204) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244337) (lf 882806692369694746) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 999907981276201030) (lf 2483101701)) (node (lf 1368103) (lf 7113900072) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 981890278997311552) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574827) (lf 2007120) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433735) (lf 9060565044) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 119852807651372) (lf 1450033) (lf 1450033)) (node (lf 121510599237781) (lf 137998641561608) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523817079) (lf 1507336) (lf 8523817079) (lf 8523817079))) (node (node (lf 963870386419851398) (lf 139646432772120) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 483381) (lf 126450682773556) (lf 483381) (lf 483381)) (node (lf 1558297154224275530) (lf 16845553686) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260681) (lf 91269397528596) (lf 3260681) (lf 3260681))) (node (node (lf 10805829787) (lf 1144000075715117084) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 8043645207327418089526) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 1130500274902138922) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260743) (lf 909815091028377632) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 100064618266648) (lf 118760007204926) (lf 188423)) (node (lf 22542605918217) (lf 100059450884136) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 9372062994310682837068) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735759) (lf 792710503452475400) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436219409) (lf 136348770959418) (lf 5436219409) (lf 5436219409)) (node (lf 131954281685136) (lf 119852807700524) (lf 131954281685136) (lf 131954281685136)) (node (lf 119311441748167) (lf 2007048) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 13556596744) (lf 16577781975) (lf 16577781975))) (node (node (lf 50029725442067) (lf 136347495333912) (lf 50029725442067) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 963882476215304244) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 16845586458) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 972858889278717972) (lf 3211543) (lf 3211543))) (node (node (lf 87046200935750735069642768) (lf 1035913683047710748) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6912860231) (lf 9150566945342316298294) (lf 6912860231) (lf 6912860231)) (node (lf 15504023779) (lf 1130514568956166192) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 12349374500) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1155211) (lf 85769020735495) (lf 122059079008326) (lf 1155211)) (node (lf 95668988559498) (lf 1026932871938015272) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436448785) (lf 8486511197877514797142) (lf 5436448785) (lf 5436448785)) (node (lf 16175186156) (lf 720660604922314760) (lf 16175186156) (lf 16175186156))) (node (node (lf 12013756563) (lf 1144034161448697946) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 1026938369496236076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401685) (lf 16442818572) (lf 5973401685) (lf 5973401685)) (node (lf 2056413) (lf 7305631306099873546252) (lf 2056413) (lf 2056413))) (node (node (lf 1286173) (lf 1144026463994478616) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1026938369496236084) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 16442982432) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 999900282413105174) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453062800) (lf 85769020981276) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5973352517) (lf 1144019866924613690) (lf 5973352517) (lf 5973352517)) (node (lf 1099008066820260036) (lf 1130511271360757822) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440993) (lf 891803991053746214) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 122056931524646) (lf 286725)) (node (lf 3422871587) (lf 7822338307344378200092) (lf 3422871587) (lf 3422871587)) (node (lf 1477229060987322376) (lf 116555346772026) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1892455) (lf 1130525565012131902) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 9060122664) (lf 14496235600) (lf 42334217805837)) (node (lf 24741897609229) (lf 1008923970718318632) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1144031961552863318) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 87966299193352) (lf 974947) (lf 974947))) (node (node (lf 46731190542357) (lf 1080989263955099748) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957911) (lf 1026943867054456876) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 1130491477332590612) (lf 53332287348761) (lf 53332287348761)) (node (lf 69826438225983) (lf 7453250294686092181516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1946378253) (lf 116555346771992) (lf 1946378253) (lf 1946378253)) (node (lf 106115691389089) (lf 1008926169741606964) (lf 106115691389089) (lf 106115691389089)) (node (lf 105784551419033653416149022) (lf 1130496975964553252) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 891795194960723990) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3482023) (lf 118759067680816) (lf 1597575)) (node (lf 29140078370853) (lf 9372062967922403770396) (lf 29140078370853) (lf 29140078370853)) (node (lf 981897982156300426) (lf 1117018059967332410) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9076870067985174806694) (lf 16443293766) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 136348770959404) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 1080990361923141672) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 1144037459111002208) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 792726996127137800) (lf 2056419) (lf 2056419))) (node (node (lf 47832447000599) (lf 85769020735512) (lf 47832447000599) (lf 47832447000599)) (node (lf 136902151184567) (lf 1026920777309929524) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930391) (lf 1130494776001740822) (lf 136904298930391) (lf 136904298930391)) (node (lf 3252619) (lf 7231844334202947633172) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 126450951569432) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 139646433312820) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579551) (lf 138001058676774) (lf 140202699579551) (lf 140202699579551)) (node (lf 3473717) (lf 10335420442) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3408255) (lf 1507408) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 3892740136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 1144019866924957760) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574767) (lf 16846094424) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574581133446) (lf 864791188308672523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 131948911951916) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834291348) (lf 137999715434504) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800631) (lf 12751192072) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619768329) (lf 116553870049304) (lf 18143619768329) (lf 18143619768329)) (node (lf 532509) (lf 918839882200645684) (lf 532509) (lf 532509)) (node (lf 120410684874907) (lf 1130496975293464602) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260685) (lf 96766955749396) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 1026906483658686492) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 7896125297933001785398) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025212121) (lf 1130514568553513002) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490121) (lf 7010510435711887654948) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1630343) (lf 123154362794008) (lf 111063828348996) (lf 1630343)) (node (lf 1400875) (lf 119852807700520) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 8855446078252865290324) (lf 13893198023) (lf 13893198023)) (node (lf 1144046262788341934) (lf 891794094777597960) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1204243) (lf 981896878281670732) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 131948912001068) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 1130491476795719692) (lf 119311441649815) (lf 119311441649815)) (node (lf 25233924214) (lf 14496235528) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590831888008332066826) (lf 119852807700504) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691372703) (lf 1117004865827602484) (lf 106115691372703) (lf 106115691372703)) (node (lf 8265136760400524181660) (lf 1130496975696117792) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3408153) (lf 828750302432985110) (lf 3408153) (lf 3408153))) (node (node (lf 123705863954589) (lf 819740897981153308) (lf 123705863954589) (lf 123705863954589)) (node (lf 963883583311200390) (lf 1035927976967716918) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1035953273856082082) (lf 16845766704) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424599) (lf 122056797306916) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 7969786166841337839658) (lf 286731)) (node (lf 11476967587) (lf 8855392004271011168284) (lf 11476967587) (lf 11476967587)) (node (lf 58829040083011) (lf 1008923970718318650) (lf 58829040083011) (lf 58829040083011)) (node (lf 13208400242012121219110) (lf 1103490773510832196) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 86321394720901) (lf 116557292929064) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288702989) (lf 1035947767908483112) (lf 3288702989) (lf 3288702989)) (node (lf 5704933395) (lf 9371972930014716657754) (lf 5704933395) (lf 5704933395)) (node (lf 811059) (lf 765702099425329160) (lf 811059) (lf 811059))) (node (node (lf 83417800140907063963435012) (lf 139646433312779) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 1117018059967332396) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 1130496974890811412) (lf 6510288981) (lf 6510288981)) (node (lf 140204310388959) (lf 96766418878476) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88521223397525) (lf 981902372551442456) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624272032) (lf 123152416636980) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025195735) (lf 1130507971080994852) (lf 123710025195735) (lf 123710025195735)) (node (lf 3457321) (lf 10066984982) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3252619) (lf 12752191550) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 105557411594280) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921925) (lf 1144040757645852730) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630361895557480490) (lf 1130522267282505802) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302673) (lf 9328607284) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1144046255204073512) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 9371981942711529554020) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 96762392346632) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279848181766) (lf 2953117720) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16644571321) (lf 105557411708980) (lf 16644571321) (lf 16644571321)) (node (lf 1117015867454570708) (lf 1130507970141470742) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3350935) (lf 8191075026037589147668) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 85764860084252) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 954863182198292534) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 1130514568285077542) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244351) (lf 104464342564896) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221601413) (lf 9060024331) (lf 15973417070) (lf 13221601413)) (node (lf 127005875298467) (lf 117653515960360) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097415308) (lf 9371927886321861476428) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826438324303) (lf 16443621486) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 1026920777309929516) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 16443179016) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114800375) (lf 999906875724562440) (lf 17114800375) (lf 17114800375))) (node (node (lf 48930482233365) (lf 139646432804888) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564735) (lf 1008911876090232884) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 1130511268944838682) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244303) (lf 104463537258516) (lf 3244303) (lf 3244303))) (node (node (lf 14966841503) (lf 85765799706652) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878448541828) (lf 8265096208204882935862) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764448) (lf 16443064362) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375437) (lf 7969759141945038684196) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2751668233) (lf 131950455947288) (lf 122058944790596) (lf 2751668233)) (node (lf 90067113590792198824411146) (lf 136347495383080) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 8855473099850629562452) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712428351662) (lf 101165136265224) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10134659219) (lf 981902375571374166) (lf 10134659219) (lf 10134659219)) (node (lf 3557187605) (lf 1117004865827602476) (lf 3557187605) (lf 3557187605)) (node (lf 8191327264458147414166) (lf 1130500272888872972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905708437720) (lf 81373255860236) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 120407194837147) (lf 139646432919576) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551833775) (lf 1026937269984591924) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825498701915) (lf 1130507970812559392) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 6272631657866327261206) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454621) (lf 9150404801462079504412) (lf 123708011454621) (lf 123708011454621)) (node (lf 8486466157489704943750) (lf 9150666024534118629430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603336999258325028) (lf 138001998348358) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440987) (lf 891813892429758502) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 118758665027626) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 981870487788011548) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1117010363385823290) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 1130525565414785092) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7526974222789667537028) (lf 126452897726504) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228259887) (lf 1144034160575987752) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 9371981937213971415130) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 972867685371379720) (lf 2056437) (lf 2056437))) (node (node (lf 85771907383428) (lf 85765396856856) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642742935) (lf 1144040757645852716) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385241) (lf 1130512368053829652) (lf 5973385241) (lf 5973385241)) (node (lf 1148555360443678910) (lf 828744804740546580) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88521223348365) (lf 1144031961552699416) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 1080989262411497524) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862863) (lf 137999715794980) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309867) (lf 720660608143589402) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3449251) (lf 13154844740) (lf 1089541)) (node (lf 125355399856260) (lf 123151745122344) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495237412451287052) (lf 8265096213702441074752) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957302001868) (lf 1130534361910591562) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 1433739) (lf 123154631229492) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 112155286732844) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 9372026979807314968678) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007269) (lf 111063023042568) (lf 2007269) (lf 2007269))) (node (node (lf 819742003734659206) (lf 125351036780568) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576115755) (lf 119852807700532) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794139) (lf 1130522263792844822) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 7231862348601457147924) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 1026906483658653724) (lf 4228112407) (lf 4228112407)) (node (lf 5167947781) (lf 100062672142390) (lf 5167947781) (lf 5167947781)) (node (lf 53332690018385) (lf 16443031590) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 891800692518862880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882795696851353733) (lf 2684551179) (lf 891817185193279550) (lf 882795696851353733)) (node (lf 1035927981531652230) (lf 131948911951912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 9371981929517390020684) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735783) (lf 720652908340805640) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435957257) (lf 123154631229498) (lf 5435957257) (lf 5435957257)) (node (lf 131953275027600) (lf 112155286781996) (lf 131953275027600) (lf 131953275027600)) (node (lf 103367511432038939215151126) (lf 16844980232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 999907975236206600) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573011789929414664) (lf 125351036878872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 1116998268757737524) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853197) (lf 1130522264061280282) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 108861583835156) (lf 3195157) (lf 3195157))) (node (node (lf 53328528777241) (lf 963856087936040988) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 9150548930943806783542) (lf 1630279) (lf 1630279)) (node (lf 6913040483) (lf 1130507971886301232) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 96768029491236) (lf 3490125) (lf 3490125)))) (node (node (node (lf 221195) (lf 85771235524636) (lf 13288210502) (lf 221195)) (node (lf 95668988559498) (lf 1080969471201902632) (lf 95668988559498) (lf 95668988559498)) (node (lf 7583965263) (lf 9372026969911710318676) (lf 7583965263) (lf 7583965263)) (node (lf 202317723713584) (lf 972859988789870600) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10403111059) (lf 1035945568885194763) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 1026937269984591916) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1130514566540247052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089211) (lf 6051225687487578062860) (lf 2089211) (lf 2089211))) (node (node (lf 981871590655615114) (lf 963882476215304216) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1144019871287656606) (lf 1144030862041055284) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825498701903) (lf 137999447359520) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178785) (lf 6494019608349008805910) (lf 3178785) (lf 3178785))) (node (node (lf 1008911880453079196) (lf 963856087936090140) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5973352519) (lf 105560230330426) (lf 5973352519) (lf 5973352519)) (node (lf 130307497681061) (lf 138003608961118) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342687) (lf 104464745218086) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 882802289357127728) (lf 1335429)) (node (lf 8338730055520019054755) (lf 9371972895929856196636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 1080983764853276730) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720846502) (lf 134703462613062) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253969) (lf 3892674571) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1035953265466703912) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 9372063002007264231514) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 91264834125832) (lf 2056439) (lf 2056439))) (node (node (lf 116558702747780) (lf 918820090991050776) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653869361651925142) (lf 1144046255204073516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 1130534358286712852) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 7305604288900155785236) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 1080987063388209176) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 1080990361923141684) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 16845668388) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260721) (lf 101165405175834) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 13289062470) (lf 4630585349)) (node (lf 30239321546787) (lf 131948911886376) (lf 30239321546787) (lf 30239321546787)) (node (lf 130305886871693) (lf 8855419045659984740416) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929871) (lf 2056272) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695879) (lf 9329000500) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 123151745187884) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307415701) (lf 137998775795720) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 882809985133166600) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026205551422750854) (lf 3490021400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 483373) (lf 7114014772) (lf 483373) (lf 483373)) (node (lf 1558297154224275482) (lf 1130534358420930582) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293449) (lf 6494019607249497178132) (lf 3293449) (lf 3293449))) (node (node (lf 10805829783) (lf 85765396987932) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311491) (lf 8265006136212335362102) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457315920) (lf 138001058709546) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293511) (lf 10738073632) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 112159246352408) (lf 130854635290686) (lf 319495)) (node (lf 26940786663433) (lf 981884780365135912) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 8265105231896812109908) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735727) (lf 9395339272) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805715085) (lf 139647305891898) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 123151745237036) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 2056200) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 118753162035208) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 139646432870424) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608856825886) (lf 981896874993221684) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101304989) (lf 1130534358689366042) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 9932767252) (lf 3227927) (lf 3227927))) (node (node (lf 87046201075363972919820304) (lf 85769020932124) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6912925767) (lf 9371927874227233570870) (lf 6912925767) (lf 6912925767)) (node (lf 15369789635) (lf 138000521101360) (lf 15369789635) (lf 15369789635)) (node (lf 3473749) (lf 107763145932836) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1269899) (lf 1144000075715018759) (lf 130855172161606) (lf 1269899)) (node (lf 26941055131685) (lf 963886874261880872) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 9150593984532266614870) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990128) (lf 101165404733448) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161240211) (lf 1035951068658057312) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 117654858416172) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 16845471756) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007277) (lf 720652911562194956) (lf 2007277) (lf 2007277))) (node (node (lf 18143888236565) (lf 963886874261880856) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 1035945568885194804) (lf 4362592305) (lf 4362592305)) (node (lf 52232909938719) (lf 16845635616) (lf 52232909938719) (lf 52232909938719)) (node (lf 3293473) (lf 12349259798) (lf 3293473) (lf 3293473))) (node (node (lf 1335331) (lf 1080949679992553500) (lf 1335331) (lf 1335331)) (node (lf 5436383241) (lf 954875276826345530) (lf 5436383241) (lf 5436383241)) (node (lf 1099008066820260004) (lf 1130512370872401982) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473761) (lf 108862791794726) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 130853024677926) (lf 548869)) (node (lf 6644097059) (lf 9371864809538799108124) (lf 6644097059) (lf 6644097059)) (node (lf 1477229061658427400) (lf 1080980466318344250) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 61029808136231) (lf 16443228222) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 9328558120) (lf 14898937936) (lf 80999653353768227677749252)) (node (lf 3020251149) (lf 1117010363385823272) (lf 3020251149) (lf 3020251149)) (node (lf 5839167571) (lf 9372026971011221946454) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 972865486348091400) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 1080990363466727526) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 123152416636972) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901719) (lf 1103472078591655956) (lf 8120901719) (lf 8120901719)) (node (lf 1720444884563640414) (lf 7969759128750899150860) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888187405) (lf 1080980466318344216) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 119853881704500) (lf 106115691323553) (lf 106115691323553)) (node (lf 105785658228184424664121374) (lf 1130500274499485732) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 7969885235038023893014) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3506545) (lf 122057602613296) (lf 1204363)) (node (lf 55528357437477) (lf 3490021416) (lf 55528357437477) (lf 55528357437477)) (node (lf 981896882577490058) (lf 126450951569466) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076604459) (lf 16845946950) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 100064618266676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 1144040757645852712) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 9372063005305799114848) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 11408850952) (lf 2056403) (lf 2056403))) (node (node (lf 84022336846697872777953286) (lf 1080949679992307736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12886417590) (lf 100062672109620) (lf 12886417590) (lf 12886417590)) (node (lf 136904298930389) (lf 1130496975025029142) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260675) (lf 7305631310497920057364) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 1144040757645852696) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1144046255204073524) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161194702) (lf 1130507971215212582) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3506485) (lf 118757591285786) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3441023) (lf 999917876880851032) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 105557411659816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062962225558880396) (lf 9372026958916594040896) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826438324327) (lf 1130534362850115672) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187857) (lf 954863185621057590) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 136347495333932) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 137999849668616) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 891820483057057800) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233367) (lf 117653515894808) (lf 48930482233367) (lf 48930482233367)) (node (lf 434221) (lf 954868679756480564) (lf 434221) (lf 434221)) (node (lf 9224371956933029675210) (lf 1130500273828397082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 891813891221798932) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 1035913683047645212) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 9150503894947532996662) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025179297) (lf 138000118448170) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195211) (lf 7969741127546529169444) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541666230281) (lf 123154631229464) (lf 972885277557784644) (lf 22541666230281)) (node (lf 58827026571307) (lf 126450682773544) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972619) (lf 9150593983432754987092) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317645164718) (lf 81369229328392) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1543675923) (lf 1035940073541779532) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 136347495383084) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1130493675819008012) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161176) (lf 14898937864) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590957989897477251082) (lf 123151745237016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200686117047) (lf 1144026463994478644) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826911) (lf 1130500274231050272) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 720658409120333846) (lf 3490073) (lf 3490073))) (node (node (lf 123708011454623) (lf 7084369465202851627036) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035941177349128326) (lf 8855473083357955145782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876069) (lf 1130534360165761072) (lf 1876069) (lf 1876069)) (node (lf 3490135) (lf 130852890460196) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286739) (lf 3424615) (lf 96768432144426) (lf 286739)) (node (lf 12013838499) (lf 9150539909450900865052) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1035945568885194810) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208400238163494748198) (lf 1130512371275055172) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112710479126669) (lf 117656804573224) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 119853881704488) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1035947768177016922) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 792723697592205320) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 1117024658043895920) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 1144039658134208556) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 1130500273425743892) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310257855) (lf 108861046964236) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88521223397517) (lf 1008923970718318616) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624206496) (lf 1080987063388209204) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202833862875) (lf 1103489671851704356) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 118757322850326) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3375481) (lf 891820490707484740) (lf 1597587)) (node (lf 11074289796) (lf 112155286667304) (lf 11074289796) (lf 11074289796)) (node (lf 44535388921869) (lf 131948912394298) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 1130525565817438282) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 112159514787892) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 100059182432300) (lf 12819226795) (lf 12819226795)) (node (lf 1531272257522401300) (lf 1080989262411546724) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1728691) (lf 972874282441244680) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 3489988632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341803) (lf 112155286782004) (lf 4228341803) (lf 4228341803)) (node (lf 136354006221012) (lf 1130512368188047382) (lf 136354006221012) (lf 136354006221012)) (node (lf 3482023) (lf 87970862596116) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 85765396955164) (lf 2080595991) (lf 2080595991)) (node (lf 5167947843) (lf 963870381587251254) (lf 5167947843) (lf 5167947843)) (node (lf 9371954918370892693662) (lf 137999850012710) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3277119) (lf 7305793446681575456800) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074183301) (lf 100064618266635) (lf 7305793463174249873470) (lf 11074183301)) (node (lf 819750800901554310) (lf 123151745187880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 9371954907919625748556) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 16846274670) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5435957261) (lf 105557411708939) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607889) (lf 100062672109612) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641372183) (lf 16845832200) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130791) (lf 13153894408) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945329673) (lf 3892740120) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356244535) (lf 1026926274868150324) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 1130512368456482842) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260687) (lf 107762072190996) (lf 3260687) (lf 3260687))) (node (node (lf 8191210140627843104918) (lf 864776894657495068) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1026937276495052932) (lf 9150539923744552026166) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709958095008) (lf 16845717546) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391821) (lf 93469494558756) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79790579942186610048679940) (lf 136348502523928) (lf 130855037943876) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 139646432919592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 9371981933915436531796) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 882787994900283400) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1008923973335646294) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 1144026463994478636) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571222) (lf 138001058463756) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708437688) (lf 6051207673089068548108) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120407060603027) (lf 105560230330392) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833759) (lf 116555346772020) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690034719) (lf 1130511269347491872) (lf 53332690034719) (lf 53332690034719)) (node (lf 3277083) (lf 6493992586751244533782) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454609) (lf 9371765730346996776988) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436399685) (lf 954868679756480570) (lf 5436399685) (lf 5436399685)) (node (lf 1603336999258325028) (lf 138002266783818) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 972878685722574886) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 972878686393663536) (lf 1106053)) (node (lf 15235080355) (lf 9371927859933582409756) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1144031961552699450) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 16443277380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918813498284261508) (lf 126450682626059) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449485359) (lf 1026943867054456872) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 1080983764853407834) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 11006148616) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 819740897712504856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322647) (lf 131948912394284) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865689) (lf 1130514567077117972) (lf 66526426865689) (lf 66526426865689)) (node (lf 1148555360443547838) (lf 675621313334919188) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 121506840682645) (lf 1008926169741606936) (lf 121506840682645) (lf 121506840682645)) (node (lf 5570617411) (lf 1117018059967332404) (lf 5570617411) (lf 5570617411)) (node (lf 140202833862815) (lf 1103500666968145956) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178801) (lf 6272631660065350516762) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3473785) (lf 108863999836230) (lf 872488965)) (node (lf 125355399856260) (lf 125351036813352) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849541) (lf 9150539929242110165056) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 138003205521488) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 125353654517812) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 116553870114860) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 1144050653250650218) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 118759604551688) (lf 2007253) (lf 2007253))) (node (node (lf 963857191810515078) (lf 7113867288) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638576050203) (lf 123151745237044) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905995) (lf 1130525562327777302) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211529) (lf 7969732111551181389844) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 85769020833820) (lf 6375596055) (lf 6375596055)) (node (lf 6778691653) (lf 1116992771199549494) (lf 6778691653) (lf 6778691653)) (node (lf 53332690018337) (lf 16845684774) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 7969885240535582031904) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 9060057112) (lf 108864402407486) (lf 1105927)) (node (lf 8486322024707295297670) (lf 136347495333928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 1080976068272013388) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058063) (lf 738667307118723080) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288604689) (lf 9060565050) (lf 3288604689) (lf 3288604689)) (node (lf 1080969475564880016) (lf 116553870164012) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511405016791359471638) (lf 138003205521416) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 13288128520) (lf 17114783959) (lf 17114783959))) (node (node (lf 10330573015638421438472) (lf 7113965592) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 69823216705583) (lf 1144019866924613684) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853149) (lf 1130525562596212762) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 909808493958610964) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293657) (lf 1008892084880834588) (lf 53330676293657) (lf 53330676293657)) (node (lf 5839052867) (lf 9371909859828724056118) (lf 5839052867) (lf 5839052867)) (node (lf 7181475939) (lf 1130511270421233712) (lf 7181475939) (lf 7181475939)) (node (lf 3178833) (lf 891813892295540772) (lf 3178833) (lf 3178833)))) (node (node (node (lf 352267) (lf 85771235573788) (lf 8191327255104513048646) (lf 352267)) (node (lf 11678343306) (lf 1144019866924613672) (lf 11678343306) (lf 11678343306)) (node (lf 6510223437) (lf 9150566962934502342742) (lf 6510223437) (lf 6510223437)) (node (lf 202317723467824) (lf 999881586956746760) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12013723795) (lf 1008926172627337306) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 981902372551442476) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 137998105182220) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 7305604284502109274124) (lf 2056411) (lf 2056411))) (node (node (lf 981870491076804746) (lf 1008918473160097816) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1144019871287591070) (lf 981902372551442484) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701855) (lf 1130522264463933472) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211553) (lf 891813891356016662) (lf 3211553) (lf 3211553))) (node (node (lf 8265006124671624773776) (lf 1008892084880883740) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436399625) (lf 1080969471201902650) (lf 5436399625) (lf 5436399625)) (node (lf 125909316706469) (lf 2007224) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375457) (lf 7305793449980110340134) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 891809488611885104) (lf 1597573)) (node (lf 1351717) (lf 9371981903129110954012) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 1144034160575987770) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071983720075411622) (lf 138001997496390) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 253963) (lf 9328607276) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 1117018059967332392) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 9371972933313251541088) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 972868784883023880) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 954848888546885656) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 100059450884148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 1130488178931875862) (lf 8120901657) (lf 8120901657)) (node (lf 3195139) (lf 693635711844433940) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084556) (lf 1117015860944044056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 1117019159478976564) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 1130534359360454692) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309873) (lf 972878684917268506) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 111063023091786) (lf 1409392645)) (node (lf 30239724216359) (lf 136347495268392) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793800333) (lf 9371927879724791709760) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 138004682096720) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433759) (lf 131950724382772) (lf 1433759) (lf 1433759)) (node (lf 62125695672361) (lf 125351036878892) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002018649834406084) (lf 137999044263944) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147479) (lf 891817184522125320) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768341) (lf 100059182366744) (lf 18143619768341) (lf 18143619768341)) (node (lf 483357) (lf 131948912001076) (lf 483357) (lf 483357)) (node (lf 1558295504352788506) (lf 1130491477735243802) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178765) (lf 7969759133148945661972) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 85765799641116) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182403) (lf 864791191127326774) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457315872) (lf 1130507971483648042) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342663) (lf 118757993938976) (lf 3342663) (lf 3342663)))) (node (node (node (lf 581639) (lf 116557292929048) (lf 891820483728162884) (lf 581639)) (node (lf 26940786647049) (lf 1008906378532012072) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 9150548947436481200212) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452495) (lf 693635708220506120) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456909) (lf 963875882433953856) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 125351036928044) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 1130484879725854732) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 122052099571720) (lf 16577650871) (lf 16577650871))) (node (node (lf 50031738740763) (lf 100059450884120) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251527134608588390430) (lf 1008918473160097844) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832804045) (lf 1103472079396962336) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 118757188632596) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919787536) (lf 1080949679992504348) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217821735768159698950) (lf 8486511180285328752694) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 1130522265537675312) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 108862657576996) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1400971) (lf 1144000075715018763) (lf 13556645962) (lf 1400971)) (node (lf 3288703019) (lf 1008922871206674472) (lf 3288703019) (lf 3288703019)) (node (lf 7584096337) (lf 9371954913417183887446) (lf 7584096337) (lf 7584096337)) (node (lf 132507124990128) (lf 10334978056) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7748434236364146507923) (lf 1117015861950873696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 1144031961552699436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603545) (lf 1130534357749841932) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007261) (lf 7969732107153134878732) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236557) (lf 1008922871206674456) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 1080981565829988404) (lf 4362592289) (lf 4362592289)) (node (lf 69825364451407) (lf 1130534359092019232) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195173) (lf 7305793441184017317910) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 1116978477548388380) (lf 2617548835) (lf 2617548835)) (node (lf 5973254153) (lf 963882476215304250) (lf 5973254153) (lf 5973254153)) (node (lf 1099004218327990436) (lf 1130514569895690302) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490145) (lf 11140726822) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p33846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a164c0a70e921c743cb916905911e7e3a882c90e561e7a3c7c78f1aae06dc68f478f835e06cc69b4009852e1bdc16291290f2e002402d805f0e3a349c697878f219209bc8c1c6271a6145de03a80771a89335606d80d319a9455e105804b045d002e159807b22ce018c72786f500160ddc1bc837b060e0c548878391018a063c8bb91571b7a34ac6e98d49053a06bc03a844f00b644a406d8df0a303351c0d78d28a2ff35140d78d26a2af374c8ab8d8aa2e701ec0ca9120a2af09f46de48a190761d62005c00b056601ec8b380631c9e02b40d281cd039207140df88a100ee0a748b99157049e0c1c8ba51739b0e348c6a08d611b32035c2319173228e0514662517380f605ec0be8093009234228abce4f056601ec8b3800b11420a7403b81bf039207340d291571ace34a46f08463224a332a8a3c05b228d449602d803b01a2051403780a7224a1cd28abce4f056601ec8b3800b114206fc0e481cd034a018c13e915722e645f606b80db1ae945ce14e807722e61e5c38e874922f734ac6fa805b08c6029a8b9c29d058e45a63388df0a2af0c1c12748a18566018c12783071b79002e159807b22ce393c37b801d005a00c48a188a122ee02b406081a5039a06fc04b8093085210ac0bd800b039245a2005c02d228607f403b829d22e6016c00591791a8e37846ed80eb08c614e4313841922ae05923b7c81b0edd45e612f827d19a62c0614e80770dee11743138b0104de1e44390874b014e035c69f85391af1002e6c38d411ac236646c980eb01ae002a8bbc2b30dea0de41838d8b22eb374c12f8ccea2e70acc37a917106f20c1c18a8d2aa2e300b48a180310dee03040e681c9085234a46918d1f1a6234dc13e86270a722c028b4d1691a4d2286159807b22ce393c4508307049a45b48b88a671b79443e37a80ad01ba443a8b8c6f90dea2a8c555863f0cfe2aa2533c6f504d229bc3238a66a2db1bd451d8a410c8e28e2450c02d228600c400e82b300f6459c37b86f506e6445c1bc837b012e024c06081a5039a07240df842b02f610a48b68d291a4e348469b8d231a3e34c414b807701ae118c29c827d114244a28b6c05b22d245b48b7c29d00ee376c6c98d731c5e09f406b8463225145b6313916b94760cf453451699aca36ec6a28dcb1b8a035c14b807501d6002e23185390015459e109827aa2cb18141ef516386f607628b0c6f507060c1c1b9515fa1860b128aec29300ba1bd405391290e9a0dec39283730f0a0bcc121515b86f60bcc1b9418f831e454a3e4c20d04f51ca641e874a801705943b5876f0e421ca43a587c9014e002c20a5159837e1bd4154838706ed455e3b7881b0f914516075805b2289455637a8377018a0dec22781d9014e44943ba51538dee454603e8174a247448c0bf807b19fd453e1bc82a907214536354869d00c2018c18f911aa29702b416851498dea06fc1c28376a28f03ac05391458e921d2c3a6871d0e421c943ba876b0eba076c0b285690251450e0e29106a26303b409a447584ba035c898805d03b21dd43bd871d0e521d243ce80a7059611d471f51418ebe206c3c3513f824e01bc3ac883b0e691d5641e8754847301fc11c50b5810242d289ec72b0f1144ee86484f4a27320fc40a5137861204d289ac789014e1cac3a8512b8dee44aa11cc2af04ed08c6118801d047144ce37a8309070a0dca898c1a50dee069c0d48d5d1a7a44be03e912a8143028c050912d8406090a895c0f502f144a61629127814e1e5c892c83b0e91448e0bd817d02fe347467f91218092024a88fc6f708be116c88ece29219238d288dc6f5017202ec1bc5119a222367a88bc6f5222b02b40578378a2270acc888c20b049d208e25e811a8e5f1cbc411510f87220dda886c6bb0e661c22885c01f221300c411751078dee441603e8178a1331aec84c43758d4e1a741f383e908d613ba1b9c375017e0dca881c6550e29085e28c847f21a5085610a82170d6143662b190d8a20312ac3ef86e70e631cc441c47338e66210287fc08f089943f635e86e2a1f71aec38547a3907e1e8a399c733105e1b9a87cc6c707ba134a87bc0c30b5d1bb635986eca1eb1aec37347a990861ea2879c7db107e1fe2878c489095543be09282fc905720ac34850ed8dea1b3438a47678e621d9a875c3830d011fa642187e8a1d3038416850e783da17423f1c8430fc5439686f86b0a1c70e3c870c2cf059a031286fc02d005e179286ec21b21b70ac413a50d983d2023c0cf50d78d96141409284d4a1ab0ab413a50d38dc616f4868c833106a1fea867c4fb219b121c25450cb803600bc1e550c9810211941d18428a18f03b408a50c5858e430e3c0883b0f2d430637a8702a17f02c406081f2a17b206c3af50bb816e02f401950b9841e084435850b780ca11941f250b588ce10a2859c67b0d060aac23780c4a163156c22450af8d3e1aac27750ad838216a2855c451090507ee2ad844c83eb07ec05681f48de71acc37950a98dea30c2279c69d09de3042276c4f30d4213b2853ccd30a7233622d5c06507360f9a2d3c5ab0182169a34cc6a70d3242962b18702a1470ac413b50a18dca17ac84fc831100b20fc402509d8ab61c0a84dc40f0a7d42663728709105e425e4218840a12b03f40b950938a321ba2848c497093200ca847c2c10ced42362b4848f0a75) (ReplayFast.packedGroup 6 0x1e148b4825d199219441018607049545a602e912d0492181c6e147218dea0e141b982f322920abc02e82970e42334c6e280d304ba01dc0538b17a2f644b2580c82d0f091c860bd86f5070a0dcc1799149055e030c0df814d052e01e458b818f19aa2c0412e8cbd197e03ac02e86f70dea029c58091d50e9609742638721197e16c43b590a702c92c5e03c817b037e017414b8b17014e1d2c3a687210e4a1e443ae87852382349c8b491c7031a46528e0c07900ba0a5c101912d0c4e09741378281197146566938d0d199244960a08126962f034c0668cb8960345dc02e80a70e9a1c943c2912d1a4e45a48e38dc4942b096412e8cc492230a2c1408d84829b1bd40e4830922660dcc1bc837b016a030c157917d225645dc03086fb029a35146b2813501da34340ce8cc902fa09740a5891090f71de4395c82d0e710536895814d1a7e44ac03086f7026a00bc07684291a0632fc6a8825d0296189c49b414da256018437d86f7026a04ec01780ed08520674395871d0e6a1dd4580814d1976285468b414d829a21ea580c6f7198235cc50ac25d0c4e29a4547815d136d053637b817d029605346698cd70c4e13848538a1490f7050c660817d03b11cae02e82970dea1d243c080a708ba1184328825d233a19243278aaa8ca31bdc66990c919a1050e02e825d238101c6727829700161bd48e88071028601840e4830922660dcc1bc837b016a030c1578da1026a44ac6a18d63034e24e437d86f70dea00bc07684291a1606746d6817d0c4e21ec50a80a70a721d246d9871d0b5a1dd42d981dc8287002c03891d11c9e1be437b8d25028606940d481af1ac6350c8a4807d220e063c06182af005e33a433f8daf1b4210a414086711b5a189c58b407180e201d403b8d431b4207148ca41438286002c69291cd00b6393c49c82970df21bdc37a80a70e921d343a8871d0e4a1cac3ba875d103a2c046d091251ac606fc8a4838501860dcc17991d5098e473c2d88dab1b6643246d686270cfe36bc33886510af6325a892d1d7239a016c37b86f5024e04a417984c706e60dec0ef85b30b4e36cc26785690ae636ac64c90c9222f189c6d64b0180fe0abc13d820d1b02097c6634143801634947278939052e050c6d0807f055e09ec8df802d041a358c8a18d810352350c03a9125198d050e0058d25239a016c7278939052e1bd403b82650286358c06b81a9014e1d2438e877523b20bcc1b9911706f62c040048ce904fa01ec6c0804b0126331c0bd814503b1476602d8077035224e4053874d0e4a1d7409391d7828a331a8e9cdad219236aa0a1c0770016473472782970dea06fc8a4838501860dcc17991d123a6050c8ea893988ae36ba0a1c6f90dee1bd40d781b71a8636cc8a9818d0b5a171c685867f1b62050c49c51d580b6029c8c2812ea3a71bdc37a84c7239e16c46d58db3219236b43138a8f0af62aaa8e8c0d3198d473607280eb2399473e37b86f5098e133c2d88db2a39b450c6a151cb8dee47268648e1ea38f01e437b86f522fe3514053874b0e9a1c84392876b0eba05940978539098e16c46e54b1b8472071488380ef1a1a454c0bd805d052e1bd41c2818f06e633ac179803f010e1cfc3a0871d0e421e043cc8249058e18e431f8b1aa38b06a40d78d3ea38709f467351c1807201ba8dfc6f50d521a740df9149063e0de28decdad0c0e386a8ddc83d0e81449e89382c6a3730bcc89651b789ca172a8dace1f232e38e28d9c63f0c7232628d8c04b012546be3c1883d0f2145ee8bd8784a35b07b41c8519788d6465a64ac63b192946ae6d68cd3233a034c86251a98e9220ec39f51a78dea30b431d8c26962b2c54589c63b16251d4e22e84611c351cb63df80a70e5a1d4a8d2c72523471d3405351a1905a1ee28cfc1fd04f546761018244a3371bd4354869d063e0e441b95199872a133c1ef51978dee1bd48c65195a20e0abc8c9c02d04f54646157827aa3171bd4179918b06e5463e0c78d66a31b13a42d8518b870a374a8c4c6f708ba11848bacddb21923762895c07d22552c0603b8281019a0022164d0c91c45002e00582391c9e2c041648dbca2df1d74093516981ca03ac8a18d448593393c0058b0105661bd403b916f05920e441b9837705e60c540d281cd038a45a2584cd4f21923542164d16f1c9e002c58082b30dea06fc1bb8379062a0b246774b03955209a453548a380de000c093479f8f3e029a164cd2b05020a7403b806322ea06bc02d80cd05020dec14e807711462c0c062844f05912c0e37c86f70dea02c40f7867f1be216b43388df5163a2c0c2b68b089147020445186271bdd45d61bd8d49220e454c00d802d02f608bc6c580cd008245d48bcc087058a1d048b8c83d0f3145be727800b1ba62c0611c82b300c61bec37b86f5060e45241b98379049e0dec05980c1034a07340e2803103fa082c0cf842922e22c046b38d4719da361c6dd8de11bb605fc29c828513852c0602d918722de2c0413e828119cd45be02d8d9322f245ba8c3c6fb033e1bdc6758d851a8a35946e28dcb051605fc29c89c2a2e30724059823922e2349a8abd185014d29de8ab80a694eb20b43ae4a738dea29cc53b863b14e924e637a8937127218ec49d51858eba45ee416874ca2d334ac667805b052e034c6b58d4922f6051407591578e9e42f4093400ba2ae)) (q (ReplayFast.packedGroup 6 0x2e1c69f414d976a25a40928c11023e236437b8c1b21521a9c0a680ef02ee441c0c681c7071a13cc1948525184201b42b68cd8829b05344b48d0b0d8a34140a28cba8d8b235c46c86f7183642a437a81bb02f205d401681ed049e3084061856d0b5a346a0a6cb3d176a25a40928c110df61a5435381010282041c60284c10a460ca4667409fa2d61b1404f91dd1a9637a408f8b511a2625a4193813f029a0e246b64b518dee306c85486a701de441c0e38e050af615b460884f318421494194414d967a37545a88d8d044a2b8a04fc6c5167a235c8b586f506e6027c5c681c506f20acc154814d23b636946e982591b15053637a86c5176a2cf41b9916b11b2235c04f8b8d029a25a25c6c6fb1a92340c1c2819d13f6040c4b4409f942a35248f38d47171a3504112809e971b28548f38d4722262e346a1514b817e452a8f3c6f507060dca362c6c5164f0cec59351e58d761b928edcd4921f722ec8a14b8d84ba32fa5c3c145197d2d4603e86f705760e3c0dd8179117700b400d822e908301c46d146c586721b1419d8b508fd720fc3f546c5867647943628ba3117622f434a869d1ab638243778a15029a255a362c6c50df61bdc19d8b870dca20bc421884121f60cfc2b3856d13ba2e340f685ce829b44ac37d86f70dea0e141c181c502ea0de40d182b70106476c0918cdf029a332a8edcd2123b6052c65e51e58dea2e9619d8ba4a3c716fc8f0d0d10dcd20ce41a8832a3bf1d4405351dd9a9644ac69651dba3b607248958309026a03b468151db9a3e285468051d99a56471e8958d488fb720fc3ed51c586f6471c8e290a8985f35746a386f91aa619fc3388c2ea3af148426051d1a38e2fd28e6c3831a91471e37a91c7069e0d5462251c78dea2fac1a88bbea38b0d4c5da51c383da0e3a8e0c6c30ae61c2a8c3d1cb1bfd45fe6ff845d1c1545ce03e9172a2f707141bc517384f209dc01680bf220d45b60fe8278a257070c895515f80fa1bdc8af516980fa1bdc01b803919e2344c8afc0ef032605da8aec0dd22e5337e0a281411a0a063c66f51379086210487d51339a8a189c6a850a7a14e32fa2c0c15f0b02355a890c09f1bf1446e37a86f908de4316341866899ab03ac8ea4cc785220a4c6d04a3388de16b24dfc3950029027e04f89bf060e36da4dfc09f057601c44df8a33056e452451d8a67047245dc37b86f522360dcc1bc837b01820734334866f198e34946d091d11b66016c148879f19a7117c22d91d2998f093c1058cdd04be367258dc57b1a6d28ee37a81c906120de2519c2bb00e20adc37a81c522860de4016801b060e331c117825f1b0128560779142937f28ac19d8a2690ab082c117416b867626fa050c0ad0166448204fc0a1013e0adc8a482390df645f40b5801b228645dc51d8a331102097450a8cc1197a012c027819f197232ec0c3813f122505ae0b58855147701840e4913690ab08e40b5914322ee027c15b914922fa02845198855110128ce6648d651a4e09740a2892c91030adc149805d0dea080c8ae844f0cda19a4302866f218a46720b5c09f056e45248be80a1052608ec02e82390dee1bd40168027005e220405680c1039a19b433484290c0a19bc0b581c5012645dc1178a15230e1bdc5198a3b224e10448d5416b804e00bc37b80c1085200b4149823b00ba05ac8bb822f142a28cc51d912708222c6a440c02f004e00b404f82b7229245f405082930476017411c86f70dea0ddc1bd822f142a28cc51d88812252113c208866d0cd210a4302866f163746ac6e240a1813e0adc8a4829304721bd40d2809d112e0de41bb82f306120dec5339107005a006c1178a1522be028249bcd73035234c2488cae306762b0a04fc09f1476215612e8cdc813f21540d28e4f052608ec02e82390dee1a9434e86f5013e225c313893714ce441c016801b045e28544884a67a38a347c0d38d20926f393c11c8855013e225c31381a504761bdc352869d0dea0c2489583790186299c0d981a71af233042d884e904ba24da533c23b0dee1a9434e8cbf1aa2097486489378c4a45b244bc1a51aca069c0d48d452256349a04fc855013e027472782392266452405a80c3112e45fc664825d1635225e149823b00ba1bdc352869d0dea189c44b825d122345b452086050c4a18ec86491aa912f069437b8cbd19a606bc2148cbf005e441a42ac2bb0299193e02e874f0f0e029c327824a8e430cec564471d9222470c67541f1a19238aa0a6ce4f00e205340f88cdd0472097437a87210e3a115c22e8461239634c40a2893b0c9a24da392c6f71b8a43246e1472180ee21540a28d268e3b097406b805d052e1bd405387490e9a1c7439287350f0a1944693814500de24ec49b80050c8e0912328c05d052e029c3a687250f0a1d2438e87970dea080c8ce912d22ba18141798a6706e62aac1bd863f059507c6038805d1c9e0a5c00586f70dea1a9434e81f122fa330412e86511ae643243128d7108c2181c44b8aa3154e08e431d8d6514ce449a328c05d052e01e422e80a70e921d3438e87250f2e1e1432882391ac9194602e82970dea189c896919d15560bcc31f837306f60b2a0f8c1bf22920e1405781f10ca2115c22e8461239638aa328c6f5070a0dcc1799149055e030c05a805d052e1bdc390840b219210a466a802f228645dc053874d0e4a) (ReplayFast.packedGroup 6 0x47f405f81bb04b64834467912b038a1aa434e823b0646056404f81c7034a030402c921723f2206c90f81bb038e35f490d8e48a43f1bdc37a8bdd06a22ec290ecd73219235c290dc77b0ebe069405980590dee0514093812d01ca15a490cc17702f6076a8fec1bb04b648348fe92179b3a48568fa8dcea427029c1af874f2423206c3d7520f9aca47d46b0520d81a2481606a8d74a3fb233c0ac809f0376071c0d280c1017e01648fc881b0ebe1dec6be88e3834a02cc02c86f7028a049c0ec80e52409233e0e288cf05ee3822467c159013e06ec0e2912b00b21bd46908d2d01a20a7c8fe838f240209741c08b1b119e0d544714b1ba25606ec69081c51a5a0e040e38d37240e069405f86f5014e44a43a4883b22e61e5c69382cb04d219bc58d8bfaa3fb44ac0e38d37240e0714696829f0376348406881a5018202fc05980590dee4824053874910761cfc8b18ce1006e47f465d8d0101de05dc0bd808908561094698842f1a6547f6895916319c200dc0e38d37240e0714696829f0376348406881a500b202fc90480a70e9620f438f874910761dd439a873f02b2027c05680b30dee01bc11e840d02ee05ec8fe520b86f60b42206d12b0376348406080b30dee00bc07280ef085200546808d31081a061c0445163a256071c69b9207038a34b414f81bb1a4203440d28059017e4824053874910761dd439a915f1a0200e40a5806f04b6348c8b18b6ea41301dc0398d2723d63382903c6f708b6117c69890c91a5d48160bd8176a407116c22a845f230d48066ea82f71a51458e0bd81bb225606946909163229547fe0d280ad017e35848fed16305a147e614c820300ee1bd43a78787014e092c30286490cda47e28fdc1a922a61bdc03e817901de1bec0e881a301be03940bd8299040601dc09387590ebe20ec40d87750e9e1e1c0ed80a7049616cc37b807d02f2008437a844f0c9203142d682ab23f3447c725517b8dea0aa48bd4d8781d606bc03b833705ee058c6e98a750ed91ca600a80a70e521c7a3cac7f30f291f266c38dbb00fe1f223d8c2030f620d6c19b8d5a8f631bd43d687b1105a1fcc3c287510496029c3028463223e47de155866ca3df47bc6ae51f5841a43528f9c4291b2547c603081cb09c204da8f7c3371ba147b62148ddaa3d306c403a91e8a3d701ec13b51e986b6058c3d887f30ee146a68d480a6a3b7083411751d78e96029a8b5c2ab0cf5459e6dd83371ba9444e03f8984a20305ec0bf8b6f19dd435603f82789977050465d4855809e2152868c0ed00c2072409a50a9866e058a688c1411a21374e07581269aef0cdc1364d09891e15a429e4cc18dea33025a8c06316a133060e282a906ed255e24484a8829b01dc136409f813e05320bac07d0df61bdc15382d1015a037c0ba9107121b03bc0d1409f9ab644ac486809f1a4601f437b81bb02ea0634684814112ad027e6ad809f171a08bc89586a90d3a00b410591430645053e0a781491a012e3603e86fb0dee006c027804b02ee05e40dd81a292df0cec618490da2d62444112877d867a2cf234ac33b15c5053602c8d5b225601f404f82f322d61bdc354869d0dea25bc1bd8cc1064a35dc05f81a5038a071c191916712ae019c0a68c99121a1a540a581451a02477469b8d2701de0a6c0bb835f02f61ec43f987510efa029c2b581dc8d2b01646b68d791aca0a6c1af87b10fe61d44053845508b6117c8e58d72829b44ac34a814d038a071c06080bf0d3a1bd43538dd31ada35e43828b8d1afd374e8958695029a07140e380c1017e1a7437a86a7028a477469b87051a7a2e365c6866d0c2e13d42984d779ab632fc4ab4cdf80b203440d481d9024e29d43bc4cbf80fa1bdc0ba86fb220e03bc0d18083225632fa660cd5b225601f404f86fb0dee1aa434e831d142a07140ba81a30106255c65fccdf1a0232ee0a58d2092df356c65d8969067225ba65dd12b185f35f40a28d3a98431e543a3c7f30e8d304606a8d52974b037c16849fb867627ea5b7c07b01be46c2593d1591a8d261610990d492af25a419d8956924b24944ab8b6f020a2772492c9250206041c5054925930a04244924b1ba2561bd406081c70cd234dc3828d3c91af0a9c127478d904a1e3234ac6951a42054465e46958292051c660414d9a6a35dc0a28cd6813f0534593814d013e1bd41aa8ba4829b1bdc8548c1b11ae053458d8d1f0d2a03b409a81bd0396355c2b68b8d18411a560a68b1b1a3e027c8e291d10df61a5437b86f50d4e340c6088d57039630bc61085a709c213046aa8c050a2225a2617c8d719763014617813a99771bec65f819d197532fe0f68cbb997625a2608cb1b1a061bdc60d90a9013e47148e885670af615b46088c21171a25a461781ed180a32ee08289fa985f1bec34a86a723ad2e3637d85ce9637053446c86f722562c6c4fd817502ee02b40dd801b01de348468081870126338258dd12b029a1bdc60d90a90df62c6c077818d220e071c69b856d0b9e308258dc14d22561bec34a86a7171a130458d832923b12c6e37b8c1b21521bd429185271822169c58d4b8d980a44ac0a68d01167a041c4b44b878912145c88047318e621f7a5a8c2a7222113ce86885be829b2ed44b4809f05ee235c8e291d1069a45ac0a68d491a8613cc1c48c2f1a8e0ad41278cbf04161b1612f8d4089e7))) (q (q (ReplayFast.packedGroup 6 0x20ec40d82470e6a1d3c3c38d9f119e0e0c6774d9f80b2096c01d806e99df33bc5b78d8a9acf359c0d28d9f22ca2e340a280d103a202fc0598059053e297412d8277231203ac6e98cdf0eba05ec0bf882d048e1eb41c7835b066e33ac5b78d84a31300346ad51659b3e074408f800d039e2e340a28d431b4e03ac8b28cdf19d205ec0be80a11a15457e19b835a9b3f074408f800d039e367c6a18da7030200346a1814501a2069405f80b300b2457a8b2c00d1a86051406881a5017e02cc02c817f22bf2e9419b913f84ee36825d2c0eb00ea1db40b14b8d8dea0dec5c682f306e62e946cfc2f71acf07446b0c11f001a073c70083f7080235846fe84df1c05358606080b907ee0ff46fe8dfb07360f92682cdfd19770fdc700476d8dee1bd43b6876b105a20f43ae8777025231fe0ed84c70b66169a5d2c37b0dea2e341798373028a369c1a7835312d92e361bd8db7048f00346ad81a511e2091c0a280d100b201d46e987590ebe20ec40d87350e9e1e1c8a58ced119e00dc12d806e91e30514068825d05262972471c6050cd91cfe6e891f51b3d091e0a280d1034a02fc02c873f00ea374c3ac875f1076206c39a874f0f0e091c12e825b174a233e0d280c1017e1bd43e482030532029c12591890c0a19b46f34247828a03440d280c1017e016437a8a5d00de0a641508005048e47ac302866d1ba11cfe0a280d1001a069405f873f14ba0a648f58d448e7f003405f825d174a351a206c3f71b5d0036006840d0376071c89580c1017e1bd488992070f76459439f47bb8df61bdc34e86a700ee01e46b28dc50e4a432426784f50b9e371c2dc88f08e7f481c889840d0376071c0e2912b034a016439f8dbf1aca034446787bb014d233e8898d65018202fc37d869d0dea1a9c1518dd10cda185c2e78dc709ea370c2dc84cf18fe0d5c60647bb881a06ec8898d6501a207146df88cf015a02fc3a4874d107620b43ba875d11c60dec1c082d11b751cfe20681bb038a44ac0d280b300b21bdc90b87bb197605146b6915f1a0a0a6c01b80ef014e05dc3a4817b10761cfc0438285171a35823ddd217119e10340e281a500b21eec0019169024e0a6c8ab47bba42e481c467840d038a069406080bf017202cc02c86f71ace05dc016802f01ca10a4093875f10361d3c3dd80a705360a741288dff1c16181430b91991bf9359e0dd91ff227e07148ff922102f6481c467840d02b2027c0dd81a500b2029c3a4874d0e9e486441d882d103648243ba875d0f5e0a04134812d1ace37540ed857306c1488614d82911ba947fe0bd9207081a056404f81bb038e071489581a5018202fc02c86fb0d3a1bd435391ff242e4864053829b053a09ac6b68e0b0cda185c2e78e0109ea37f490dc5b9099e303290cc8cf081a06ec0d280590dee1bd43a4874d0e9e20ec416881b0eea1d74093812d01ce457c90d88e303b615cc19c8c1ea2bf33948af8d04a42f06ec90651ff82f6056404f81bb034a0164064920904ce0a14053874910761dd48ff8b8d84162e3411752098192481c467840d038a069406080b900b2021c3a18741105a20f43ae874b025a029c26384cf05360a746fe8e0b0c2e0faa903d113119e10340dd81c7038a069405680bf00b238146bc8dcb01a201dc14d9207014e1d243a6883b105a1dd43ae88e306f60e041688de0a40f071c37b91f91c5e432471184531c71385671790c90852388c1ce83f31c2947e606080bf0dea116422e8e231c96467e30b866c919f233c0e38e48a2fb189c71748cf919e00360068db699a71bdc66948cf818202fc37a88cf22cb118c22a845f223e19b430b8e1e919f07147049113119e373a8b1c2a31ba1233e46787b9105a1d340dd81a500b201dc14d920d014d45061c082caa223444c6918d84919f233c8885119818202fc05c80b30dee37fc86484291bfa00c41c984cf22ca095a888c2f3018202fc05c80b30dee093c01884291c65233e8898159013e233c3138dce9a4702fc05c9110919f0bcc467840c96370bcc05f80b92231233e05f80b900b2095430291991c9e185c713440da25634ea006c159013e06ec0e381c52256069406080bf0166016437b86a90d3a1bd411d8323119e00346908d2d1a6e034414f9207163648248b180a719c21d243a5874d006e20ec41e882d0e7e1c7c3c2914104b6348c8fa8d270406103412581770c0a05ec33680871a7a09a43828bb8a28302fc059912d0486467c6934b1ba25607140068d2d053e06ec69080d1119e1aa434e823b0646056404f8059071e34a412e8381118a2c6a89fc0d122fa359a5eec0bf016644b4121919f1ac9297602c88a30fe61e24121800f000a44fa006c8cf0376071c0d280bf016601648fc8bdd053e29740068d79028a228c3f98789225a090c8cf8dca9147016439e8761114529768fc8bdd053e233c0dd81a5017e016406880c919ca457c8f58d051aca0504073912d2282049a006d1f917ba0a7c46781a5018202fc02c86f514ba206c3a78787048609240068605014e19b48fec463223d29764678a5d243606ec6be4a5da3f2233c89581c50d521a7411d83230dee29725eec8cf22560714354869d04760c8c0dd81c7034a02cc02c86f70dea45a46b68e0501a2051403787350e721cec41d882d10361d643bc921b024e04b45ee80e50ae648628fcc1c51c12) (ReplayFast.packedGroup 6 0x47ac8fa819f142e07540bf8d9f19cd1ec637d86f70dea369c6d68da10e0a14e48f5819f19d205fc50b47ad8662307a23ac0c1017e02cc37b840b085200c41ce827b1b820fcc392407188c60d4c0d2805900ea029c3a7881b0f5e00040de81c90dee1a9434e80712192189437b8001039206f423181a500b201d4053874f10361ebc03890c908ea00dc00081bd0df6173c37b81c908c6069402c8075014e1d3c40d87af00e2432437a8d050e0a0cdc6168c230b72472c3cdc6071b5d1c8e1fb8dfc80e3069437b823f0c9e01c46ff464f8e0a0cdc1bf835c847f1bdc11f8d6c8b07189c60d4353800206f4906423f9ae60cdc31385391835047e89a82448003000469d40718a7201a63138333183500de00081cb1a7500060d280bf00b21aa434e811f000201c40348723069a0a7c17b83230c9e462401b8583019208fc0e08bdd19ca1e148f5882d1aca1eb48af423f85ee0d3408f800d039e0d4c07582f7053e030405f80b300b21bd411f83370f360924121860503fa07fc336827b0f9236146e88ceb0e0a2dbc0f18bc08f37069437b87890f0a1fcc41687610f5a04bc1af85730af6077c0f38bd88b070bdc327918901d601d414f834d023e00340d280590f36073c1a9895f03fe090c3c487850fe620b43a887610f5a029c097858306bd1e6e0e08d7c8c831bdc22e846124390d4e1a6800d039e37d46f083890c822eaa01bc00100e201a439182f7023e1aa434e834d0646193c8c482bb0f3600dc17b9189069a07041c781df06a62efa01bc0371b960cdc52d479b80b20a7c17b864f01a61e6c8c48075001a069405f80b3047e1ec4382846324251ec613b91ee8f37030405f86f50cda19a4302866f0f360922327c2f7053e00340d280c100b2097412d864f1a7e091c6a48d471a820e248fa8c11118a1ec46a2464f84b60bdc14f81a5018202fc02c86f500ea279c906920f04060cdc5dc835b0f5a1ebc416881b0f0a193c12588e31afd279e12d825d05ee0a7c0e08e4912bf02fc37a823f066e1f24467838903be2f040ae856d13ce07945de48cf9b7a47d46c5423f8dee08fc5d8479d8c4e36fa3cdd0c305951d1e13d8d648e7307040e68d6c80d301a4391c001023e02fc70491bf1af91c6e1a2816480d301c4000811f001a1aa434e834d05ee0c8c90f91c500d2091c1a98e488c8302fc059833704ee372a2bfc0870e8e1e221a9c2f7053e07041a984759ae20fdc6ba4353838201d40d280590dee43246b984111aea0354053874d105a1d743c28dd300da2f72123cd57038234fa034c2f7053e00346ad834d023e00342b381cf243e069437a807501d608fc1a8815d13de07944b08be30ad215ac03491d4847f03ac03a81a50dea2ee42bf857b23aa01a44af40718002047c00680c1017e02cc37b86a90d3a1bd43538d431ac646fc0e083231b4e36cc038823d0a7236b486484291b5613d401884cf04f6368419b8baf06a6305a11ec6f70dea487c1a78353183d01c605f80b300e244fa0efc6f70dea2eec61f835517e501c60008d63038236cc05f811f237e369c0068d430dee1a7437a86a7066e01c45fd8bf30a7215ec6d6913b17e101c605f811f0002358c8df8da70536030437a80711b7219a433781c11b66334c0f181df1b460e246d241df801a350c03a81a5015a02cc02c80d30f3e0a0413e8ce923623602038c0011ac607046d980bf023e46fc6d386a90d3a0c8c0068d430dee1bd43538705006e368419b8bb9183e14e44b68dad024a432427a8c16806f02fc059827680032e346b38001006e01c417991e71b4901c65c68d67000207346d9800d1a86051406881a500b2374c3ac883b0eea077c2dc8dae806f359c5c6800103a2047c06080bf0dea1be46d1919b218a01c2000c1cd028a034400681a5018202cc02c86f7048e1c6c3cd88cf0ef21dec416881b0e461ce43ae87850e9e1e74000806f04ba08fc11e8d471bc201d407580a7002a116c1c991ec8003051406881a500b200040018129006e097411f8de1014e133c22a845b2396376a01bc4c7028a030405f80b900b200dc3e48de105324674267860507d6376201bc037000a000401a80d1034a030405f80590dea0a4c88082cb014e09140bd866f0c8219a423a48cf8e3607340a280d1034a01640ef81d902f6233c3ac875f1076206c39a87970e9e1e1c681806f006a0004002803719de44060d280c1015a02fc05986f505260b2c05382450cde1904049866919fd340e0e6825d19df37842dc8ddc919f0694068814503be1bd438d81cd001a016437b88cf04ba351c6f080eb025215a42b98998919f0694068814503b205ec0ef879b039a003402c8cef1a82355c467812901ca039c681804f02291e6e38d814501a200340d280bf0166016412d8d9f0e6a1ce441d882d0eb21de43cd81df03b233bc6a38293058a09f413b8d4499df05ec0e681a501d605f40bf8129119e23c667c80a11a35233e37b86f50ad215cc54a471b848e0bcc0e6814501a200340d280c1017201648f38d491bea01d407588cf1b1600ec0ff8d9f0e6a20ec38d8759002a04a41c984c7099e0f946f648cf801a352403a814501a2069402c91f5220236f48a28299014e115422d845f239637ba123c00d034a23c44678d471a920e0c12348cf834a23c40a280d100b201d40758dd319be1d643af817b02fe)) (q (ReplayFast.packedGroup 6 0x25b2621c6f7223930fe3208001018202fc61ec35f1c4d30ee37b8dfd1c0a432429c8dfe985f1c9429c8dca983303ac6934c179b7e0a747054b6f96de051463f8bbe982305140ec915b1ba52fee1f9839d1bf52fd625e853297e7444c5eec3f71b8d2f060a08128977f01640a28128977b1a9c2b3869d07aa13d437b86f5183e305c29c84cf1a612eee0009113001a2ebe04f91331ab92e96313841a9637003400091131a8a069402c81cb1a4e05146e98ba5069e0762539c29b22c52986179824e8e3711842298e3e8d8b05145d2464187ee38f2231d1611be90e06313827304e2003c1a5816286bf1bd48cf433385360cdc008801302d2104c139400980123792038c031049d002606080bf0dea1be48628071001a00048899177034a0164005803700121ce46b68d4b1c1636fc70281bd048e34b405380eb0e960e0441e85390ed60ccc0b440098e360004889800b006e01c400686f514e6091c0048d3f1aca0e3c19b8bfb17ea189c320424788ba118a004c1c100e200040059113006e1c6c539800d22ee069402c80a70e921d3c41d881b0f2e1ebc0048705048e372c19b835b05e6348c5308d9880130034000911322ee002c01b81a500b2029c3a7881b0f5e06f438d835d0012349c19b8d1e80130034000911322ee002c01b81a500b2029c3a7881b0f5e1c6c1af82f306ba1d2441d87970e6a06f40388a7300124444691803b04be0b14037871d028245746864009801a00048899177034a0cdc04f82691a461b140044a73801a00048899177034a01646bf8dd123de0704725911f014e1d243a7883b10361e5c3d7835b1636298612f827d05891c6e02c800d000201c40059113006e0df438d4641818202cc37b87050c8207046b990c9085235c41ce83f31add190606080b30dee3852231c6f70c82118c23081c105911d1e8648e2e8e37444c8bb81a50e7235b46a58e05037a480c69680a701d61d2c41e876b070214e438d4381834a480c053874d105a1ee437b8dff223243241798dfd057b133c8ea40718002030405f86f514b619a4005807107023822038ca5b0002030437a80bf0cd2002c0e8838f057a29848898037001a01c45398d5d0e8e37425d5c82d22dd29ce0068001222645dc0d280c1017e02e405980590dee29cc894825f1756093c88891d10062082c31391f297570034000911322ee069402c8a73014e1d3c40d87af0e9220ec3ba81d10dee0bcc1af835b0c76356c61d833702ba36f40ec830d185d01c60068001222645dc0d280591a96382c53980a700e244a2539c6f50c7a190c6224a6181821bd405f866905820afc5308a731c15298615f82c114c20afc16080c10dea02fc334800d0002444c53991ee857b074400080c10dea02fc52d866900160e3c889800d0dee2eac15e8c47187a2fdc62182691ba235146df870502c205741aa8dcb0396349c581c14519bd0af68898381057a2c0c6df4bab8002444c06086f5017e296c334800b006e07441c7800d034a01645d591770dea1e7c6238bf7188619348f78e0a97570e047058bab08ae1174230918697570e040068d4b0002444c8bb81a500b2449c053807184be1d346c68071105a348c696875d05e62e360a28dd28ea71d4c71484591c692dbe70281cb1a59296e37c8682918b1d24053474787020cdc56940719b1a37a41868d22806f488414a8dbe800336dc00080371c91000646280c1017e1bd4038866d0c0a00040de800d034a02cc02c86f714b61d1c69f80d113ce2c2413d803103fa10a408f80791aa12c268bb8d450406047a4f3c6f708b6117c584474794b6231406080bf0dea01c43368605000206f40d280590dee01d44f38747240a047c22d845f24391d1e05f80b303fa080c3a349e780ea296c4f388c5018202fc37a80710cda18140d280b300b21bdc352869d01a218841ea90c916de07f40078005040609ec392845b0a72029c3a4874b0e9a1d3c41d883d105a206c39a876b0f0a1fc4037816902ca09241aa81d50b0d2dbe08f845508b638aa52dc9e704b600346ad8001037a35f40388001037a00dc06086f5017e19b437d86f70d4a1a743108d9d0b9e38f486491f50b7238cc6e7853913df0cdc60c49e78002072470448c5800207246db829f1c1101c600081c900e211d623a82a10546369a23acdb9053e382a038c0711c9d0d4e1f98e1880e30d4c00081c9006e003437b80711b6638146ab84751b960cdc462845d08c20b261648e2e918b11d46e58203001a355c03a81a5018202cc02c86f7014e1d2c41e879104e6189c70a4475801a355c03a81a5018202fc05c80b300b21bdc13d803103fa08342148d991c5e096c22e811f0c0a181c1f38e2280e3118c1a9800d018202cc37b8071013e350c23a9133219210a46a7839d0f630fcc6a64475801a069406080bf017202cc02c827b23d647d401881fd19c63504039825b023e181430383e71a9d01c62318353000206f40e481a5017e02e4059805900ea029c3a6874f105a206c3c287f100e211d43d88d631ada35cc6b2920f0e0a14e413d825b0b1600b45ee84c705e604e23d8c46306a6069402c8075014e01c423a874f10361fc43a4883b0e6a00040de81c9001a02fc05987b113ce1c14462853904ee37124f3c0bf0166257e13b8dbe918b0d4c00081bd034a161c2dc8dc7001a02fc37d86f70dea) (q (ReplayFast.packedGroup 6 0x26fc70282b7147637d24dfc075066e372c03f898505621db413d8db31c5e07f4106829f1b32096c01d8e3900b21bd406a8451023e029c302874b0cda20f4236871f137e388a58dc0610d8a2c6c61d82b700021bd41bb8a3b0a721bec37b86f911e20204234842508520314334839d059e443c2264b1b8d8a2c6c15b8cba96371be429c88f101021bdc23484250df610a41ce844d00c2000406280df07ee380451d910e91e337fc15b8a3b1bdd1b1629c815f00ea0cdc3628c2f00fe2614158827b03fa08343a3876d80fe0ac413d80310dee11a4214474780b21bd470d8e2b1b5a364c23680d508aa0a7c12d866d0c0a047a362c337039d105e1588dc6839f14e437b81a5010211a4214803107ee436c6e341a587ee38aa038c35f1c3d003672584cf1a790006000800981aa38f2000c001001a030405f86f70c8200246a790c906be2eea004c641001a00048899177034a030405f805900e200240de81bf0382305c3a380a70e9620f43b587910f8e073c1af86c502ca105c60c46c58dee073c864876d01421b140ad40a19a7a0284705476d9a4e1b16075833f02d1073e6978dc31bfa0286075833702d100260388641001a00048899177034a030405f80590dee1bd400481cd0396305c61f80a10eda43240e784170ed620f43a580a7182245fc19b8c1f18361b143268d7e882f05940b380eb066e34b20e7c0bf0182000432081cd182e00348899177034a016420b8b1b014d028661f8009039a01c432086f70dea073c0508b6f219245fc19b8c1f183619344784b6f9c521d4c0e9c457239502860e78c3f017e030400086410012073460b81cb00e200348899177034a02b402c86f7014e1d2c41e876b0f221f1c0e980a12192056c0758169066e35820adcd2d1a620ccc5d240098002444c0ad8c3f017e03043208c171c9e0a7400491611b79056e61f8001001219043a38071001a444c8bb81a500b2029c0ad91610392393c0068001222645dc0d28059014e1d2c41e87c700e21bdc5b78c452192311c00880eb174a34c2623cc4516de35ac37b90c9001a00048899177034a0164053874d105a1d743a5883d0f8e01c46958bbf098e311c5d28dee988f030405c839307c931163208dec96df00048898dbc82b71d3c40d87f10e9620f43e3876b22ee069437b815b02ce05940088b6f066e37f470590c9174a37fa5b7c74f10361fc46df8d651b96374438285870b72371a0adc1a5015a02cc37b817b02b6074c5b78dfd1ada43240be817f1bfe344c678862700921064215809496df1bdc37a83370142307c60d90c90e0a45f20e9d1231afd056e37b86f51b7e35946e58dd10e0a161c0ea899880e319040068001222645dc0d280c1017e02e405980590dee056c0de81bf038230ec60b8c2f0e8e0cdc053874b0e9e20f440d876b0f221ebc61f80712192074c1238b6f01d6058a5b7c33704e238bc382834506b909c619b8627069609c2123cd370a7234c20e9ce4b0a72310a038d113185e0cdc37b8e291c4614e43828e1b06c210a4179807082b7190400081a5018202fc37b815b039a072c0e98c1716de31143b690c906be45fc19b8c110d8a091a608cd3d08ba34c2362c0590d891db60e581cd0c820034000911322ee069402c8d711a5e304407581450ed931168898dc306be105a60bcc1705360a746fe835f1c15305e8898dbf1b860d7c5394b6f83a6056c0e581cd0c820034000911322ee069406080bf00b21bdc053874b107a1dac3c88c1121920d7c58d8b6f02c6003c0758273230634f25b7c15b03a62c6c3a6882d0eba1d2441d8775039a159c0d286f70dea058419b8b6f1ad92c6e3a6882d0eba1d2441d8775039a00048898dbf16363592608cd2f1b8637f407590a883a7074c61f8c11048f091c6bf4c118c8205ec0be817f11e2115c22e91cb188923c6621873988a238fa20bc72508ba37420e9c15b039a00048898c3f03a608fe5398c1683a7056c61f815d02f619040068001222645dc0d280ad0166016437b80a70e9620f43b587910f8e073c05090c9030235fc39c8d730666189c20b82710856021404c8ce4814305ec6b8817d02fe34540508cf2839f00048898dce82b719040068001222645dc0d280590dea30bc3a381d3039e23c4727829d014e1d243a6883b105a1dd43ae815b047e34dc6088d78847f056c00091130c8230bc00681d311e2393c14e874722ee069437b8539188e43246b9823f1a61311e320800d0002444c8bb81a51ae234bc11fc145228d056e0bd823f02f60034000911322ee19043a381a500b230bc0e988f11c9e0a74053874d105a1d7437b853902b643246b9817d02fe311668b80a119e9056e0ad815d034a1bec37a8d711a5e2efc2b4857b0b9e308a478c009000200340e791610c82030405f835f1bd9074e00086410e8e444c617800d22ee069402c86f7039230ec19b829b014e074c3a5883d0ed61e4461f8163001e09cc4788e231c9643248be48f1801a00048899177034a0164053874f10361ebc3208009015a02fc29c8c430e0a482c1ae4747818202fc37b88f123fa388c8fc874691e30d7c71184551c3d074e0bd80012226190461781c918760a6c0069177034a0164053874f10361ebc61f81d3047f35e40be817f11e1074e61d829b066e1bdc29c8c430e0a0d740e98d71219208fa0e9c6f503a6) (ReplayFast.packedGroup 6 0x1d3c382881b0f5e0d721b0c36101aa38fc38286f514de019c4b64361853647f402c80a70e9e206c3d78361185e1c141aec35d18321bd437c867f17f6377260cc6f50dee432437c867f186619c41fb8dd897f730cc1618a6e86c347f402c80a70ea21fcc40e874f10361ebc0318c2f0e0a0d841ae82f306f62fec329866f05a52fee302825491e302c416c42c78c9e091c0b08bfb11e20b1c06980d51c020aa46ee42c782c2091c3278bfb11e2393c04086f7018610a41ce828f219247f40d9807518320aa467282c70c0e210260ccc45187523c604086f7018610a41ce828f0d3a4324352862523fa06cc03a80590dea0cdc47880a701aa472c71f87050f3630b2478c28f0d3a1a9431281b30dea1d3c40d87af06a61c141b08c2d11e229bc1208dae97f72fec60c8ce781a2034c06a8e011bba31fe8ac8d749833193c0b08bfb1c9e0a7437b8247219247f40d9807500b2029c3a6882d18fe306467248419082369260cc78507ee3062672ce4f1bfa36ac46e8dd898ff05848fe80750366193c5fd8e4f053a0164053874d105a1e1437b8247219231fc66fc6f72192000437a83f719a737f41bb8cbb870637b263fce1f18330a7400080590dea36bc70082030c0e0de4179824a97f7058434e86f7048e432435286250c9e06cc03a86f5066e0a6c6178705185a2fec06a8c1897f71c148fe8059014e1d3c40d87af17f60d82623c39d01be11325fdc7050dea1a7437b90c90d4a18946168bfb0c0e10325fdc6f517f636aa617c6f7219238a4608c3f71c7d2c6e58d842897f70904537464f8c9e091c04086f7182230bc06182af08522fec61d4c4587e637ea617cc11048e020413b4c199b5e181c70f464f9832193a608cbdd185d193e12380810dee193c0618429006209e46084c3f81a603546ee435386a638a2608c16118223742327c64f1833444c5f98c2e8c9f058412380810c9e09dc608c70502c21a7437b824721921a9431286f5185e368430383311859193e04082771ba111c6263813a848f058429c8e3523fa06cc03a800100b238ac06a8247051e029c3a7881b0f5e11c46e2864f1bfe0acc1548dad1bb6237612e86508c9f02bc05d85391c5638d437a86f9066e1c1432782a71889193e29c8e350e0a0cdc352869d0dea193c31291bd185911c67158e350dea1be415782a51bfe19fc6ed87050ce20cc461942478a7238ac06a81611c6a47f40d980750002016437a84711822371414e80a70e961d343a7883d105a206c3c8875d0f0a1ebc60c806311ba37fc1bc800b05e60c548ac8247171a35ca46ece2b1c6a1bd437c83370e0a23740628c3f01c2311633f8ddb0ce230ca61fce2b0df61bd42e78d730b72308a60cc29d00021bd46d68c191bfe0de41bb82f3187d30666d68203053a06cc03a83370e0a09b41a1835c9823016403f898504f636b4011803103fa08341508d9304b6047c30283e7237911c629c8e2b01aa058471a91fd036601d400080590dea02c423883d51822371414e80a70e9a1d3c416881b0f0a1ebc60c8c3b06f20ddc1798c3f1b5a0c1c6f74c3f80b244b412e8def0706376a60cc5391c6a0a7471581b30df20cdc382835d06f619ec37a8c330ce20b646ed464f866e06cc14e870506c20bcc1ae837b0a721bec6d6864f05ee35cc123813b236e07e2608c0bd016e058429c8e3523fa06cc03a800100b21bd44c2827b1b5a00b40fe820d0542364c053825b0e9a20b43c2824305e604d41bc824705ee37fa606c6630cde09fc8934bbd84ba0b2c861912c82c305847244b6f870637d2163c05908be46941634a5b81a6032467642c780b21e141f98da91bae080c12e8244839f09fc136416182c20ad4155828f018602d429c81b300ea1bdc0e782c711ab4324214839d11aa23c61fb83fd1c1d23563628e1e8e8f097408f42c780b21bd47158ddb1b5a035422a820304ba029c08f87490c0a20ec33187970cde09fc16341cf82c20ac429c81ce82c3000437d86f70dea1be4478866902c20204212874708511b161f98e1082c31bd4478866902c21b1429c80010df637fc715837714b645644df85cf1ae616e446a49bfa1c20e0c8a648f182c21b144df8539036601d400086fb0d3a1bd4353844f08da11a470d8dff11e238ac1bc84f5048e2ef406a82f301d6133c2b691d5181a0a442e791591bb526fe29c80010dee1bd437c89bf0cd22dbc040876d085236fc012837721c21a0a5b7cdc5147701fc13b49bf88d237fc11c8dc48d8b000437d86f70dea1be4362808108d2109421486690e8f00941ce8a3b01891b16362829b137e14e40d9807500b21bd41238e2b01aa1154053874d105a1e143a3866d0c0a0fdc70d835f1b5a0bdc101824a937f018400086fb0dee1bd437c89bf010211a42128429018a19a41ce8a3b96de11324dfc5391c651d1e715846d07ee386a362c539036601d4362876d039f073c39246c59b8a01fc4c2827b034a07f4106874682c3057c0ae816114761b1460882b7137e3812608cd3700021bd44df8e0506f20ddc179837b160635e48a48df49637009406246c58d8a2c6c15b8bbb9c020fdc61d4b1b8df22c6c04086f708d2109437d8429073a113401280010dea19a40628b6f81be1a0a58dc6c50a7228ec0b0815d00021bd41238dff056e0de41bb82f306f62c0c6b991491bdd28ee0b0815f1636))))) (q (q (q (ReplayFast.packedGroup 6 0x524094875f10361e4c139835f1c6a115c715435f856a0d7a139cd31089e0a6c1a680010d521a7437a8dad0646080c17b827311822ee452e864d04ba38d41a98dda882305840e982b911c60cdc22884110dee1bd4000844f0b62159c0008e1f09be25a460881491c6d0d4e352869d0dea0aac3368bfb0c410ae60e9829b0362058403a800100b21bdc37a80a70e961d3441e882d0ed61e443ae82b9102a0d4c70d919708d634c42d880eb098e137c09481491c59205615c81d3053601d40d88059014e1d34416875d02c2000437b86f50e3616c42638845185e309c40a82471c36465c6984c2f856a30b488d48458dee1bd4000871b0b62131c02c8e29108a137c07581290292391a616c2a71879205637b81610dea000438d85ad0b6616c426381d3053601d40d88059014e1d34416875d0e9620f43c8874910761f5c19b8567184e080c139840f048e211440a8bf30cc619bc8558c11a36a34ca5f9c0590c0a047c12e8de4902b0aac40a48459c52465c69e4247836201d4123481580b2029c3a4883b0fae38f437b86f500021c6c2d685b30b6242ac33784010cd2391c26f8e288e3711ac2378e2887030d2c13642b98572074c14d807503620164053874b107a1e443b581a506a70cdc14d81b100ea0e0215cc1610dea1be438d82b906a638d42378609856a43121a9cbf3056a304215cc71b03a60a6c03a81b100b2029c3a6882d0f0a1d2c41e8791066e05842b386f5057236b46ed820304ba09cc8ce85d90c52182440a883f108a1c1c53742b983a60a6c03a81b100b2029c3a6882d0f721d2c41e87910ed61d2441d879704ca0d340b080010dee1bd419983f704920d4c2d885ad0572131c1ef83f90c0a198c3378daf1bba38dc12e85c7228235d238dc71b054e06945f9c1d3053601d40d88059014e1d3441687b90e9620f43c8876b02c20ccc1fb83528e370f540b086a50d3a1bd438d8e3508de2f761558bbb8c4219b238dc1d3053601d40d88059014e1d3441687b90e9620f43c8876b02c20ccc1fb8353055638fa1a9c00100b21bdc37a82490b62131c1ef86050cda38fa124c46f1c7d074e0d8816100ea09242058353081a1db438d81d318851036205872506eb114c6e343538dee1bd400084670b62131c0408429073a0e4c012803121920d3402c8375130a1db413d8475054a029c3a6882d0f720d4c5dd840d1b552eee02c83df07e6181c6d4437588162f7439242499776092422b845d1c5509265dd82a30362058403a800100b21bdc37a80a70e9a20b43ae824922262fcc6e1919708d6349c2d880eb098e137c09481491b9109265dd816112da0b1c124816103620a8c03a8059014e1d34416875d06ea309e00080590dee1bd46d5919708d634942d880eb098e137c09481491b610dd603f82a300b2029c3a6882d0eba0d3400086f70dea28ec05d80c30b62131c206919709be11c412e82790e9a20b43c28059006207f4122860506e911c602c92011bbe34a40a4812c881b01fc3a6882d0f0a0a8c00080591bb2097413c802d03fa090c17982f7026a34ba124c07f054601d40d88059014e1d3441687850f7200041ea840d1b5a46f46ed825d048a09240fe801305e60bdc13d83df1a6202ec238440d80ea103460cc39500fe0164053874d105a1ee400086f70dea181c1fb83df098e16c4061827b1bba07f43a34bfb8df61bdc37a846b0b6216b406284df01c217424b6c2a300ea06c400086f70dea36845ee8dc3232e11ac4b68d269777058420b8e350e72374403f89851b720d3423a81b100ea000437b86f5182238a48cb846b1a7a25b62d880eb05ee131c8ea473f8e9a20b43c28dd100fe26146dc834d08ea000402c873f054a096c0ff827b0486008c01682f305ee04d469e441788de105c88982b506be2f746e144178dee1bd4000846f0b6206c41be864f082e25b48cb84df0b0236846e48dbb1a4e052412e8b6f85ee29724b6c8e31c36114470f48e388b2114c715464f852a0a7c6d1441780020df423781b100ea016437a80a70e9a20b43dc8785082e193c6e184630562238a327c6f70dea11bc2d884c7036201d48cb85811b42091c69345818dea1be415890c488c701646d58dc31bb201fc158827b04ba07f412244178dee1bd4000846f0b62131c02c81a5072a0f7c30283f7082e19b21bec6f70dea11bc2d884c70b5a06c403a86fb0d4a1a74155866d0c4201948cb84df0ba20384062807f1b8a36846e38d27053e1144123c0eb05ee47520b0c24702c21bdc8648e2307ee38e20b0c24702c2035471c435d8c4a181c6134271854a47aa0b0c161048e392c717845d04e2381411c8dcb0c4e0d746d9846300150d760b082471c9608e46e5807502b21bd41ae8de104ba2aac328858114d10d7600086f505522dbc1bb427182c2091c725845d00ea01640d882a3014e1d2c41e876b0f220d748898dcb0c4e0cdc1388273001e058a1aec161048e392c22e80750362016415180a70e9620f43c88db306ba372c3138337040609ca1aec2471b660584725845d00ea06c402c82c71bc209741ae86711c710d7615180a70e9220ec3cb837d05950b1e03f82a504ed091e3278161048e0b1c1ae896d00162eea4b6c1610c9e091c163835d054e337c3d7ce0106c345846f8435d836601d419b8361054e30fc1b082a7053647f402c80a7185e) (ReplayFast.packedGroup 6 0x47c1aa806d1331162e5d2858a8ca31bdc37a8e231c521c1460f8337058e370a138c6f70dea2054155866d00ca43243028a3b04e236dc0d8806b00ea000402c86f7053e029c3a5883d0f8e38cc6e78415085e0cdc67e88d301be0312138cdb7002606c403a8059053e029c08f874b04b620f47198d9d0ed61e44199921482bf0fdc035807500b21bdc227815f1c0a37f40d990c908da37fc23a8e4f014e1d2c41e876b0f8e09c40088169067e0592138cba5082a36fc217827119e1057e22783f700d601d402c86f70dea06c43288475014e1d2c3a7883d10361f1c3f8879b219227bc0af834f066e2e9460f858b8e0a38ba1a7c6fb0dee1bd437c834f0e0a161c23b8415189a1c941388448869f38bc6e5841504e210bc67c415f87ee01640358651089e01d40d88475014e27bc3cd80010e9620f43b5874f10361fc437b8c3308021d443f9881d0e9a20b43c280bd0df61bd41c98011002605a419b815f098e0fa430282450496096c1798355069e233c0ef8653071211fc2e78c8a82bf06c422780c3017a02dc123858b1a6e372c720827b09ca057a4f7c74b107a1e443b581b100ea310c39f833313dd30ce37b86f51b6636e43d6c7050f5927be3a5883d0f8e1dac0d8844f016202dc035807518861cfc20a8337085610b421781671c3233fc0bd804d0129162e382858a8f3701ac37b86f51c4636ac7148705183e0cdc6e191f51b22096c54a46518362113c06180b700ea11a42368e1b1b560a7c053874b107a1dac3c887c7052e1054199835d84ee370a14bc0b1016e10ac216842f1c1e33cc026809682c31bec2e7806b0dee392c6bf873f0b7227ba0afc02d026d01ae0358ce702c219440af8c450566446c005415f82be1e6c37b81610dea00041ae85ad0b6201ac55686fb052e387a328c15f0f3605842b38c33187a30ec03a80010dee36bc6ee8e1f1822097486481af1c5611743288cbb8472371a61dcc3d02c200041ae8c3a987b30cc31b879b00d61bdc6fe8c3d219245fa619c15f0dee058437a800106ba16b42d8806b1c9e30cc3dc8c4580d6057c7004c338df62054556829789be17420afc79b06ba01ac0af87af1c9e115c622800b1baa0a5c6194c4580d60d740b086f70dea00042d885ad0f36057c3d78e4f08ae444c26380750df60a9c622837922b20bcc18a8c2918ff174426f8dc31a5e0a7466a4c4580d60d743cd815f0f5e393c22b8c1718651ebe00086f50df20ad41af86691bfa0ddc65d868282bf1e6c37b81610dea00041ae85ad0b62131c37d86f90f5e393c22b8c3d187619fc0e98c3f232e137c2e891bf055e31143388c7f035e057c692825d14d531fe22b807500b2029c3a6882d0eba309c200825d0ca23722622c07502b2460469480eb2316475261fc6f90cfe1a9434e86f51b563764312825d0ce22a9261ec475186530ee37b86f50b5a16c437d86a90d3a0aa48ac837706f217441c184e1063d30ce3cd81610dee1bd4000835d0b62131c035807500b225a66fe919709be34b470180eb035e05243dfc0a7230a04a23d7c16100d60d743d087af0f731bd437c82b721891ebe3cd81610dee1bd4000835d0b6201ac6fe84df0802380a3d0c6f70dea00042d685b10df6205426f85d122b238223cdc35d00d61ebc1fb879b0c12002c70046098dea1be4304479b87ee1ebc1ae816100ea01643d08e4f08c21e6c0e987b9105a1d34053815f0d3a0f5435286250df236bc33f860708751e861fb87af0dee0d743df87a108b20fcc0d2808108520e7470847bf9b5e0a4c6ee47a187ee1ebc0b086f70dea00041ae85b1098e01ac02c8e01056e0ddc334866d06f619bc30289691b5e37741ef825d0f7e0b2c3d987a092d30e4c1ca8aa91c551ebe035896907ee1eba614c1590dea069c5338d6d062a0de25eed1131b8d2ed606f88e292d30f541ae806b02c201d402c88151c9e11841fb89690f361ee4416874d014e069c5568c7f1ad92ab68ac8e008f371e6c1c98395034a2aa637b8a69810210a24b4c2a11b5d1e6e23086f70dea00042d884c700b21e6c1ef435d80d60584352869d0dea1be4235846f1c9e25a46fe835d14d2376433f800b0ce236ac312825d154b2a945548647155929a600086f5018601ac0b0846b19a625a6035816108de393c23586a50d3a1bd437c83f71c0225a46ee867f001636bc312860704ba2a8c552863b154d25a600086f5018601ac1fb8e0106ee0e0c6f8443ba34e30a20e9c2970542368a035c1610002074c06380d3019203546ee88d5066e33dc03d806b06ba238c8e5835d069a159c354869d1c3e38ac8da8c111b5e019419182f706a62ed43138e3e86bb11ac70f406b82c2074c06880c901aa33dc03d80d31bba235419b80c700021bdc37a806b0b5a238c1ae84251aea10ec2e382b891c7018c15380c480d70584233806a86bb0f5440a8e2b1c7e189c1ae48d599ee09c46e348158d4a1a7437a8bdc80d7074c06a80c901a605841248e2b1bba33dc1388dc7066e189c0358a6886bb0f54352869d06ba36ba362c6f50df2115c3048c428823020437b846708520e7436242b987f20fcc70941d38dee05840e9846701022352139c0810dee10a41ce8025084a1be415380c501be07ea0e9c1d3066e06c40b080750002016437b86f50572113c2d884c711c6104470d8065232e137c6988e2d01d6)) (q (ReplayFast.packedGroup 6 0x73c33f83f700d6056437b858308e20cce6218dd123de0ccc60e8479082911c637b86f50ce21c1464d44638d4a1a7471486250f350e0600986f9039e19fc1fb806b00ea016437b86f51baa37646f3838103620a8c03f8985014e368c3a6882d0eba1cfc2388de10e0a118c2c3447180021bdc37a85b109d2131c26f84708b0f06c403a80590546029c3a887f3103a1d3c40d87f100d61c142c3847f0ca51cfe009807f130a368c13282a3036201ac03a80590dee1bd4061846b04f61f246f081fd04b61c1408f8463993218e464d41cf87ee004c00086f5039e0adc1bc84630c120c1c39f44638026118c3dc80010dea0adc1bc82f300ea0164237846d1b56388c12e8293036608e40538b171b85118e6ec846d0f71073e1fb801300d601d402c87af08c6444c304803708de11b41c98dfd1b86029c19b874b107a1dac3c88169001e073a231c3f70f5e000437b86f508c621140d881af072637f4467d18d1a5921161fb87af08c6004c035807500b21bdc37a88451bfa369c864858104ba0a4c6ff8dbf014e080c3a58bf3107a19b4331876b0f8e02d4057866f224e0a0413e8cf11b1a012c04b8093085605ec20c826902cd211600986f90d0601d402c83f70f5e0a54053874b107a1f1c3b58463002601ac37b86f50cc6211419b8169183a0044007847917e610548e948458dea0fdc3d784630cd20ac46e74463802601ac03a80590dea02dc061846f08da0e4c6d58dfd053e097405387490e9a20ec41687970f0a118c30286650cde0b2c11e827705e644b46e144639b5601648ce84628f5f004c03a86f50df237546ec81b108da16041af8dbb1b46193c1018bf30d06198a3d6cc95191d1e6e33881d28b1737fc3138c9687031bdc37a91671bce306c60f82738c7630720e9c6f70dea326c64b86471921056e0e98e4e80e3331c14c8da280d30cdc53240138002004c1538069089e056c1c0807123fa393c22e82728703056c227845908be09ce37b86f51c7238ac13985ac82b7113c37b86f508a6115c228815f188616b41af82731c3501a600982a7000201a40ad81b1155a30a21bece3f06c311b470f415b80d2004c1b0815a82c311bc71c415b80d2004c889806b00b201d470083811b8d01a600982a700021bdc37a858b00d206c40d78c2922b20e4c69685b109d21c8a034c58b00260a9c889807500021bec37b86f500d20d348ac837905e60c541fb815b0f5e393c0b085b10b5a131c63f416180ea01646e5837d053a455a0adc3f700d2004c00086f5054e0de418a82f306ee45848ac858b222601ac37d86f70ace1e6c2e78e4f06be19a46b889bf0b7223da034c58b00260a9c031806b00ea000402c86f707ee305c053874d105a1d7403481610f5a393c7028dfd21922fec0ad8dfe8f5b0a9c889806300d6000437b86f50b0616c42d6884504e61e8419b8c1b11a6189c5fd8e1a8f43131c02c8dc309d2137c6938dc901d6052409445838dee388c6e58e4b21920cdc2c18e2e82c30d7c6178e2280d301d402c858b00260a9c1fb8c17014e444c03586f70f42058403447a18b1630b400941618b16004c153911300c601ac0ac80010dee1bd40b080e1018a234c47d870523dd05863a7881b0fe2159c009911300d61bdc37a81610e0a307c2c383370b7235923cec42f11c9162e00982a72226000437a858b069a45641bc916118520bcc18a83f70e7e1e6c727437d80b20df46bc479b80ea01646de829d014e1d34416875d1a56374c0a28d6a8e7f11b46f6458b87ee162c0d8839308d637f22c5c3f70026444c2c5806b0dee1cfc034cdbf1bfa393c86480691bfd1cfe00991130b1608fc03a8059014e0fdc03586f70dea1be44f786510e7e0cdc60d8c1f0c7619ec60e473f9b9611ac6e146518dee1bd43d6458b8026444c035807500b211bc236839307ee37f46e18381866e0a6c053874b107a1dac3c8816702d2003c1c04393836206cc702437d971a34da1aec0010dea0aa41bb838322b235aa009c0010dea004c1548377070637e214bc2992259056e37b807f0f3a23e2009ce3d0026056c14b844f08a6115c22887a118850a5e0ad801300ea000402c86f70dea0a5c2d887a1098e11d41fb8968852f11ac39142718f6e20f43e3415b802601ac000815b089e114c22b8451052e310a0adc1b1002601ac03a800100b21bec37b86f504e216c42d684c7052e11d4053874b0e9a20f4416876b0f221f1c3ae83f706ba211461380652192465c26f824702b617444b680e100fe0a94062435d8dee1bd400085b1098e0fdc6d582471a5e13842008e20869f020421242978dee2054155806521922fec1be833711a509c6009846f08ea01d40d88059014e1d2c41e87c708ce11ac06180b700d60fdc38d8e1b052e1064313835c80270fdc0af80131c11057e37b845508a20b22009c1b102be0fdc03580750002016437b86f504e211d4053874f10361fc43288065002636cc6dc8705183e23ec2c383370b7236846b182a501c20312009c6f7219201d40d88059014e1d2c41e87c700d61bd42008013069e0cdc60f858b036201d4035874b107a1dac19b816901ca019400080a11c8e139409b434f8e9e206c3f8874b107a1f1c0d8806b00ea0d3c39f401380ca01d40d88059014e1d3441687850e9620f43b5806b0dee1bd41c9801100260f9c0b486050496) (ReplayFast.packedGroup 6 0x19c236844f017a02dc00482ab0002016437b811f1a9e01dc14d912b02f2029c69780e501de1d3468a882d02821d74093823d05ee36aa15ec35523a907c62678bc082bf0aac00980010df61bdc0af81699a96380403e915302f20084077816908da1c8a0afc0090556004c00086fb0dee07c40af82739aa6077e03e915302f20084077816983be03120afc00903e2004c00086fb0dee0fdc0af835f1a9e01f48a9817911c603bc0ef415f8026057c03e8d5a82bf1bdc00481f1102a432403283f70dea0aac3348169053601dc009800100b20d4c062806702be0384053874910761f5c719866f0012004c04f840f215639242dc8d7c83e3004c237806708da113c05e80b702d20a6c03b800100b21bdc053874d105a1d740f8823d07ee354c0b0912b02f234cc07280ef04db133c5e08d18847b004c00080590dee353c89581791a5e00b407280ef1a2a050409382f311ad07c60b480770536004c2378067089e0164053874b107a1c7c2368469016e190403b8013013e000402c86f71a9e36ac70d81790406104c07280ef002a00e468a41df81be03840d141d38026351403e846d07ee047a035c01300021bdc6a58dbf00fa01aa0b4c2ab1476373a08fc01300021bdc6a7806b1b85029600980010dee35446e2806ba32605e2033c1b5037234dc8958d568027004c06980d51bba019c00980d106b9019e00980d50192034c03586f71bba380446a833714ca004c03586f700ce2592009c01302d1028602c8bbc80d3376c22d8de08027004c03480a1023e32ec22780a500d601d437b8ddd0c1236bc12e888114ca09a4547411f82d2047c050844f00d2004c03580010dee1aa434e8e010c120cdc6d781d31c3e4324715845b182246d417b83231761074e050806908b2117c71584111c71073e11e81de823f047c0b441af8dee0b220b4c0a100d21bdc71f846108ba059e0f88e1e823f0284009811f1b7e0dd4392840b08b6105c6e5411f889e1602050c01300d6073c05081671c9e002c0ad811f0726016437b86a50d3a1bd45328a95151e191c13486270c762a348d590c90c49059e05081cf00d2004c00086f5056e0de408f829102ce0bcc03a8daf062a1824699836102c203ac0d782bc82cf073c08f829100021bd405082b706f20bcc1bb837b00d201d402c825d225a1e243c087f310761d443cb80a7059606cc33781610cd1047e0508069197502860348e010142047c034801300d60cdc37a86f7183e306c37c867f04e638fa050c0a1222601a46e3411f80d2106403a8059039e004c0509113006e029c3a5883d0f221dac5ee8e0100d2004c03580750dee0cdc469816902ce003c074817b04da0a0413e8d1919ee3654304804f0162024a050c0690832073c03a8059070211d405387490e961d3441d883d105a1e5c3b5878508ae047c700806b00d211d437b83371836472c05091171b710286034841900ea01ac19b816901ca1bdc46886f5183e000402c825d225a467417981d3026a028208fc0691b5e01a420c807500b20e0423a81cf002601ac12e811e83a71bdc323863f18360d44165411f8dee1bd437c8dc70cfe38fc08f86052366074a08fc07f023d115e0348381002601ac34e86a507aa189437b86f50df236bc33f8e3f0c0e1eb46484419836238021c0c419039e01a403586f71b5e0e04700441980d2371c206c07f2145073e03480131bb901a6009806b00021bdc354869d039e113c229845708a2057c62186c50f720ccc03490c9232e37fc6d68419082d01a622b845308a2310c03586f71b5637f470d825d0eda01a42064419864634c419b82f717610e0612e806886671bdc8ba41cf802601ac37b86f9039e19fc199800b1c9e0e043388a9107270974420438187ee004c0e783330016393c61f815b0df219fc03a8159000201646d18381014e06cc8c091971bc10e0600080590dea1d2c3a6883d105a1f1c3c283811b7601fc157827b06f21f240fe82f304b6090a1c0c6f72192376c03580750c4e106423c8c968667004c37c81cf0cfe0fdc03580750002016437b86f50702161c1c99113047e162c0d880a70e9a20b43ae83330ce211c460e8583066e1e842d84333839e0e4c889823f00ea016403583f700261be433f83810b1606c4053874b107a1f1c3c8876b02b21bdc19943938b0e0e0400986f9039e19fc1fb806b00021bdc37a84630ca206c40d788cf072519460e784750702004c37c867f07ee01ac03a80590ca2393c6d3858b0f36097403f8605023f45b408f4651839e11d403a8059014e1d34416875d0e9220ec3cb838100261be433f83f700d61bdc37a86510ce211c464d8c1d06a20b2c12e8c271b6519460e7847500d60fdc00986f90cfe0e0423180650b0e36e420083fd1c8e38641cd83e5098e13941238d3c8b0f0e0400986f9039e19fc1fb806b0b0e444c11f858b036219422c5c6f71c9e37f46df86712192162a328c07500b2029c3a5883d0f8e1e443b5911300261be40e7867f07ee01ac0ac86f70ca611ac2c186510665194e37b8e291b8619c419b8c1c8b0f0e0400986f9039e19fc1fb806b08c611ac1c986f700d60fdc0e780130df219fc1c08463219211d406180b70b0e393c6ff8671192e189c4af458780d60fdc0e780130df219fc231846b018602dc13b807500b2029c3a5883d0f8e1e443b580130df2))) (q (q (ReplayFast.packedGroup 6 0xe061f38dd8825f05a437b86f5000201a42d884c7023e0d5c208807d22560dd40bc80ef08320ac4072864f00b218141c0825d082e467403b82030f122fcc3f9873d0ec20af469882f7025d0af608f845105790e0608f8de480d336dc08f816906ae104403e912b00020dd437b8179004203bc20c82b101ca00bc327806904ba105c21283e7082634c41c08d16884b34bc1c08d148827080c03b80590c0a2fcc8ce845b0f1234dc68d87f305ee05044514069823e376c6ec92011a5201a403c91d50826131c1f644198dea1be486244179a1a0e0469344139b7601a41018bf28823193c00980010dee1bd46a38d511a9e350c069825d082216c427484df1a3e35540da82f702922972208c0130b02351410180791a8e097406980590dea019c6ab89e717e630321abc169023e18240b483d506a644ac1be811f06ea1bdc03e800102f203bc327835705620d746ed83939b5a34c468b825d07030bdc0a08a5c86fb004c00086f70d3a1bd435381b50356019c69085b10b5a171c278437580020344069918f14b50d761ca845900f2193c37b807d000205e407780e52256016405387490e961d3441d883d105a1cd438f875d0f0a09dc1ae83619a4a342c8e78bc086bb1bdc03e800102f203bc072912b00b2080c00a80391a1e340412e82f7225909de37b807d000205e4077912b1b76343469382771b410d5e1ea86a50d3a1bd45dd435380260fdc6a94169823e004c00080590dee02dc05e80c3089e11bc236800900ce05a48958179005a0394077827b006e19046ec8e1b1a5e345403c8141014e1d243a6883b105a1cd43ae8143024e29846d54037a44200dc6dd42bd801236bc6998d191bba09de0a0814282d3004c0afc46d0257354c1fb8d4e823f004c04f86f702be047c727812b0c4e37fc8648d048257047c03582a51b7d047e0af80010df61bdc37c811f0256444c15381df02ce02042128429188e238a095c11f0026000437b81690256020486484291a9e00bc0bc412b82d2057c23a811f0026027c00080590dee1aa434e86f504ee01f4895817903be0c8c010802f01ca03bc15282bd0b62131c16483570c4e36b470d8d311a2e080c17b814106a604aa1abd12b1b8a349c0da80c88593016469e8dd11b7238a40da82f704060b241a9c75f10361e1c125860507cd0af6152912b0026027c37a806702ea032439281af1b5a34c438282f7177209a456840c98dee01f4000817901de03948958013013e016403c845d0c4e36846868d2702820bdc093875f10361d3c05380d1019235940c78cea82eb004c03386f700fa00040bc80ef01ca44ac02c8dd11c960b2403b91fd0ebe206c3a78175014d09de163816682d3047c00980010dee09dc08f86f70dea00040b485b1098e16b41ea815f08ea004c04f869d0d4e0af489581df09e20a942e3800906a60fdc0d286271b8d0d4e0008cbf2256004c04f80591a7a37446dc8d7f05ee47ea15ec3d50ea6004c02c8d5d1a8635440b38607072a47d41ef8d410f7a07fc12d87f30f1209120b4c11f0026000437b816904ef0204214802f073a441c3d841698d3a057c35283d50c4a11d408f8013013e000435486f50d4e1d4c1fb82bd2256077c19184f5054a058403b82770c4e46f47178d310e0a05a213bc6f700fa00040bc80e52256004c0338d3d001a36e417b91d502eb0344064817483bf1bec37b81de82cf004c5d7411f82be004c04f86f7023e09240338277222629cc1a9837d1b8e189c0b34353817a444c15e912b0dee02dc0008179005a0394124844f11ae0bcc0048e391a66371c267807723a90b2e6938b031ac90af60098d5284ef004c08f824900ce030c05b815f00021bdc23a82771aa644ac0bc802d01ca03bc13d91c90012073a124c0c3016e004c04f80010dee09242338d531c5605e4313802d04f6371a13bc69d02be1a941ea8625023e004c37a86a71c7e354c6d78e390c0e44ac3828d3309ea05a62678c8282c31a7435283d50c4a372c0b48160823f113c05e80b702be004c00080590dee03541fb811f00ce0af48898a7304ee44ac0bc802d01ca03bc165840b21921c946978d1500ee050405388d70e9a0bcc5d542cba226004c04f8dcf1c9e189c71942bd80260fdc08f806702be11d415e411f818602f405b8013013e000438d8bfb08ce047c3138e1a857b035422780c3016e000402c86f704ee44ac0bc802d01ca03bc13d81cf081643243928dab1a5e345403b82f7028229da0e7c44f0026027c02c82bd00ee029c3a6882d0eba0b243138dad1a62073c68b42c980b234f468e81cf1b710af622780c3016e01640528da11a4e01e417b80a7230a465213bc0c3016e004c04f86f71a9e35748648277226509ce0da8d3d1a6208f63138d26839f0bdc89241759afe063c67f41699ba2181c6d041618dea37446d08d270e0a0bdc5f4415f8026000437d86f7055605a4155801300021bec37b816104e605840af8013047a0fdc0e786f5055619a4009800100c60d7c47190e11a9e03840ba41cf8dea0aac0b0866902be004c00086a90d3a205403290e1039e0c8c8958d5a847b1bec37b86f900fa01ec0408ce308921e746a8416182be002400980010dee1a7437a86a7016e113c234846f08da019c11e83f71aa60584715912b02f201e469984f501ca133c63c8c0b06ae0af211ec01308de) (ReplayFast.packedGroup 6 0x1f40bc802d2322047c01b8013013e016437a812f1c9e05a4230845d1272192431e864d0e4a09745378269235504be08f844f001a00dc3dc411f80ce003403582af023e01dc03c8dc4823f004c04f8037001a019c03582af056e05a47278059014e1d2441d873504ee189c46e8dac80d71bdc03e800102f20394016915302f644ac00680590dea0ddc1bc91bf04f60dec1798cbf059601dc05387490e9a20ec41687750eba07640938d2080cf00dc0098d471aa2350c03384511aa5019e12e80131aa201e4006800100b21bd405382390e9a059c6a2882d056e1e148dc8378806f003400980010d521a7437a82a906ee0de41c191c7063d0036009800100b21bdc08f800d1a96477403e912b02f20dd4016802f01ca03bc01b8dff219210a46fe80c3089e11a4233806b04f608fc7028077036e053c0534037802600348ee8d4b0dee01f4000817901de344c0a080e5004200b408f8375013e01e40338da7222636fc01b86271c9e0ad40978161036e38140bac46f0c11058602c8069014d04be227845906be37f2034c0590e9a20b43ae8a61024d019e03c8013001a47746a586f700fa00040bc80ef1a2605048a9817b023e0dd48b48dd502861cdc41e874100ce06a46b68e01031e33c4217808880cf047c0068dd5002647746a586f700fa00040bc80ef1a2605041ba81430e6a20ec3ac8749052601e407280590dea029c094844f08b6131c2d88e04801b047c00980010dee1bd400690c900d2444c01b80c900ce1bdc86480810816004c00080590d3a1bd437c86a7025e310c1998d4f0e4a034c895817900ee00bc2148427089e119c21580a71c3e19fc0d784f50e9219c423887051076321c3eb8569090504be37b808100020164097835302f20dd401780e501de10a42278467029e029c03b80731a4e372c675818f0f75053e02c874d105a1d741fb8d3304da38e2097d12b06a50326234860880d31bdc00690c90026000437a806900cf019c23385b115520df41ce912b09c20ae46a74069823e193c37b800d219202042058013000201a41998d4f1b56034c895817904ba03bc2124069801a00f437b90c901020004354869d0dea1a9c1a9912b02f20c8c017842907ee119c6998daf1c7e38e427a82f70e0a133c5eb403d8dee4324009800108d22aa4017839d220e35341f98d4e801b004c04f8069007a444c0b3912b04e601a401e911302ce1bdc03e800102f203bc072802f005a047c1ba912b14e6003402c812f1c3634c468b8dc5028201dc06480a7089e1b1471540c980c601643a6882d0eba04a409384c705e60322097c069007a444c0b386f700fa00040bc80ef01ca00bc016811f06ea44ac539800d00b201e40a7812f014d053e009809f222608f403180590e9a20b43ae8e4f0c4e370c686919502820bcc09484c70193093c06183e4807b0034034811f0026000437d86f70dea1be423a803d00fa44ac0bc80ef019206d40d580671a5234f46978d311a4211ac2d8818f09be19fc699844919c234d4338842f029e25e2064c11f00d2003423a803d0dee01f4000817901de0dd489580c907260cca064c06908ea047c006803d00fa44ac1ba86f7000205e401680e501de073c8b980c8825f117439c40c98dee01f4000817901de0394017802122560324164403d802600046ae81671a8e35446a78d4300f2117401e81b500ce465c68f403d84ba034c03f801300b2029c3a4874d0e9e20ec416881b0e6a1e143f8803d1a3e0bdc8b68242807b0974069807f002600048cb8d570e0a00f40168278807b019403f801300b204bc6cf806f1a8200d401e820d00660e6c6a6412f802600048cb8d5700ca04dc26384e50b12146c6aa400d80d2047c009809f02c2444c0b3912b06ea09cc0b38a7307aa1d4c00681a50dee01f4000817901ca44ac53983d50026027c02c869d0dea1a9c03c823d014e1d34416875d025e16c42d684c709e2171c65f8128801b059c37b807d000205e407780e522560f543a98013013e01640ba8079014e1d34416875d047a07c4313800d178234720f8c0591a1a07c46e5423d847a34f20bac0591b8a34c468b8e2f00ee050426787be82d3376c6dd86271bcd05861ea8069023e004c23a816922560584033812f06f9058608f806908ea05a41ba83d50ea605841fb81a51c7e36bc03c8c19019105860348475023e05a403e912b06ea1bdc0008179005a039407781cf07aa1d4c02c8175014e1d34416875d06c201a408f847502d244ac354869d064645cc0b041758d4e1a741ea84f50d4a189403c8e351a6238bc8de84cf11e905860b4807d22560dd437b800102f200b407280ef039e0f543a9805906ba05840ba8ddb00ee080c8de8746839f030c13d81ce82d30f5434e86a50c4a1d4c00986f50df235740b38d471aa2350c30381690cfe354c21d867106b232d20b4c60700f2004c6a3825d01a61bd460c8d570e0a2a9a097c3f7049101a608f81690c120d5c0b4811f0026000437b86f5082244ac03481b50372019c1be85b109be34d42008c1080d3047c0b48357082201f4895800106ea1bdc0bc80ef08320ac4072864f00b21bd403485b1098e04bc6d08d251a1636b403b814102521d643af883b10361cd43a782bd014d04be0b486f70002047c1ab841100fa44ac1ba8179004203bc017864f025e0e0412e83e70849)) (q (ReplayFast.packedGroup 6 0x1d0a2c0c87b03b515fe235817488e30a14238454f879e18cc858454d879a00c411a4015a17a00522a5c39b0795152601883cc88c7118c38145478d661c0a0eec77503b913062608370898b157c38144c388da16aa260c2b704ed12fe179832689071b5c13b447587360f3a238c0410402021c610826e8333066438143a187420e7c35844638096110404b445d8dae164413b4457823611462b0819e88770334020828b08750c8624483b109510c6618c86a30641113e3c9921106b510ee039917880e301cc038400d80e6003220ac0771aed091e14f824680d706a4035416383522efa000c001214d01be02c806e80eb01d40b1424380ba090a045c073011509be03b826e82cb01d40b2408780e6021a1efc05f07bd092e02e824a848b0174122412980b604a2096c05b025901e603c8414811301cc044441b80f2106a214c8351055109e41a880e884b20d43f24423906a1f0220cc8350f15105e41a8806882720fc3e74411905a1d5a1f6c83b11890fae3da876887d320043ff43e790021f9a1f2c8010fbd0e4e40087d4870320043e2437d904a20621bbc82510210dd641287d286c320943e1435f904a202218ac84306290d76421881286b3210c40643578f661fd21a9c81b0ef50b2e41e82ca866720f43bf431590521a4200ac72700290b2e38f8014852f017414b42c98dea440a15ec07f21b9026e03d809a812f01ec04b42b98d6a17f2127c063049d0abe0408422851f0204213425780c6095a129c06304a50946031825084ab018c12a427580fe09d213dc6f50e3109e637a871484ef1bd438942738dea1c5a136c6b7098109ae37b854884cf1bdc2a542498dee153211fc6f70a8d08f603283e6826b018409a413b80c204ea09ec0610279025603d8094812701ec049409980f6026209cc061027104de030813684671ad42fd420d8d6a180a0f8c6b50bfd077e35a860083b31adc26241d38d6e12fa0e7c6b7098506be35986ee835b1acc37841ab80fa42520b9c07d02e505c603e817082ef01f40bb41a58dee153a0c7c06507d105e603283ea82eb01941f241698d9e1bb20b3c3a3216d05860008cd882bf000466b415b800233420a7c0011989050e0008cbc825f000465c412b8ef20762093c1bd023f018489840c981a6050a053c233014b18cc38140a3a2e21e42050c06507d9027e2b98af6813b1ecc3e540718526033489682810afd01ae073813f024d01a60008cce80cf08a485040378002332a009c05d1b0d00368d4808a80170004664400999ba000637a8001001a002400982b306ee0de41bd82f3062a002c01b915914ce01a423381de806f002c009806b0019002e006801300021bd41598379060e0ddc889803700ce0e440c7800b224243ec38e400b80260034033800b000200dc03e82b300c6454c37a837706f20c1c1c881e9018a11bc18a80091a5206dc6f04067806e003400980010dea0acc1bc831505e60ddc1bd911322b2077c04e806908de393a01bc00d0026000437a82b306f20c54889800914ce1e3c0b3915902e9004e00680010dee1bd401b8081002644ac0bc802f0852030c233837706f246fc1bd82f300d1004e00986f7006e43240954037801a000437b806700fa05e401691910dee019c03e800102f2006c016912b006e0034009809f00e2393c0b4809d031e4484117871c813b0024009809f112e189c49b4071801a000489580370dea0adc1bb8379237e0dec179806908de1ee2034c6f700fa00040bc80e522a605ec895800900d22c0c0db8d7880d334840d68d3680cf00dc00680131a86351c11c801300120274051800d00021bd40b38d45056e0ddc1bc837b05e60284337815f0cd100f62378814801300340338009007a01a4035c0c9001501a60068067001200f400086f505660de418a82f306ee0dec88980810dee4564035915302f201a40ef817b01ca11a4165829d1c9d01ae000800d001201c401ec0670102000437b8037007a05e401784290186113c234815b00d500f603380370dee4324006801300b2350c6a78d4704ba0a4c01e8e4f08c2181c11c8b0880cf0024006806700021bd41598379062a0c1c1bb911300c60294053807d22a6047c005839103d203146f2829103a632ea08fc6f7014e01f4000817901ca454c0bd800d0dea0de4179837706f6004c04f9159197e0b2c13582671281029e00680010dea0ddc009809f02ce3514148826b04ce351c8ac80a70cd2227c4df40a79aa634fc68f86fb0d3a1a9c237846d1aae13d42e7921b1a9d0296006806700021bd41598379060e0ddc03180590dee047c03e915302f228540728069072207a4062844f025e029c03b8079014904be00680010dea0acc1bc830705e601643a6882d0eba04bc6888126825f003400086f505660de4183801323b101a637b807d000205e4072802d22a605ec00686f505660de418a82f306ee0dec889806300b245640ef8cbf059602c4227807722aa029c0348d20823f0034033800100e31bd41598379060e004c6a44067801a1aa434e806700e244ac1ba8cc122f60e0c18f407181a603440068013164e34fa033c00d00021bdc354869d0dea019c147837706f20dec179811f00fa44ac8a98179237e0c7c0bd802d01ca0e0c13d80710595047e00680010dea0a3c1bb80131a860a4c8e68d4680cf003400086f700ce) (q (ReplayFast.packedGroup 6 0x2e42d78523142a2982546c9e7017202ac0308a8f0a46410c54681f9064a3e2c50a8984951b279c76f8a9115192a3e54789e6952305147e04a8f8042005c08d8ee7151a05047b04a8d80c23e4253cc0611cee0bdc7614a779122075c4454a7380ca40ea4f3c9ef13ce214a537c2591d61230e46581d71185299e0a2814b1e2d299647781d711bd21e603280630caa188a42dc98100c221e4192885b14c2148c4c28f8c94c322144298021002e223408d81071eb929764b483ce94b7041c7354889864a22244298021002e05140a0898505ee148c08d8f2f070a3d3242dc98110f20c9450a86cd00c6005c011885b13ce08d44b48fff048221aa43cc879017602ac0318ee11ffe09741689022942b01b4770487991160d04442487390e621e2504c5570e0527be00b8023045d279e0318ee11ffe096c7f049bf90d60f74430498590a6223c092888893031b340d7496d84b63b824b4c06500c625962ed862092bf0194759825b1fad131631884c4927343b449bc6cd070606ba491c6ab0d5e08723b8c0fb01e206722a0c55703451056236823c80eb1b6413c400f8a824412002c215049d000e19b8281000a01d4001800f0f7100163b8876f0f2a1d1420a8005010d1ee614887b891f70eac358424b8532092a47cc19302391c762aa841f0e3923de0cf871f11eb03bc88248e58b2214842e548dd83ca22f2458c8b111ba248c0838a0891bb040c0848980916325544ec810516d921e6428885f02122162439c8b110e6041c43c48b1820a040c45848d7906220142f448d58caa234e36a827691a3124c467c6df0d61231634682f091830edc45fc5d70bd122f62ae85ce916f1b641b38272916b126c11f878109e922ce1d985e8915f08a417887a50f4e0d7c1f285eb0d1612aa456c7011153067c0ce8049012d0e4e2f484310726202a3bfc5d70efe18a2451c5d710060d74314489f8c721764314489b809a026a44bc4171041221e1208ff2905b0404178482b905a20ac44f454f810201ec01580190a9e1112440c10510310b2636a82c890f7089c2f8487788f219ca43ac6cf035d2116014824e90870ba4358482d867a20b2420c63704f520fe1f284a8907b01ec013801900fa046c0d0483b8c5e1c0a41ac5630891201e2a888068fe31fc4194482d8676226a400c07b00fa2002415c347115920a62ac85210ebd209611388138bae17aa403c08100fa163c13348018aba07b40cf47f1900202d4040807b003201fc01486b3049e1fc422b8389070a07b40048807104a22b4443822f1136204c11388b7117a09a441487030ac6155c45788b3081e3c141459008905322d403f86330c5e22bc45f847d057e402a409c07f102620a419b8fc51d2209747e848299f963db417b8fc2904b0cec1a3889e903b103c29d48118a2243c2403c80711812026040807d0aa620423f8c7f1101221da3f8c33f0fe1206e36590ee9033121c27f84aa902b103c316445780f6009c00c807d08ae066a409c07b00fe01f477a8f9705023e62408c4950491203e380819e901b0064014822e90130cec43a453d8ada14f2403c33b1151200601380b302691ffe36881ac8feb061c0be8ef88fe702d405482d48fe30d2445647e7855a084c128441b854e106a3f2c04d012d1f7e54083b314f1086e10c821b0d61116603b829123bd106e105825084e311641ca83df04e2106a3ebc5c70b5d1f56070838905a11f4e1578a690b7715543c545b78b6e16ec76f47cf8ab610e438147cb81c21f260e080c48f8f11b40bc47c1a26e20ba3dfc0610f7d0cae3e0832a8f8b19d43e1c72f106d1f0636881bf03f2149419381ac8f7f019427647bd88da09da3dcc2810f711eee027811a8f73021c610814c86e30aa41b847b581f644123d9c05b0f7d1ec636e86b081470a4416280a3029904f60e180f502791ebe26f87ad88d605e23c0c4650f0104b60d4915702590b6e06f809685a70b6c05782d28f430aa41bc479d96860d1c574473f869a1cfa3cdc9f3068a2fba3cbc5d50bd51e4e24384f909551e462ac81d28f1f1b4c0d7478b893609aa08ec0ef02e1046608e801b02311c2631d87088f131a743814785892a074a3c0c3a304791dfe2f4877b882e205a1e9c62f0d050f261e4801f07a51dde35287028eeb15b42df476d8aa61254136476b8fb620142f4868b09511da635a87028ec312540e7439f8d560ae41198053073e0f2a3afc49304d91d761e081de8eb307b41c647578ff216f23a9c0ad02e11d462ef80328e9f044c0e7474d8bbe1774019474b892a08fa0f5c65d018907960f581e501891d2615b86668e8f0dd43f747419066205a39fc1d107191cf62eb862c8e7301ec06e80c48e4f158c86c80c500f6067a392c55504911c8e1cd817483f70d3c534839d03f51c7e2ae81a28e3b166424d823e8e37070c07a81708e3302c405786688e2f1b5c13c4715838604d2389c5c90e051bc62f286b08ddf157c362c6b70e051a4603d81a08cdf158438146538b22172a328c3a7074a1ac2327c55b088519361d083ca8c93124c0e9442988521fb429d46418cb609da31ec2a901c20e1c16846099602090a301c2ab04f1180639a845507d917fe36b859104e517f615582d08bf718c438145ab80a60f2a2c5c137005e05d22c4c1db0112161e8dd8776862f0e841e74313862e0c4c35845838822) (ReplayFast.packedGroup 6 0xff470645b78732159c3df806500c23a0c76985b71ce21324477420790b2242410386229213081c42c890780ca0e62431c1b516dd216610380650f333b5c2f6cee507ea3b82239c7c123c90f6e2ad83ca86670ccc3cc400d852607fc145800d01160f6c3a18b0104890bd601280170d6e1ad41e7420788e60bd42f682071dbe0fbc1508ecc840f0bd410384730bda171442c83ef10c63b3c25e82f890c7002401080170d8a046a42cc4731dc117b6475847389ee081c17a806500c601842f683fd07e62a44290852720e63fec7c285c71f6a03440a281a910de218435f86e3106220bc3d190970fc611cc269848f10c6163c438870b053e2dbc12d82f110b117b617a8a91097a41a403283f720c50be60128017079e18cc1e542a1897a2a42103c5ed05ea0be410382a1007a2fd4482cecf07de3b82103c2f9040e188e1fb8622840f081c77248fd87ee419a466c8cd1da50be617c88eb80ca3b5a466d06107fa41c2103c5ed007a081a448c2f720a90e6683a840120f10be62f682a085eb233473583f71eb90a86432806d1121081e432851f11fd081610382050629004630382a1234646841ef801107320e5c8ea82f905ea1b8c474c315105d239e73483f51ccd17b62d985ec91c31ba443748df8bb60ae246bc6ab0d3e13c2461ca6f1d4517b62f688c291930e0441c48c3835a3b82311c3f9210917b60d685ed0c3f019483a45ed835a0fcc83483f9007a17b45fa81ad210917b60d68f5c848f188c34f861e83f302e405581f8835b00f403281ad048e3acc2008889207217b45fa8f4690e7131c29445ed835a01941238eb300c23ddc0a08401207200f42f68530828f061c0a3486988821c0a3ffc7ff1f26060c77d47ff830e05f477b4247848e230c20081ad007a0194298907888e71a3c34484d2848f230c1fe8401035a11cc23b848108fe00f40328061098e21a446b824711d62fd47bf81451f5d091e3ff803d017202ac032806300c2009400b81f303f206340cb838511be232435b870310e60f347bf8ff7209e091c7d048df8d6a1c0c319862f11d1235e43488c3035a019403088d702823e2246bc1ad119b01947aa48738c6221cc48789050bae235c37448c980ca009400b8533079e4182434c8c30bdb0ff420081ad08ee11fc01e806510de21743748831106e20bc4028377212e17b4434907920c60f0429945ed90da17b443588c90c6e195443888538d761c1a2f6c6bd0baa183c2f6825b10a5232603280630db618942e985e8918701940d68ed68e5b1cb41ef41ad807a11fc461890f07ea1ba441c83e907de0fdc77288951d9e2fd40d68e6a91870fdc1fa803d1dca14cc1fa83f71dca0fbc76784b91172336c3ff87029173009400b86310c5e0f3243cc6d510f1223e27986e8911702e401090a502e5213e2a98702825b015c17b829f109e04b23ffc0bd01721bd437b85ad02c1160e2768e611ca205fc72f44ed89da39540c18e7a89db061c0be8e52835b22e409f85be828f02242c1810e807b1ffc0d68147007a13b429180b9015607e401080170236223c7458895027e39aa276c0b90ffe02ac01e81f9028e02f4032806300c2298427685af111e3a2c5328895024a230c44586210c461ab43888322912b018473c488f80ca01841fb8f89028a3ee2445c0b9015607e4032888b1192223c44a8a7707ba3ee2464c0b9015607e40368e8b03ae299447e80651191222e032888b11be238403688c987ba3b5a439c6311211215e05d80ab05a11ffe3ff803d90b2214c43281470d6601940318021002e22e44468a6108ee1a0c33d885d13de00f442b8703044a157c2b1811b10e63ce2463c62f0465229e2ea85e8911b219445c84770c622172444c3f707fa40ba3ffc7ff110b1b4c19281ae8fff06b40a380610042005c4f3888907ee39e43ff8885130a148c08d8a5b11191ffe030888907ee39e41f78ecf00c63a8c3758025002e008c3ff8969046a0f3c74b84bd04b239ac758813f07123a2a3ffc88900c60fdc7518021002e1ffc453847708fe233412083dd1192148c08d8a5b118d23360308e7900c63a8c48388cd11ce18c417b868307063b12444c0651dae0194031806100da3ff44448f8894c30194479907a93cf051c0d784ed14e623ce1fb8ee690b7041c25741ad90b6051c0d680651dc60fdc83b48eb80ca01841fb8f87028a3eda45cc86508fe21b242dc85b0da223aa453c8a7048222e2465c25904b63aba42dc85b119623ae47585090a3623ba475c8650a022182465c06500c2124c278485b90b62194286885e90b7145428d88ea8fff232c12088fc89db02f405c86d113cd051e0a3885b035b06b4265c6d10dd906b605e80b90b5e052636686ec828f216c84180611f16216c0a381ad0292140443241ad80ca01847718e7709963b520a3c06110b6019427681ad11de1ffc4798ee3028e237c43080b90156075c0fc8e88828f018473b832510c223240a38a79070a3a22479c85b00c20194276886100da223a3ffc06100ca13b403190011d423dcc0a48860835b216c3ff806100ca13b4031904720763dec7f884cb035a1b3c36988f31192090444747ff817a02e40d687ff13cf1b342d7485b90b6279c5308a8c95ef04fc7364aad955a05140a58f14955b3c8c0a08f64954f39cc09f8e669523008400b811a951f05147c64a61817a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12fc27b820701ce01ac012801710de00441e7852f0a66217c05386e7106220dc41787db06c201cc438806f12d221ac1ec84090072015c0db81b508e5015e263805702521d6c165806500c601847ff8fbd040a171c24284f480df004425f82f50a660be41ed8788802321bc000800d097e13dc037886511c215c441c400180ee081c09f84bf09ee0004470883907d220dc1b085b30a6612cc29884c7035200341d6806b00ca018c03085bd0ace117c27a86df0dae10240088ffe800301dc2d98207027e074417a84bf03b601ac0328061004a005c375803d0ace000426788610a4613d41e582f90936222c38183530192132203bc207027e12fc0ed806b004a005c43280770dd614942938a5d137d01de103813f10ca06a41d684bf09ee039c0358025002e21bc03783cf0a5e217c26381290ec60d5c05380770dce117c2da8584814f1ae435e896910d501de25f8207027e21bc037852f098e217c42581a9001a0eb427b80e700d61b9c4188837105e1f6c1b0909700e621c4385870708c20a8c3d980d1081101ce03280610dae164427a8485095101be00684bf09ee01ac103810100ca018c4148463137e133c26882470c6e1b8c41b882f0e5e425c383887110f219cc43640238e661c1a006c2f5040e003409f81ad10ca0f6c011885d08f221b445c890e8047081c006813f035a21941ed80d9035201ac1fb82f50856008c72e8441121d008e01f8588801b01ac1fb800d00463a2c05c80ab002e07cc03780971cb901be00482f50ac61c0c2208e5c8047003403583f705ea12fc09180090046397406a844103da01ba011c06b07ee39740558017012d003603583f7097e081c07381db007e10dc05e800d1d16171c067807308a60fdc05d806300ae008c13a8ea31db63a9c4798395053201dc0db91d6801b12e417a8025002e008c091800903f20e24381888d05420f3421580a7019e0fdc03180571d463ac40068e968543033c1fb806300ae17e47518edb1d623a5c217800c82470fdc74540bd8246009405e8aa9097e01ac1508436824702f40128439055d00360ff829304b2022c00687430246182221bc2f507ee0be401280bd01061cdc5548017086e0f2a39bc2f9004a005c1e580b901561cdc858856303e63a2a39bc025002e0f2c17c84488e6b14d42d4472b834605ca389c1a901ae1eca22cc07723ad058e0a6879508b1032603583f7097e081c073871309720d4c39580c902c600f4439472b804a005c1e5842b00721d6c8dd88ed1e211c4e03583f70c030fcc83445b5891216d22f6c4a50d6115c61f485c289930404276819b10a112fe2f6806a83b7076c75d4437886e1c0a231c82910c10d4e0128017087e24120edc06b07ee4112087c4cf10c103260db84cf025101ae032903d00d6241c475406b840e23ac064806a81ab02e4055801703e602542e488688193043c39d81411096076c1c281f90b8e0504032806300ae3ff483a902120f60a4c06a80c9036e18020edc73b00ca018c7fe90752042415c14980d504ba218a087c06503b6043c17a885883b70e2403281db05af418c1fe907483b702ec05588b905ad043e0328399071207e42e4890880df1c4c0fc406b80d601947dc406b80ca018447f806b00de06a47c4406f91d6081c0a580d100720194031806103b63fec7c2901f01ce032412e82930e6a01bc45085b302c61324838884d021d076e4758207029603440328063035a076c3bc872b06a603247fe435380ca4082035c8ff11d60344103803900ca056c08080ab00c601841a98571035a01ac6f58fed1eee23bc44481a900de157438f846312bd01ae2b881ad11d623fc103814b01a2015c39d81a90e6e0e0c0ed877914ea12fc03541ad8b6606b239bc20711d623fc3aa873b01ce1cdc1bd88568eab01940318ffc8e7701940308f888e6f019458182f720ad15c647f88eb040e01940318061206e3fec7c280e710ae0dec1c1889116050d4e47f88eb040e052c428410f8352039c0a580d10072015c39a87370e7622841f6875506a6058c08781db098e129c2d98571007a14a247fc20702f6061c03288ff1e1d241625c83ca91ff02ac00b809291df23ac103814b00ca40dc43281ad8b7206b2476c18711d901de03b8203059523b6065808887b7009400b855907b5239e2ad85fa8b13061c2c44147807e032c0a346a784661aac0e744c989921404283803d11fd187e2af8493039d081e103861f0d3b01944828ed6828707442b385ce80430fbc73940018ace02f405c806500c2009401086a70d3a1bdc0a18aa9220e13d4267800111d91cc63e186728b033a6c74c83ef1d3901be0a2858100dd187e47383fd0e62187a045c28b0115239e398820700ca418a464c62f1047176c119412d906e1ba2008c05701a20514425886f025a0044438473187ee0fcc1039068854312e43984207840e008400b88231eba0a841fb8e6a854301947aa82a1040d1efe46484028e630bd438145b78d7e1b9a2dac7310951081e2da820700ca239c3df88ef0bda16da477c0b90156065c0f947bf8042005c2ae8559022d16d610389850bda01942b387bf00c23b447698e710b6a13242e588ee930b188c483401180224432487c0090e052426032815b0e05239e03288e712123d4c2008f5092130fe41fb8f5a91cf01944738e648bdb188c2f648599c3a) (ReplayFast.packedGroup 6 0x25ea61ec2b5000930ee1198053045d16be05885ae85eb176c17a4c398e2e16a413d40f981f204e261ac6d504f11d5e3ab853a98670afc33a449d893a1ac2617c47d03f30afc0fc4c2d8c762d1a379c1af0de61b44295482787d2209a0a4c52b029130a65fc804d0341309e88483ca984b119c1574c218762433a60fcb3d0f8643f260ec83706ee183260dc63704ed306615a824e982f176c0f84c1185be0bf2606c62f11bd302e317820c97f71224207850d076211dc254843106ea1f723a3c74708612fe60ce81a101ba025a5fbc48921352fd623e8bf38c7619ca5f7c01d00620f2a3d8c6b50bb61ec229ec4890a79277628a8bc090e321c44ee46658ac618cc048866497d711fc59e4bdd857e2d1a5ebc51918692e8635e8ba097232f5c5c8850d16e52f5e28c851316d52f064cf850d131101865e0850d0a3226240308c5e97832f5c2898bc097af31742838c66978313ec63e4bbf88ee2e1a5dec46708d223ba4b8c97115692c8e36086bf16452dde5bb8b890ad22e0a5bbc5730ada2dda398c4790e612eee29881d297632ec44a9850b16f12ee6562834316a52ec628e850312a10a9615280df05a92ebe23790ac9757147c283898e974b02c42d4469180fa1a425cec0c301620b5241dc6b510752e3631d8852970f15a43ab908c96df1cc487a4b5583d20e3a5a6c6a109661bb25a3c7c523c92cf631f8672964f188430e8b1988da05d258bc57b0e0d2c2685c822e960718cc8524b01884a1fb257fc6bb0d822faa54bc6310a8d2a461158229146919f6153867c93bb27745aa4a8d8dba178c3584a81845608a451f495f92be2b0253cc6db0a6129ce35586a114e529de0c981ce94eb11dc2de4a73849a1892537c22714b1299636d86b094c3089454b4a5d8aa6125452dc053009e073a505c62f0cf5280e3178847051d27ee11589be9183230441fc83f101527de2438c7693e708ac1148a2c91d30d2447449f18ac643fa446c88d0dc527be08384aa90e30d0443849e7844e42824eec343158d275e5688aff024a25324e9c0dd0125273e082895c938b11a433d49bf844a2a024dac13509e926161148a4092e30d0c5a249698ae61c1a4afc34b13b50d661ac882e9237175435e90a092130b7c36483148ea3083415c83c50ea1241e1138a4a920b45ac34148ffa3ee1a0a3cac3e907ce0f9436184870ae61e5247dcb19068e2e8a47bc7e107d6055a477c6cd04ed23b635e86e491d718dc33f43a9875223ea474c3471389238623480c491a30f2c0ef479784521e5a45cc6d904e522861d18465055d2256244805691231bd436b86b0911b20c43f5908c91171b6c312474f8abe0f0c3a7488988fe170a43cc33b17ed11860f684608eaf1fac3ab4873966e0ce45a6487186762fe2437cb3506722d2a436c34112e121ae16f82f090d3041c5c34865868230e2431c6c10dc92186017801f02352126424870690bf156c2a340578bb21af402b485d87ca202a423c3ab073a08ca102c6bd040a227a385c70b108d21660e180f502e5215e34784aa90a30d24506484d8bb61f5a425d139103e19ca40cc47f0ce50a8e2eb82a28fef096430647c18f8231c23ebc6cf0c351f0631f8c6a8f7318ec3238c6c8f670d24508479b8212041c49547998c76191c5ce47958952134c1f785bc8f17127c358477b876e1dac41847798212041c48d47638ada11ca3adc5c10eab1fa43fb4743803e08d23a0c74106760d045f7474196620ce45a3473b8c7231ba39bc7c10dcd13462b985be897f134425f473387ca20e487a47158c764432385c83323c91a760dd80c48ccb0f1422646638692282a311c77b0bd5132641886e2868b13241a2460986520e322dacb3f067e277a2c4c6cd04e5161619d89188a9f153c1a4833b13ed153e59b833f13ad141627f833b069227ca27fc9d3067e2cc2268c34913f513261a08349067627c2231cb39067e27621a2c463068a0ce44e644bf967a0cfc4ee4463939e0cfc59644618aba23da001c295000501c602e807083ef03343dc408b81c207da020c041011510de2ad854e87b71adc46843d983821f5a1ccc03f11d90e5607a8714801f071c007435788d6137c3914353869a470a195c47d0b790be60f688bc85eb06bc376861d0c360acc183846b09be1c8c0f882d78416093a165c10710310a8e11485ea8543175c459424b86ce01d2121c2a704a907de1c481f6840f082c12942058e821b9a0fcc6770f861ba20edc385065506de101824a835b1b5c24d859b09d5048e2cd878a821f1e6c19c833f140503561a4834b158d03462ac826c81931b7c36e818e817b0fdc16b40bb8dba176c30d40b98f32188c1cc400f81fa003a055c1ff053e090a053c49504d501de2f1803280e72e5c19d8c2480471aec011406f80de01cc4de8229138901ce112822713b101be4d689b5045626ba035c66301861992032c04d0125018627f85050a16319a02bc8e90dc900f62b181a28003000444a806b0002018400bc3f71f190006035801707e60fdc0009068804b157c0e7401780021a72008c6330d6a00362ad90c080030034103800102823b82000c4bf00d6004400085270a46043c01e400183b612fc00886eb000200341d684f700d601940308025002e0f3c42f8969137e1494432803d0ace13d424284a900731f6c3fc85c28023212c000800d075a)) (q (ReplayFast.packedGroup 6 0x18360a0813f1d150b86170831488b71ab4191416385760e2a06dc63f0d7a227c2ec862b167a2d1c22d860d0406036c0b141fb869e18c40fd4275843609d2472c61719fd20ee3688d3284cf1554133475d8dea20ea066c6330eb901060668040919f155c46747858aa61e12223c55911c90bd636782f4888b111c3808444998f1544663411780a2432c08b4d378bc205d269ac6cd04ee0adc2c44d338a4a1bb2698d0cb19e534be36a866104f134b602883ca9a57165c2e74d2983de34820f5c65b03d5349620f823e9a470aac3e54d2186d60da40624d1f86d209e415591c299d307bc1c74cc78b1e173a47fc8ff0cf5322e03d8081089530ee03e8081049113c63c0844289df04c42788d1509dd1e2e681878a984f17741df8232800703340014bc197820832433c5190a3e219a30ac6150d611c7e0f6871e9807125424c910497f706ec88248d18bbe234224ec6df09392e165b5895717092bde19c8ab0955b2ab47408af71cc5234631788d094071bdc5014bf196a2403478582851fa52d465a8827d05163c1a5a8ceff05023f32501cd03032d241619d8bf085a302a405a82d080170024005883a919f05bc67441978936233a009c0c30025002e1e98197001618bc48290e8832f065c1e9495d869a4262487c1c3026d17f60298232832f065c45d85610016155c61385fd015a25722fec5610aae22ec16880bf12b9065e005862f11be282c0c8cd050bf900de31782b8802702c4168400b8c5e002c2ae8d188017347c31786b5121e18bc3418037001606440cb81e302f60e241c38d0b06f622ec8fa853300260bcc501420f8d5a083c61d4a039f3e40447a48cc72055004e5a881351d6e3e7c7f790111e9240ac7bc8141002500de685803692d72774289833d0a32300a0a7c1c5220900de00588bb0f76002c45d85630aae309c0cd9105017e03040e381c3140614cc690814f006e322c4d4898b17f626620a7c96b0676256a01bc62f0cf600dc31b898d004500de317839f0cf619b446486db00a60f2c1cd84f48017309c31786b51a461c0c299815f025e053c4ee828b050a00dc00582cd1475348e6918d0b1a4a349e29990489a4b18bc1c4868295bb0d1c56e4721867a1c82691cc27141618bc46f85630aae0ae410686830bba432c16683cb1a4619b2468c01d00622342691c0c100a233ba690cd211e5639a40a28f189a43348473a814b1ed1348609f81411d0d309e6138d1f8d6a18bc2b0890e984f18bc6138d1b0ac6302c68ec04d1781342e5c8834713b92e8e5d18ac6984f012c6858d1b0ac6309a685c8c91a36158c3178d0a9a3718bc68cc6b5121d322e54d8c8b134201b476c4d0b8096342a663c29b198d13ae3c08c2509d5331e19b8cc69a2f0adc3364d1588d608f2689d1051885342e04b80df1a1533b6756901d07e6407a630c55718c1282637b8a0898c3128c0b78c61199330941244c618aae33b413582af02de42ea4fbccc913ee3182688c16d04d523ae47590989a1f1b7468186b0975714645d54d0d96d60cec6014d0b9a0a19fa5d1cb4104d22e8a479d07b11e6421a3c5c6df0f15340e1728d0295bb0cec56e4d05815e02c43364ce3893633b24eecce313b9340e17380329a0319b43404cff856a094267ec00919bd319e80a905b066e3e9a5e0c3cb0bba0ae24eec9dd1782146c6334cf9a08240e41fb8eb699173294620cc4f081e322a61bc6df093e0b9c3584bd78ac24244019811104d928b6516833906822912516ca2d148d143628683411721265e357831a8a1b265c61b850d1881265e2898bd6931b26344cb857b131d33de4cc89958ad2265267ac2e9074133ce028811a81e71b4c67840f181e203cc3584cf185ce0c6a677d105033533b62ab823e99d703bc0cf495da20a2572650ca9904823282674c4a304d52d2e5a5857b16912e8637291e51741339e1208b1e99cb11dc5b1495d8f76066a385c70b10a521b6436895c99bf15743814c5f98be145466f441da16207ec20e90b499c7144c28f894492fb144c28f897c92a32544670c5070a3e251a4a8c5070a3e0d1c4a84c5f98be14244c44cdf89f6264a66ecf811cde0fdc7bf4cd9840207da66bc39b031d2d4e2eb8628963711a458d487996a621e266ac63b0f8a43d2669c327035d334600c811b0d21241e4838ab6999f08ac5d34ccb8b2a09ea664c489091e317a663c0e923d13316870839099831b6c35880778bc201da65fc6c113cd32f61dd81ce99771c2c5c64a2d868e28b213fc63b04fd279e2eb89e68e6f1aec39b412d825a17aa578c5030a1e2bc265cc6310899225e31d8896996b036c051412d86be04b213fc27f103e201489c881319370a0c63f4c9199221ba20b1c29102c532563718c91a13e204a647c65d21c22d540624c8780da098a2d4c58918da16a2641c09100792c6e0408b1a97730c9c4c0415982b20672537c3811015225e1138813112e09fa4c2c5230ebd188e311834714dd188e4c28ac88513158c54b427f8bae19d413f82890c4631fa5a9c341177121e643c8b52813f15b404f498d8ada15cc4c64c7f8bae18aa589c647162531de113892e98e31764364863918df09043064c6da1da11bc2c442678b3e107c1334c6b8062129262ec4ad10ba22fa623c40f086116b627784f108d616b2622c4790861310e0ce819f187f012408d4bfb97f6) (ReplayFast.packedGroup 6 0x6142e187552135032e3e887cd06ea20cc3f487fd0dc6170c0c086872135021e2a9855f0ab2286c5038a23142e103c0438a1d0bae11dc1d98392810f284c51285590abe281c2a98a17081e21f443f8a1b09721c0427b8477170e26ec3ab892b0ade15ac03686e9106220dc41c841322721e341b083e9086210cc20385c3075e0ed406581d7040a287c1ef85db0f6e077c8dd828d010d081610285d90c5218b43258607050e1e7c1304a138abe281c2a98a17081e156450d84f70a462efc509428d8abe281c2ac8553142e103c4dd821f142e286c1468a250a4624ac2d38a1300da15a4773428d943611dc8498831106e104c3c6843312560a346434a8d8e9a07c2462c47d0ce517ae40287a3118a17aa507c55f152d25b68038fe704b63ba22dcc96d1f523f942dc8fe092db25b4507825b1f5616e48024a0f9d1616e4773496d92da3ffa506c3b90bd1260e34384aa91c301b475d47c986ce17fa3abc7570b7a1a1c8f04789805e007c08a47738ee6041408389de8ee728340818b7080c7020403182b511c11dbe50789828e8f020423387c885030a047868f0104fa3c223a2d0870ce2409a22ac1c72209070e0e1912e885f103c3a38d66850b0d1c04e41658ac22eea067c6930f11027619e8b36811300cc84883bb1ac101e6356869f0635001e22a80cf085e14e40b287730ede02743a28079000e0222140c281201e0a147ea428185160a047e74a69842a094230ac0fb01fa185230cca69055e155413546158c26186435846118c221852539c2e514e62a3216cc2ab03d6031416c846f116d36be38086829b5b071c1394dab89be0f626d4c1cb026d22b631888ac9b4f07ac33f48fd9b4e23f47654da787de0fcc76e497f8a26147c28c897e965b0d0419e83431659138e27184db0d61369619d8ad49a233444142827d1de5344677782811edd27063cd898a9227244c68889c1020e26f2688c103020a2ada489c9451226042449e4ad38aae34421a0c341068e0cec5694da38ac6110a6d0c6ff0d661adc2e7853291cb11b44728617006202826cfc5950c8111d670b804d08e9273e7ed8ff304b63aea3cdc79b139e278a6cec20f0461366607d817094e3291c4f98a709b2b0fdc1f78ece9b27124c5324d4d8d561a846a64d9188fa170a6c6c48709fa12aa6c5c6331b15114603d807d08a1362e2af83c11915361e2ae90c099a3155c013880919a136162b388b69b030a141408f32947f1a8c356861a8fff1ffc51f4d7f9afe360472b827d1cb5360614082851d1d35fe72c8e8d05163a926bec49b03491d46319875097bb18ec5ee4d79806200bc1744d778c6608ca6bac5610eb9120e2cd848297170ee445f4a9199b62a4471d4b0588162d4a149c3f707fa0a4c7124a9187ee3892527ca4f1716089c55e4a619522298458249fb93f61ad435b8d75146127ee35a86b713f535d61148af49ae7089c55b4cf783da1732149ce1700a611d2122c1ff05260912631c5a30c8111d635a86b708e9260e631851d1305283e287851713352786507810713c126364c68cf7134134f636e832298df1b24637476b9fe63df417b902c8cdf1adc33744c98ed61322188c6b10c4a08541884549803a1522188c2b30622093a4b3c2b3060e001217ad0ed05ea23ba4a9c9530676259a3c5c78b0065348e32a8a0a973711bc69148c38dae169413943338aaa08fa162c2411a790a4635a819908821f92116c05b11863a5a02dc05b04ba096c7ea405b9f92097c7f5405980b2016a100cac1167609a45cd405b80b6017c738403b81a60a44100803b04fa097c16283330459213e35b86f7109d214e2b688529ae315442ae8172865f15841974d6f95be2ac41148a2a9adb074c02890c69ad701440e94d67891e20726b2c63b0c5535762378d5c9ac718cc1064d618ac2073a4cbc6a1132d2e5e035866708de09ca566cd2104e5295e29386ec947f3bac793817f1e391f0e54f8a57045628fa2c3c225044e2e5a1ccc7c30ced07860f08b25044a2b320f0c229044e2aba0c3c0cb030e0e642c381e0908b21140624d5d856e19a26adc8bb02290c3e12a8251061e0852362c5590d89355e7ae83f71ea9246648c833b1229355629a817287db0a7c1f643a380360e8a67acac5121f0cec5724643839604ea11bc05300660efc11b44658bee08da051c20104fa028a1d1c02f07990ab6018802f19e9084e10982ad049d0bfe0de819c81eb03d4487412988ca0e8c050401585fe04a402d80148aeb190c2ba87069aa703b409c4d51856a09520e4c1c902750b2e3ed82ca8247154c0914d4f8ad216fa6a6c6550c3508de02982369a971b4429186ec9a93176c60688c92216014c59388f7849a08ba3dfc105095d0f861f086208e67121c27e873309550bee355826b04920eac612412985f60bfc0da81288c1723dc257444fa132058c5a343358e12058e1a68162865f42440e942098f7e1b8a06dc63b0d7617648f290990e162f744188837037244e41bb872f0c56182c02f832f01b5053619a8209089e05324aec63b12ba0e3c15d8b469097212c3144d478b36338a6a2c6072079350e40287db0be20bbc2564d41837605c2129c21504a5029e2a980a69a7f0d9c194449181ce124426a435b86760d6a69ec2e305f534ee24384d29a671b641944b3d8a1e478a44fc49b0b3613d23e1c7c30dc9))) (q (q (ReplayFast.packedGroup 6 0x1a1618481c88bd31a2c50644c9877213243428687107e17a2508c5250ca5281e26f82468eff103c3bf49ff80021b54469834f04e60adc46e49fd8f6a1ac24fac02d18d5279683690650a723e8a024c09b113601240e749e18b1e09da4eac3951169209e41388c489832fec0d143bb87761302398c7310dc527261f98ff893830cac4628567183526ee15f83988ec3154c3b0458d8b1a22d24d5c503092126a625e8cf29333175460e45cb8ab2172a4c4c6390ce523a612f8e9e88c723a42314983892a06aa300c0bd1dc2180483a497d8d5a1a8c35486af0c4230f451f40bd817a365476b497b86fa07242c446a78c660f042af86a68bbf03f45fc41d98ac20762105c5df04160ae24b4c36f11850dd61ba8d210e2d256e5788af909fa2bca34ec50f156d060e5308a4e82ff1a740c1817f1e511a76776817d1df901f603e869c92b315442ac84a492530184721490386762b5a3c5c3cf079618cc46f449d893a1e2a480c6391555109e35f842689431bdc35884a3094200ca47ec4fd0a1e2a12315c7db13050a663728831227215f413e862a84df12f408c420384060a6413748d79d6219c477048cd97be0f745e848b39b520c8a3e6c7cd215d05ae1a4834702d521fe8268d451fe521f63b989270212256206ac0d513fe0cf44e448599b023bb2424c279173609ca0e1c1c3033520ce0cd81a30aae053a0e1c5410385206e0e38467220e00bc55447fd8d461ab430e44498892019422147fb8baa22ca3fcc6d90b1e09ca3f7c36d1a5d1fa60fa8624847b05dc8a8885901fa00bc060823d09e91f7e23e86768fa317646374121837e04823cdc79b138228440818b7481ff1ab4355813101fd1f3668a88d68f8b2c7c4f2810917591e4624987908f6f1edc4f0810502062dca3dbc989125204244ad479f9e5e18347b547959b3243940b8437386020dca091c49b0b36048c36b864b0e36228427a45b58b6a0cec1a489fc8efb168c3de475b830a09223abc35523811d563aa8b33067e27523aac349067627d2262c6b7098913ee27d8794810f158404347518d8625a2316c6b71b2506c6016862c800706c400142878d2e0a1a3a5c46b1b551b262af8cbc8c9f01ec5da44658c62193a108c21108c9192e2a9874a8c831b5c631462d803631820cbc6f7032d131e2638c5e87f30e6c1d281ce87eb0a9c3e543f18c5a23f41fc83f507e23b22316c8cd0c5a0ffc1fd8ed08c5b417c2008ec6850f1a7c35686a5050d186e089811100ed16de159825489930ee428784c889e714ec2058da2858b1b24162441b84a2106c2ef82b889ab1954125449189e616da208c59f0c8106a637a866e82570d9c1c5410d8d9e21344b288df056a0b5a023c4870d7e143c3738b3d106220bc41c87db0fc60fa46c690cd09aa12442de8047035204fc08680d9082204aa1efc5db12ca186c15a83de8c53093410e460f824a3e322e0c1251cf11676171881a8afb1f1437245798aba439a0acc10102b115c62ae8cf68643144c190456f8012151a2b5c55b0b9d134e1b6807487cf1b0c24384d307ce212229fc77d158513b62ce8ad289af08941138b94898f141c4be44c18abe074a102c4bd0409020e0418d111de111ee2ed8a6488b335e4328443580a212f4865811a88670acc12b426184c209ca218c21519fd10be19d8ae6884f140c64a442589c203d2211c21505d1101e3888d5c87bf11bc33443b5867629aa1d7c71108de345a1c9c6790e050df6270864286eb348446181ea869f1b542ca828d8cbe09da130c38d07162e6c13c418582e205dc0e3823e830306040c28a7a840b014443083ce8107020c6888f6d05163dd20fac65102e9062e016803117de1d441e7418587621f7a0c0c3b70fbd05ce06e809882bb18ec63f4121898209ca065c19f0092067204ac04f00960682043c5530abe032c0c0812102ba021c2078c9d0a4631e2043c55f019604840ae8087097212ec2a98559030a329c4d58477012a42fc1a78f5702062ea204acca7135607540b98095069d05ce65389ab03aa3eea04ac0c101624324147802f003e3ca47d88fb502e602541f984ec830b0484043852306922e0a0aecc5b0a46312a090c0cb010e12ec2af85530ab213dc26385a70242313462d8c4f091e15a44bd81d502ba2f2486b84250ff6353a0aecc4f12f607545b381031e5a07d41928f4a8243060404385530ab213dc0c58205030a103c24782610ad215f42bc8ca3024214fc0ae8c22850f19440c741218d8e0f742ec890312021fb43f78423084a109c1be84d70c5218b4090829d153601b420284070c1e0ebc1da847b08b109862478d670fda1fac21287f921f2328c23b81d50b81081627b84c7133226344d3848f1ace2c0487c418b898e060404384b90abe154c2ac87010316268423b8823133226344d183b3085d062e27b88230316310464f83b3040a10d40428b0a840b175c3e881d7882e22ca0c5c47703aa062c64685d707662a54036840914de17a20c5c40f0ad21d6c84641818196021c2af85530ab213dc6528c59193232dc29189a9190a11dc0ea85690b821fe43f58d0902ba30c2065c08701960cfc61840cb810e032c0c0840f0315032e04380cb0303157c1a48b6681970604065818b8aa606161a48b88830315641a48b92819713dc23b80cb0866060434386e31072062c2b841818316) (ReplayFast.packedGroup 6 0x40f2203c7ad0f8e23ba0e4c1c90c8609ca188c40706212b0e155866690830d344208c6e8e5b26945f2812519010f6e3a68a1f07b513366c583c115c10e5e24c8ac280bf017c1cb84cd0e59353e15a82789a8b1a2c2564d438a1e170a2f4c5e91a8534de2ec864718dd06b66a388a103592426247890889fb13f45b4850316d5332631d887693ff0eb46b149f386aa1c524bac4951992029a283c50712e9248628389208ef30d1c29f410f8ef2043a3aec55d0eb9261e08981110e9923161a4806e912327cc5388227156521f686f8890900f21f43b989868b4718e446242ff8b4a168a09ec13b027a354c17f41bd9f1e04ec6a981bd1ebe3b940a58fbe8f9b201c4ff477d8bb61f32309c69f0c25132628784c8831700a40c542918d560a42364c6d70ef906c601781b0877b17741de441b892e1b220d9c2a70835062e00e818a800f06cc00342918756186206ec0dd0521053614d814c9a6740d481e83ef2089258e31982b88a17144c4b1850b180133ae0b38442995b41bc83e83f31dd131ae836907b07e63b9a630cc61055e030408e8c6a993b018482443d180a20f420f2c1e5033925ce1db83b312e512de35883a1096e34b2631c5130a3e262a02ac09100a931360a08f8e92a7146428f8952824304841394bcd83da1574675871e8bbf1c0437c86b101e2177a5e5cbcb16632adc19e8b3097970d1c48147518c761d425c3c0ad18c527fe2c789fe939b34cc4e689bc96f32de45c38bcc96f3143c2818bca939b0cf44e644fd8a1e13f45bc47498bfe1d2422e49e9964a0d244f44bd18c7632b23fec6af0d4600143fe4b8789fa2f424bec69b12f922b6056836b03c622b41c781c7170d2f4e3208375015a07a450d4b878cf209ea0f5c71103d52ce61308d9f06d628fc50d4b1f8d7a2f4a570c6ab193a1d3240ec4891039271e58f89c7067e2b8258fc34b067a27e257bcc4d135b26b41a389ae95d326bc1a58a268f3b0d2c57441d983b21f945c347218e421e72565cacb067a2b7e19d8aae95972b2c1a38b1e919f13b424d88cf13692afe56f8b39067a2afa1bcc0af015a02c40f4837914dd0d061a08b2d15ee2aca699c34b067e2ac2694c9ad0692289a5e9c6bf0d822f4a690cd7500151d763ae800a9a3f328c6524d17865201a268ac3290eb129f653e8d0e9a23176c65b4d0f958a0cf459f4d09809a1c7a681c2ad07951436370850c95bf0cec1a38ade99ef28dc1a38a50992b1ad42fb8c94877b0ef46bb4ce99176442c11784a5217122ce36c88b3116d338e025804f0345332e2ed896507362c9a662c65b0cf533060e58322916b166c2a988b4997b04440898a8c86db0db432e807494ff0efc53f4cb7878235da653c5910b9d3296560833d1675328e1a3833b15c131962898c650a3a261a53ec347121d215e37388310fb61e8c42b82f094c70cec53143df91be1c0460b85d107be173a52ac0bf015a0b521dac3b514a923f647e8a7c993f0b4c07143df86ae0f7a53fc5db078e29fa277c62f11fd04562778114993b04446b04b49845a316a33ec25119fe19f2482c905169113be36f84ee992b12cc3584c8f818223fa646c3c70e99083e356820f0571321e2b48ca28f9b17743e64af98db20dbc57c49918a3a140c4c84a33946619ea642c5510e0531fe00d809698f3124c27a4c6b814e119c6304c6383c6155c0b688a889db126c2764c61892a154c3ad80ef0491316e62d833b068e28aa62fcce30e3635f262dca45067a289a2d7c0ad0b5d313e0569104989b0cfc1a58a2a98971adc37b84950d61310642785a694ff1adc5068a6494fb29f42818a7e987b1bf4341461d848e18742358d368c271aac30984f4986318c433d426d9ad609b2611c6bb0ada434a60ec8b708de092a60dc573008d1986330865f0189008e2b9850300452fee06f91ac97af0ca48244bc98c621a0a3c8c5210f211e868d687590f42073417c4bbf89ee15e2214c48f08512eee10d90d4976b16842c481c5014d12462818490975f14c43b64bad972e09e25d4c2690e792e6e0de813a9727013416d45a38b4603125c4c1e903c60e146368d2f01892e1e2b0876d04da12642604ac3801e2b0a424c38710912dce0718a4e967b0e144c046f1855a0ba43784ac3958609ca59bc82b149d2c2e2cb866704f52c060a7910515f3165c1394af39002023c17c85950b2e03145278d1f1a661d62146c6d70b460a32260c4c103412bc61398baf04f12b9e1c78acd9a7e0e42461c14f11864412561c64b029d2aae15683cc955335e40fa47e98d561abc3f441eb8b2e2a5467481ea9537167c13d4a95859e2a521bac64106e92a5650b81eb199501f606f80988003000403e44a18002128224ec00109392126000884887eb00041fa461b8002186a130c00104c12a360008a8c8e8f00043a3418b8002062a46ec00111b901de000807694f700046604a6f8002438a1bac00106e90b6600082d8811300040444a6b8002369a532c0011a1d1d36000874c94c300045664237800208da197c001065d21160008844949f00046904a3f800234a20f5c00103d5280e0008a02944b00045eb4a1f8002340a50ec001191d286e0008cc48f9700043e5473980021ce20f2c00103c91c9e0008726942f00048704a13800242ca062c001018900ce0008032941b000484844918ad2124241fc58f05f1)) (q (ReplayFast.packedGroup 6 0xec19d80a28a43147c49045078a3e141a1cbc3670db209821acc6a1072d05660ac8aca83bf077c19d834715ba328c57185a315a9077e29f809d1662168c652415998b6077c0ac83590a322b721acc159112a077c36086e310720fa441b872f068e29f434a8add06b214845608da48a431b0437188370e5e243c57789f315a905660b5834102b222540ef82df0d821b840f6880106520e348d68579069a0aa427b852100d21b8c1a3866f105e2e7416a89cf0f52237406f82fd0ace2f3440784730d3a275a0d6c47f184505660ef8159035a0cec1a38add15ae143c53a41ad912a29f20acc1ad02d60d040ef834703da15745df86c10dc620c43ed87eb0d2a240c6d28159089f0cec56d41ad83be0d1c227889502d6077c53e8a7509ee256c0d681df112a1b0453e86e513761a5253ac6c10d2a0d64371883710721cbc1f48a751b4a2b74560cca30daa270253ac6c10dc626ee6d288370e5e2b74487cbf50e41113e0ef834702d60d0441f81df121e0d0419d8721089e2b8a487c895121e077a44ac16b0dc2348435a816b0c5e282460681df13760b7c1a3833b19462b6c44a8ad69377077c2e9c3470d290b1631d881883bf174c0ef86c1058a29d466e8c9d08f226ec6ae4a7583be174c1628a75156a2d7c5b1847f03f129d636081df0ba60b1453a853f14fa0d64371883907d220dc3978b8f185e270436a8ac0858b05ac2b083410a7e1b840f683290eb246b42bc834d055213dc4e782d505f2037c2b38bcd033e11cc162869d907e1b5458042c5858a2b246ab8ba68ba714fc0ef86c10ba629d46878359194a1b5404e8b310dca11f441b883907321cbc1f482bf0d3a270253ac53f058a1b9441b8a7d0e421cbc5ee8bf51579174e0ef853f02d60d0436085d3177e1b8c41887eb0fb605ac0f6855d107e29d4598cab5067a2cba53ac9f902b22cc24fccabb067a2cd22e9c3410a7e1c842278d0e82b32fdc0ac90f0858b2ad45b18bdd16cd077e0b586e11a421b840b5875d17223034370816b0eba18bc35a89f914121b043718831106e20bc41c87db06ee1ea41f48b5d03be174c34f8b6b194a31bc31b827904ee0d342b382c514ea2cba5b5cb6b16be0ec45c24b5d8d821b8c41c83e9105e1ea441b837710621f6c20989f90a7e0eb45ae8b85194a29d423b8567188e210459a49f98a7e2e8441b8721194a0ddc69b409d813a2af2428c85116e1113e370863b0652113a4e1c33b13f1117e2828349068e32044e1405f88be017a4e1c95713852d765ac895716b926c619d89b09abb146455e4b8f971e2af45af8d5788f207e24e7c2430652273a6a7cfd91d6e097c80b416b82d627324e5c4bf06920d1c1c589cb069a1c52682c47916cd31863c48c6099db161428b850499bb14645c749158a3e161648a83490b09245649e834b1229327628c8b5e8f3b14642a744b7801212da33fc0991a0a19fa038c0710f3a2802038c33d067e272a01fcf131dca3d7c80a9003204a00fc12e8070910727f4260804b012d01ee03d88cb11052fe603f8bf891072fc44414bf980f62fe2642c6c90c0131c62aa85fa8ea71d4c3584bf9850208b44414753843a283204dc09b0132006c3a94ba591962bda14bc0ad1749080e14b91af04052dce0b985d092ef25dc7624a9b8dea285c1c98a9a8bf71bd42fd49fd812a2fe243ec6d71a8e166c43e45a580960b6a007c6f50b4a003c4fe486386d234ba420c5d910820b121acc86306b231c2585c569008d2a66207856908512a0e7d48f71028a3a5a33fc07d0cfd23f647e8a99150e13e4541457d857e15f2553cb73071d299e4e4838e82e303040b84993817e03041b58b0a919f0e148568272904f209c6c843ff99da0ffc4c9431d8db20c746d4827290fb2284467449f893e21f2219ca67154d095e12b84331a9d31d6206823904f131ce0df827298d345440e28dac95a7168456945ed90b23cc21d0c3a10bd931462968c9c989f355c7354c49872a067236dcec520a60ff482c4083810605046bf460d8db6183473549c59d8a3eb40a58f4c934b1f1c33d46498cda19fa280c4f70c9214023e0c8bf114e26923dcc5331a16416a04bc4c1189e025a39dc73b0f721f0239dcc750e7631ca46dcec520b20fdc82b48a5914a31a41d883b718a122961d983b7189109a6452826911b5186613581a50e02271430c4c818dee321253cc6cf14f12f4631c8bd0884310843924c4d8a66342c82440e99ebe313477240079cd63b8472e8e7f0b063b6c0748006933b0d5449548e98a723b6a3cfcfbd07ee3ee236dc79f0296051478d4401880223a41f983fd20a910068288ebd07ee413a1ffc3fd07ee406a188c6db062213d21fdc99d08020ffc1fd8ee088033b3c200906898fb00bc1e7499f9f663b3c0a28f82906720cc1c7499da0d642141fe8ee48c1b183473c49779cf20bdc75148e99d7e0fbc76048d791d2267423c89768043337446b802092f3176c3d886f9046500860108e70879b014c1e648e988ee11fc4bc450197561402465c8e911963a5412e8fd291d33fa44748fc68b03267c2c04be5844e3a4a4e4c0af017e07ca451c8a31025267e4cf83fd07ee3fda4cfc9c91ff5264e75483ef1d55235e1fe83f31f09146e46b8ee88a13411475d83fd20691406284851b0a02264a284c99f0a1231f2377c6330ddd2b8675d904507ee) (q (ReplayFast.packedGroup 6 0x2014412853e85432ad48f28831100a0a8429f42fb801e2afa15bc347067a2d0a14ac3b90bd109f61db8b5884db0ca41c542598652313211ec25505660e2a0efc1df01a508e66cd8db504b6336a0acc2b7071d04be489834b00dd04ae6bc83a881a314fc1148aa281330cec28540878dee202424a8a64810b0efc1e38809143e06c43a68c4a801f003c1a0407d881e10a203dc6ab130e358203cc0990ede31944ee86bd0afa316a01ac63f1445003e0ac86e1001e13dc01a86f500f215e4685886717561584280875f022200ea01ac00f09ee00d4370857902b21ad44bf856110ce2eac28086df0ebe0f1c1df8111143e1d3425b403b878e0efc1ed4035801e1e7401a803b0ab2003c27b815900f61fcc5ce85cb0ba20fd41c383890632265c6b680d080f705642ac807d001e13dc35a862f181a01ec2908ce10a0e02140978702807700ec03c8561001e13dc0ac86e1010e219c5d585010ebe0f1c1df811100120f6a03cc915001d00ee00786e1006a342c27b91c30ae20d342b3847318c500d6676800f82b21ad4370803502d604ac37a83670db2092c155800f1a422e5c16a87f314aa176c01d80df04c2027c10c8a7f092a1f3404d8164801f05640b5812b006a092c15586e10d6a08e445b86d906ce1bd403c8b9705aa176c0f480df047a0a5c0078c37101e066c679820c847b1b84299824b0362026c2a0886119e62c641f840798db20d9c3178c0d11a20b3c33e8079181600dc1c487e51a621ab40e18322847315740f687c90a5e174210cc5610712067c0d181112209077e0a781d998fe11820b9c33b02bf0d1c4a0412b8dc205ac0058035057629f43908cd5022b174c29f40d383da1574454407986ce1b6412582ab172e33fc03c8036806b05ac0ac803501a604ac60685db0d6a1b8408a815f041a1be41c5803b07220d8c1b2809f03d220ac06281730a62124c1f183130621057e0ac803501a620ac0af411582d6056401a80d302561b8436e85db0d6a20ac0af820d0df200ec04f811503d205cc29884930c5a30dc6b0830302260f841ed417383b2044c19741158ac21b742ed86b5071e0c041b283070229057e2ed86b5001229fc01d809e8257158436e85db0d6a46b40f6880123860c041b283070472346437c81158ea61ec460180ca81a700d40b5815901a60d9c60e8863071e2d540f180ff90560312069c035182e00d40b581590dba1ad437080d301fe14cc6a78c5a81ff05ac35a8159006a1b740698c0d0dc2432c0bd85db06f614cc679815f01fe20cc1c287b91dca3f8c8128f13052a097c21d40ff8dba1f940268719079619341cd83030c49034e865855d235a07b48e18c43060233cc8a18833009a1932051cc610ec1027e172862880771b7411c911321aa28ec2068bbb0432030c5398d3d09ce1fa201ac03b0dc2056401a80871a42026601f86e8810f15848d6880123860c0418583070472045404381f10d5632f46b040878df21ad41e385f30ea500ee0ac8087025600ec07f803b010e18bc04f83908077028c01d808782b2021c06983670db2092c5d686e90c6e02bc15a82b1106e0264140872f045a28f443b8a2e81a7021c06941158d6a1ddc15c408782b200d40518087183a22dc36c836706da1bd431786b5109e0e3c4678493061e2e940b984e108b607c203dc4930ebe09b403d40878c5e028c04f8087071d027e4e490bf0c91021e0ac80a30c5e045401a884f0cfe1b841a680870a622fc42a78071013e1cda043c36506120c2c1a6862f109e1ad424985ad02e607c4352870311d6021a0b9c4b91a35045611c8a671475028e01a862f00121b1203dc789022900fe41b872f03be29f201ac03f006a1b84693403f806a028c0ac86e10a6601ec84288d7007e05cc380823d03e20a1c1f8423da19633cc07480f5185105ce1068cd7017100fe8128fe302f61b7c01f8701107a05cc86a901504fa08f40f8906b0d5617743be84eb061a4204801842d04b228ba11ec7010d6a432c69885f301d230a41828133032e44120b9c01d005a2fbc546403f8dbe391417986b5041a05cc15c839f1a621df45dd830d007d01ee31788d1001643541b68367116e09445aa838f038201ec53541739a3a083208bccf11b520c6207fc5b50a9e01c44e3847f183d028e01a86e10a660464051862f204a3d7c4038913057e2bda051c1190dc200d4299820d031640947af889b21aa2d44489409b8b3622da01ac03502b246b48e18307169100ee2da89cb139900d637080a3047a046438086f90d6a07c4355869f177600d42978f5f16e62fc4489403582b2028c11e8119007607c434f86b50df21aac5dd87010f9203fc415874d006a026c0b98b730b9e0e3c2b384e10c1a0e441a683070e6e08b449d409b82320a044898f411dda3ce47a289cd06760d2466c403b814607c434f86b5047a046437c86ab17761c0417d871b0136045c01d423d8146083208bc5510b1903fe34f80ff22a2164c11e40a382b21ad486580a30aba46b40f691c318860c041858cf32286342432640a381461b845f790d51136045c140852f12263d7a051c0a302b21f24069caf7097e16d403880db138d028e370875d1136045c0518bef21aa00ee1bd86e10a5e00ea051c6e102b21f24005862f0d6a0eb439090f510621f6c22f89cc80772fc44898f431cd23cdc79f80d304be) (ReplayFast.packedGroup 6 0xa2e776885905163cf2111c223125a08a449e431d8f120fe2172c02d05ca0c721cdc3a9051d0cbe28a885a85ff0f24300429985322b1c19e8b4085330d1c217425987860152111c22b18ed07962f3889083a71e6429f41bd817e0304336412780420d0208ac1e5144903f62cf8d248067453c1c6402184b20f44010802580121312010c16b01fa07b4012832f1062201401083ad117e0452010c3d102d603f40f68025065e20bc84b883104b20dec010861f0379008607e816b032a0f442b1844d04b205ac1e8856306f6009407e81ed065e20c44179097037a124c0e98127032a0634089811110561adc37c822314f2186c17f8a7b006635e401083e30e961f4c2224021911631e431b8567004210042c0870b05ee0e6a111c16b01fa07b41e886e104b20dec012832f106220bc84b81bd0926088c3c083e084470ca469941bd900a2eac0de872110260a6411183bb13e62b7a1ddccf50532333a10ec17508d60be207ec25907a21b8410e80fc85ff0d3439082992132045431d8cf4843b345c26241bd8a7e0d1c5838ae315fa2b3c3ab896e81fb00941f881148067108c358402587a205ac370802503da2bcc17c8cc70b2e1182012c82b0dc203f417f80250dae2124136402585fe03f40b5825907a220ac1ef86d504b20f440b586b7105603f417f83df0d421d3c34f86a30ac617ec5d586e9106220140f481e30dc206f40128111031a06541dd821f07ea09b416388e31586087461c842100650fd620f83e0837b0eb445388bf0f8214c439681bc87c311140ca802487bf2eac374883122721b84139827904c218dc23788cf175e12540c68115160a1c9217fc16b01fa07a40f182590d6e20ac2f38369149e0f8436b82ff0d920f7c63c43e181fa2eac1c286e1051b14c482440fd87c205ac12c83d10ac60da41b5842d07ea03f41468953166e1c9c374808f106200f489c81111186351c241840b0c6e2d4c08a40fd892606a41b5836901fa10ec214814f022200f221dc563033e1c9c2208c84885b0f440b582590d6e2eac2b185fb0dd220bc3d48369069a1b842f3832907220b54047803d02220eec62d822903c2089c49e8ab10b3a2ae2214c563088229da20fc0c3083e1d1c58d827a884f11ac236827a87bf04d407b83de881b167c32f88d287eb434462443df851a127a197d1e50dd21b94360832e84b31b841ef825887e31c844ae8a7c87c31b8430443df87a20f7c0b586e105f2163c2ca859708c2023c59b8d1487bf05ac37083290f410f462f38364877715843748c91106214fc40285eb0be204041d6876109810766018874281a7034c0ec910487370a8c5954365846201e2197c32f17c5058e87a882f212e1aec384816319a90d8e82b86071fe90a8e1a38ad08447479441888051026175c41b872f22722b94558863b185a0a8c6b28223196a19ca14cd1e5106220141a3853f0bae204c68786bb0c760a62197c51d12c10b9e1dc84ac813b2b7404e42a18aa625d204fc5e3013d0a46234829083cb125c1dd41df80121e520e1cc0d07bd03fe2ae81e481fb1b5c45a407d86ce22ca03cc00f054205ac03e81df00f203fc12582ab06ce1b8437a82d50c6a29540f480df0cde0cbc23080fd10c20f4429983fa81fb068c677819b03861bfc17380fd0c2234f2197c6f50cde0d9c04d87f914120bee296892881ff0a840ef824b00f2307403e8ac280f30a840ef836702d630741c78b5503c601e443180fe80f30a84007816b03be01f41b3824b238618dc37086f50c6a19bc03c42e3833e068c077814e83bf01f400782a102d6077c31b82e30e220be462d86f50c6a19bc5658a7d157e1b042be83e106c90b8e370826d0fe62e7456186d5065209820efc07d001e0a840b586f50c6a19bc0ef832f157d077e15086e1001e05ac03e82e30c6a077c136827914aa2e743498d871871077e1b5846106522fec0ef42e380fa003c150816b0dc21bd424186350cde282434989e1065201842968df280fb0a840b5807d183a092c45b836705e60d8c0bd86e10dea0dec206882b143a25a445681c7039619bc030852d1f1e319c7d3905b202a03ac14d91e880fb0a840b5807d0c6e195417d83f5163e2b2c62d86e5073620dc29f8ca506ee1f4203ec363001e0a840b5807d05f60fd4171834706762b745718d6f07e10b8e591853f0bae2b2c598809d18b6279c5588ab915760b8c54c43f590561b841948bd2865f0cbc1f0c34706762b7456a84c915ad0cbe29f8365159632fc62d407d8542003c0b5807d06d620ac37083e10daa104419743f1884e2b621f0c2a1001e05ac17d83e10736316a1f0c07d06d620ac37083e10b3e0cbe5278a1703d20cba1f0cc5b09062c7c29f8acb194a1b944f38837105e2ac41bb87a9108101f641586e104da0b2413c871704f61a4c35c856707c22afc62d839b0a7e175c4f38ab1155e2ad455c8abb05c601f21f0cb870aae2a6a1b1c2a102d620041b183670496307457c8a1c86c70a840b586e106c620040f582f886c720041b1836b03da0be42ca832914350f1e1a489b0873708a448d8ca286cb2af455a84c9156d0d8e13d85950b2e285c136434b86920cec5004295900a0a52197c32907210c4e19f89da8623257429f430b97ea14fa150c72105f60a8462d834723ca20c4402833b0452204c57142a185f60a8462d91e51062))))) (q (q (q (ReplayFast.packedGroup 6 0xfee11483b905e21e943d3835f0b1d02e626580b8826b0cec60740b98dda1b3c05c40fd826a03f45bd413584521cb205cc0b919ae0fea08fc395023e04d463f819a8e870d244e14737855e1d6a18ec31d02e91cb61128afa83f707ec85847258b2e31cc69542a985560aa238dc22d0e3318341d54717902614fa34fc3ad0179194e5de82ae85af1574329418b8bb6218c44282d703e21a7c0c5824e8dc70d2448f46df8bb61a7a2d6c5ad020a041c4d746a79162040e1d983b712e628140818b58850f1b3c375828715c1013e214804f0d4d1a963608c108843041421044c18d7e13022f5c625160103de07b85ea877f07143da40878d6e021a1bcc0a906f10b5e88582d6848718bc35288c904860efc13346c999422f82362c1411f191a9660686a3877a0b5a34fc6cf199607c20e0cb55071e0704330469d864e21d234ac6e90ef62f2a184c60d0612271233fcf5d07fa3d3a17dcaa505f62402327c06d1cd51926691800a8c5b11e4770424385ae237a11ec243047918a631f8b468c4b0d04663861f83da05aa30dc2db033d0336066800e8c130d1c206415f82be1032301c46b0f7917f60b9840c85cb0b3c3414117822e0b9467f4311917e14fa187c1ed06210bd61a786cd14ae260441d86b30dea176c17a8521061e305c66590cb06060e82187c8bb221612940ba830f164d17ee2ed88df057233a22f8c495073d17b645b83448bd70c1409c45e98d6a18bc0048cdf02d5013e0278d5a857317f415c45dd9e023c0c12d8e5c8ba306f4505410982122ca223dc6b508f5088e3118aa1161e08945cc4091844602420f7c1ef03ce218c1a780c48b6f32dc1e08d8b00f515162aa86330dee1da2251c63b16dd126e4428340881b24f419e894e80eb2e7403a42fb8ba22a92133c82311be0434029854a83cb0b0415f8a468237046c118832d1fb5046e43c81e502360b0c516411b85a60cb480c40fd949a089c55c409192922554112893480ab1bdc2b180550a8e06a45048699019e322c07e811b012207a40f68a610b360bea08dc69915a6158c07e8c8b142e27c4535409180aa158c34c80fd0dee151c57385631916033c4f8807585aa293c30140558a22158c37e863100ea1a8435586af18ea08c402a8a55173a1fcc42480911246128406585e9190502463508849054e193c2a2826680ab0154573805518b614443188075107e08c435084950936158c0f481e3107a14b403088cb012209e433085dc81230d9c527840d0b6d015603a84a3092a158c41e85410122218c2068055049e00742f585ed071e046c0478a4e8bdb07a40f188448237046c41945eb80aa024420688630ac601d424a8631107a1a8452a88490c9e1c9c2a2c5e900790156048840d10c6158c03a84950c621bf441e8c5b0a2208c43508c750d5e1aac49184a100aa08b452a88490bd21c9a048c56300ea125437e883d0a82316c28882310d4231d435786ab08b6248c25080910a8a032c424822c8bd323e42a2c5450889150e12a86d5000901d603a90d9011e17a422285430bd624dc2c445eb916e144455f8021053117a603a81e9011e038a03ac6fd0ac630ec56980fd0c621bdc52780c51a5e316c03a90ed0d9a18dc56185e9086101d62f4856301fa2b4c61d8a4f0c6203146978c5b0a2217ac2cd85ed00ea09b4471832902761dac0f08fda8bdb0ad4561822c8bd709ec45b8ac304d917a62888230886308b421885e3a0523ba412f8fe68bbb354415a8367172d034e069816a807f1af401f86e48ba73ffc844860720e9174631f863b154503b607689a88b97082c60c45bb8d6a2c0a133c2670e4d12764b6849d045916b64d98a4b020624ca2d1cf391cd6096c79d459d8012117a2c9c6b500122c0a2c6c58d185510860ea84208b1f17bc1f28d448b1b0cec5cf43cb8d8618ec58b410993da04245e741778aaa27542dd4097812e05da145c6bd133223b2041c083051617b200cc01900560f2a29ac5350b4d161e537858383d203122c0c2311b3615c62b887c28afb338c11745718ae2161c5408ac68ae32a7c2c38b0c8a231ad437a8b028843144421042d78bb61b3c59382d701860ad40ba884c8aa3208c1ab810c893b12745614541864a0e5a290c6dd0bb60ef46888d77078a2c9c47b878a8a3b0d3c57c87ef01891456005816a8a0f1e7c7454503826e280c09a43ab92620cec497439d8a060e741d588c68a070abc612846904f50c3e15a830f0c220c0c4be41e583ca29c45a7822515d5140657a89bf16d9009601285e7046201e41a044f38c363582275ceb51d7214e473e44e799262f6c1208a928993105433d44c18a062232221c16719ae110a25bcaa902e9117e35a845e895b2edc19d8b28812711140ce8092893f27d485c41bf837e07042c44423884607d224ec0c311e111ce7f28ee704b64012237c01b18f9118652f81251509117e319909c85530aa4876445b8b6e3544876443b9e523a140a08f66885f160c0bf83f70ffd10b63d687c704ed09660898258822f1b641b38117116d10a61e08d6284d309a4485442388d6173a0bfc17f1f2a05fc3fa8f1e88431dd487990f087ff33ac1ff441f8dba3522200c3ad09e50fd624a86f70d6e29745844287850e335c11943f1991a01ea1f1c2330572014c24e43df84a227d453443d18c7e32c21ddc9b9067e29b21d4c2291ae5) (ReplayFast.packedGroup 6 0x21605f80c306d2197461c4023a21622ec252400b8046021404c80230676008c0f2800b010a0adc41c86330d6a0d1c5e58ad90a221c8427d8cfd0139002e0428023056e20c43ed833b00162ff40438bfe8017008c15b88310f46003c10f833b03ca02143ed86e100160bc4126864903dd093619d82af18021afc12642af86761cb2126c2b7106e1cbc126400b80460adc418833b03ca021436e88370e5e1f6c370868f05ba1a2400581ef05da12ac126c7410e6218dc1258c09199230120f7cc071842304a005c5db0d6a18bc464800b05721bd432641e5810a008c15b88310fb60cec28585050eaa021e24389ef02bd02160b58023083e0adc2ed80cd06761b744179097010a18cc1fa81ee810b008c15b88310f46176c066821f0dba07942b08c4b010a021a0f2c2b710621e8c01185db019a079419d841f105e425c0f7c34702ca2b645718ae5079606a439041e58ac2087c2ed86dd0bf2021c6258979092e126459388551105021e35782dd105a073a025c33b0a160adc41887a3043e0cec3ed874b02be1a3c4f78bca8047008c0258087049a07bc1698559078218cc68781e51566289c16183fe83cb18cc68781e505a60ffa0f7c0871a1e012c0f785db0046033415b882f212e20dc39789510a7e0abc160830b9592332455a42c1861634145c68cd50ace0b043258b4a8617423c5f98b56849b021c1858d0e810f012c0f785db0046033436e85e90c5e23244398bb1184e0ae4665808716ee169c004908b20960c0c64a404b8096107c687404b8bb6008c066910b06161b74593824d10aa08bc025871f02d50c2e0f785db0046033436e82b710720fa404e8bb108fe0fd45bb85bc83df0adc41b872f0682092c26a86371a1e19cc0f7847f013907be26a82b7106e1cbc12586371a1e19d415d8367008f470c0b540238a42008c6918d0f03de027401186dd06162d6c5ac8b2f067e0ce40238d8516890c2e04e84fd056e20e41f488370e5e270205dc09d13822cc2011c1ef013a0adc4179097106e1cbc011862f0a7e343c390875117ea2d6a011c2b703de13f404e88310fb60d141858d0f1192176c15c830f004618dc2a580ba861f1b840058754861720e41f4882f212e20dc39788310fb60c3c1858b5a861f4704268857306560dfc5ac8c1b03121e4a0f7c1ef0e4205ac2f48d0f061e0d021a2cb8316ea30845b342d78dee117a0f7c0110bd2343c15b88370e5e0b5c61a86370cea0aec45c85670a7e189441887eb001e0eec1a2838f101a07ba1ddd1c30e8221bc40e897085af0d9c1a042b788760adc16b844723ca1c8216bd09301390ade37482b70a1a0eec2c886e909ee0b5c2f643bba3ca0adc37483bb0a2e21b21ddd1e516ea479443282b7856e25fc37442b7a3ca1f2463186e880bb0adc02e405f856e017a00ac2b700290ee615b872887670adc389439d856e477a1cdc2b723a90abe45080bb08d2442c1574359955a17f2189c2d117f10b9e23f8ce4851b0ee411483fb0d1a1a3c2f7885d05cd09f61d9827c848305a432a88d5140e090213dc1c5038e1622120c6cd11aa195430e423d8a4e02e20f3c9f902cb0d1c227411786ce092c192811681c3199426680cc814b3a8c76b86071dd102862aa80a480031b643668329000100e62cf85a1142d000641586930d420e341c580e10142079c01c82cd073615541ce835904f6069432d80008073079c05086250daa1b6411e8ff3071a0e2c36686930d421bd401c87030c6605ac14c80790bf205946284109a21622ec39b40398c4a0aec0e886cd0db21b5435c85550aa6155c120803916f21b9c41888370fb61cbc2da81090f8a0cec04e87df1641042604e87df178a1e4c5e140398d922f545e38bed02122f3c23e879309f200e2120c2bb0aae1b5414682410e861b542ab86d90626163a146c5570aa6155431286cd076a23f406a86e9106e1cbc1e3809d0fbe29220f3c1e70daa1b6411e828d07190e6e37a82cd072609ec1acc59f0f950a365cd876a83cf1b6436684ad00422c9419d8bb281431b5436c823d071a1b3414681ed173602843b58359004227a2050c28d0daa1b641c681ed047a1b34050858d03ce0d664f6833f176d079e44383ba81430a3437a845f071620ac1c681e7152a01e407086d505aa2e7488582ab014209ec4a885c719f10a3636c86d50d9a08f47f9835907362544146439b8b1a139c364856907350d661c686d50db208f41ac439b97aa221c54343598736109c0e886d50d720d6463d899123c5109e36c839b03a21b5421389ab17b22a244438c88884f07441cd849101390e6e36686d50b1a0d661ac904b084e42b21acd04b0e1a21fa065ce971fc20fdc7ef40978df207b42ae86a10d5e0e6c04b83590195025e24c81ed0aba15e425a8097033916b63128d0a81df110440781a301de26a221dc9510dd10ade21d833b056d10ee44e834711550ade19e8898851f35843b08497051d0a162d683aa825b09fc09682b684ff0d1c142833d0a7e09fc0128b3e850b02745e5850f0d2904b65968021050a0d1c12586370a7e175c28c86e9025a20c489c8c9a886710cc21d423594b608d23a9c59b18be227a3a7c82b12d219041e98a1706811d3629f833b11b11d2e19d82f117961cb6083815e8307060c04881d500dd0fb61a3891280bb01741f6458f99ce2cea265c99d122d)) (q (ReplayFast.packedGroup 6 0x15241e483a30a4612cc08b86f0806f260444280390712116c1164027804e00a659e8588804f1b340138b3d04f1009e4318027110a093c01486cd10921c440e0816a804f02e4013832506ce0c6407991f0804f02e40df86cd007e43b4636882b0cc221240e086cd0d66009c31089650c02178413783c90972261401b403f870a21d201bc5c7052e14ac15080a307463502013c6f509be12da009cf5d0d8a3b82008c6f51a05000600980010a2205aa000c03f1056009c009800f00221ad400086f5006e15640b581ed1b0e338c04b90b900ad00de0138001006e02c406080d2806f20ac00980270bd2003c00886b500021bd401b8a3f008e1d2424f816b0aba15f2023c027105600dc51f80470b2222f40b540478026176c01f800f00221ad40008098806f004c01385e9007e003c00886b5000209e42ff80370bb6026201fc013004e17a460e836704961f2400580379586011a013c16b0002004c00780110dea203488588bb006e0d9c45b8027072e159c22a803f00aa1584578809507b500fe009800f0dc21eec01f81d115ce16940cd40378026003c45d880d043e004404f83f1006e014204cc8bb0dea026204fc0010026003c45d880d00221ad4370832904c2053c04f8561012a27f404384b509262544082409f8dc20ca40008013001e22ec406821f00221ad437a805117a6026624f80231085015e35a86f50352158450685f90bea073c078884280a325fc3748831106e20e439783e900a202ec68740518f461d2c16f8aca807f25fc447809c802305ac02b80130022003c01f85e90daa00042ae8ce31326014416d82f90e1e470a02bc61f007d00460098011007f05ac36b8013007e026436c86d500020dec0bd85111596347c04e8bcb00ae14fc598809f067a2ccc5858b34813f2aec55c840f0981015e0b2833b05be0d1c244805715c500fe36a8d1f002605ac288803e8027004c04d4051833e23d40d1401382d6000436c8c1d06ce22dc1258051100207b48e181eb002602841b2405180a20adc41c83e9116e159c0b5824b06ce307436c82f302f6000437a837b06ca158c04e883d013e0e3c00980a118ea29bc1c981cb038e37347038d391ab20a6c075833723d102862b18a5500ea1c9c047890d08a9027e37081d112d616fa028c2b710720fa445b856702d600040d4805106ca18c404e805503a214642df405584960d9c22b838f14aa0b6406f821880a305ac0d4824b06ce0e5c1c580a9016a19e416a403983b210541e6860080270aac0ac400182d61b84000801303d22b345aa40138002004c1188cd1014216842cf86e1149e031413684d3056a2d22000ccd10142166c01c863d0002212201cc2c719a2028401c801306ca015411885570b3e03a436c824b00ea2b0c06f90d9013e068c0b7805119e626a408a40e98026026a050c013116e026e0108abe80970cec1a38ad48027004c31286e1014205ac2888b870b5a06c43dd809b0a5a04dc084804b01d21032084c16b00261b842d686250a22026c29681058dc22f5a067c40d13a204145ac40a18d6a1bd4050800e80271bd400986ef001d004e52e86f500261db43c285f90cde356a009c6e10dea033c3b085f90cde004a067c6e10c4a033c28885310137026c43e40cf94ba356a027c553092a442c45d810902e20a82009c6250782048c2984007800e18bc0278885002602cc056810c8027004c01b86b5019e1bdc0504013809e2214317820f006e07bc1e980cf00261bdc2f887b109dd0436341914b1425013e003862f006e02e42a8804f0ba2033e00385e90c5e28ca027c007017217a4027852b0c5e154401b859909dd013e05c8037000e17a431785231881001e3178191049a02e41e980370bd2001c0278383035e21d436880cf099206f2027c62f0172013c0a481ae809f064444280070c5e083c12680b907a60b3401b85e90d6a1bac3ea811f009e14ac09a810d02ee082c06088db0c0200243818289087e04641218395035613d2121c42f0996057a105c1910bd202e408f804f0c5e0934442820f0a5604d4086803711fd04d631784c909b6002423d411f8c5e064412688850172047c26482430a46099a08fc19107a61ad43178885000e002438182cd0faa02e437582cf006e17a408681bd0a460e7c27a8395026a1594647811e837b14ac42784b9131a31aa003c007032202e431788850012148c12189a50d6a1c0c0d9c4b90c01001e3178191041e221405c85e90d6a14ac00385db04160432003c62f0322093426483d30bd21bcc16687d501721bac2958885006e1ad450588f30c0219b40de846900121c0c0d98289087e04643068395085e26b4036800683670e7c86589b4832300dc1e9862f00260b4414386d30f1e1bb41078191036623fc35a85db0c42082e00484e283671ad418681b30416184c00483e283230a1c20f8190855f0d8c82e42878d3a06461e98a0b006e0642027c5b7009d093600f910b184e0ef45e041498da20a1a09ac619108e069203ec72d10ad018609a8b7c806f0d0401b8027013217a40a480610a522f5a01bc62f10560b941ba40278db218bc126820f004e0dbc66088b8804f0d043178cc506da009c17280c4804f09343a78027101a01f401b424d8c5e082c691867c80fb1ab403e831283df452c34141e5810634a204cc62f035205aa043c6f51611) (q (ReplayFast.packedGroup 6 0x221a063c01d069200fc66f892712561ba435d883108261f6c22f8163018e2472048c09100f9020603e86e106520204370804100fa0ca447080d280af0d0402084f70a3e144c4bf857900ad01f603e851f075501f60208015043e034403e8bca81a70d1c4a2407d807e01f435d86c1054501f619d807c818f11e41d883211842031c138820881a302ac1a086e11a1e1ba44179097007e0ca45218a590d8214fc19a8c2c818f0ec462240bb820e18ac42b4041808205aa02fc01d0e050106020803f0682017c05d853f081a147c37488370e5e0c2c0638d0503f22962063c6e9106e1cbc0558cd517e61c5415d8353013102ee02f803f00822b2c360833b0dca0d1c41b872f0e422b546648ae280bf02ac53e4041803a026c3198015043e02ac37080411a2e337a020c03f07821c84565809d14fa479428c81ad08fe20c40f384a30f461d8429f810110d5005604d800f002a038404d800f002a02ac02089ff00bd02c6390809d14fa2fac68f405f92fe00fc3748831179620e41f488370e5e0d843ed84a90d0e1c8404e8a7d08fe085c6a186730cee100c60f85770c8a035c02f4041803a003c3198cfc802b026c00784290136003c0208513015618cc10683ad007e005437488310fb6255c0f3883907d202c425785b501760624444809c81771ba441b872f0a9e206431d834b13c502c616b800e8083026c00780410b3a25fa020c0ab10a2026c055803f001e18cc10683ad002a01043d98b748083003c251847f0b3a343200ac53f0cc600fc57f86e5105e1ea441b836110621f6c0078513069228844f58a23136e0b7c2ce8a19065e433425484af08fe0104246848b02161024110825b002902ae04d80a38dc200fc28a40a18aaa079a04dc09b0681027e00e8cdf03da03ba048c6e106520206470840c80ff01b42e0406780120a22020c6bb0dca20bc84b857510720fa43d488370e5e20c43d1847f0a3221ac40c8399042e170c32287050ae61a94073813f076500d6473801d806a007461e4035803a378c03f8cdb006a36d403380350472366c30282450f0646ec5488e3b00820ff423a4067806a007466d8de31c7636d412e83b50ce202447264035803a1ad4359823b00ce1f9c66d8de31c7600d403f8d9b04be15c451e8a39146e19c4145407f8d6a08c201ac6b5046200d2033ca9100ce185c66d8e3b1c9a19c41da825f013d019e00e8de28083366c00e8de30d6a1acc67d811b0ae20d942158040803b007435986b7098e14bc72140359b9a0a0c6cd401d806a019c34d807f0d26028418d83890102007437f86970d661adc31084e509d217346858e42814300d41c18ccd006a0e1c1c180a11ad237cc0a885fc814300d41c3808109c23682040c07f00ce00d400e86930d360c7c1c18d3c80ff019c01a8df707120c346bd8d390bfa051466d40679bee1acc194401d803a1ad43598580806b1acc1968df6803b00fc00e86b500d6393401a91f51b36019c03f80810a7e08a417d40818c8e18e45d3822b163901fe05086470c7232ca033c03f00d6393435a8067014632a2033d1f51b36099435b803f00d6393439d82bb0dfe1bf409382b71062201489c80d1117e2e2c39e83ad00ce102c152844a806b007435b803f00d6393439d807f1b9a00d4040853f068e2c42051cbd11955020601f8b15068e0802033cc55185a314a01ac03f0d6a00d4323863919662e9c09382b7106220143cb83b4806b1af46e6803f0d6a14fc05081270baa0adc4188295069200d403380a301561c7404040ab98ae18fc62c4067824e14fc1a382f31b9a0a9c6da80670405028e06280a301be33ea01ac03f0a7e0d2401a84ed010100d601a8a2081470a7406280c719b611c471d809f8526366a040c6b5007e02840408489013d02861e88cae813f14fc35e81270baa0adc417831505d64282040cc990c7e325a03fc07f010202d405b8dcd1c62199c72686270e99007600e8340812338ec04f8cda803b1ad435982cf0462007400083750ae201fc1348d82803b1acc35a8231059a007437f86930d361adc05080910bfa15c46618d890faa0e0c6af8323029605440988d071b2e03b461f8d8f19722292048c6b50462366c00e80a10d6a1adc11180a3012227ec483409181460bcc00e86930d36336c055831b1fe60e1c04840ab85e60b3400e87d51b6a024635a80910a2e0d941bd825b01621c2c886856703720a7c055856b0f0e09fc908835b144d02c631b8c308147336c35a80910d6e140428b86bb04620074349869b01460e0c191813304721ad41b2889314a2285c434871d1515028e35a86930d360c6c18f8ff31be60d34272825b213237ac3038a9c81431acc35a8231065233346c48ff30ae2096c0108cf6813f2a4426183fd1c2d00761538251003a00c435a86b70dfa0f3c70b8cdb09920fcc712409985ce027204bc4890ada10044ab40578dc6103202ac8dd117a11a40cc883480a318c42ad8625194e1ce40fd4039807200fe000834080731b3414c4027930200e400380b90052171c01384f7037e1b340e886f5070a0e2419290ed175a116c1be863705622724028843501ba00fc11683ab076a020c51a8827145d00fe36686b30dea17e42fb803f073e36743584051817200a401380478f5e180201fc6cd0a460fd42d440398052009c05c87af0c021b3405c86b30dea) (ReplayFast.packedGroup 6 0x1e4012812d068e20940268464804b02440f3834100420adc41888051026020c3f585e71ade0cfc03780a7013a0cec3b18a270662009429e83a8814f020c1a08021056e20c44028813043e01e431888bf075a158c645802901222f2417c8465059a42d4233881b01fe0094430409181060d0401082b710622014409821f00f218c4091816a81070d0401082b7105e425c4189139100a0bcc000837b0106024404985d71026087c03c86230d7618ec65d815d0e122d4c2b381b9029a102c18a84850a6e0ccc0f3409381062442048c08319e9023e11f81e681070d0401082b710620d1c4028717044e316a040c0a703cd01362058ba91489004605c87010df207b404f8010808f009c1ec403d80a6153201bc523000e116c5dc80370b120e0c118822c806f2ee4366842d0dea00dc49c81b3021100de00386f50d0213141d78037071d00c6636865b21d500ae36686f502d221d412082c911aa1954159830701d6047c26c8d4d08d6042a014c63100bd007e81990310a723e6a008c0110b9e156c37d8701117a008c29385090c0204640bb801f074e08cc3538028803f1804292818f1632007a014c11902ee22c4300809102a20c14306828503b210341148fdc80471bac284401f8022173c38088230ab622f4293800d0cf604640bb879b124a1a9c403863b20dd004629285090c021bac23580110033002409940118a4a004428485270c0215fc430860d081a007c0158031074e11ac3d783d50dd617142b384f7001a22141d5815f00321b6c00481370606187431b8023131600a40ec89a304520edc7ee4029801a08bc0e1402386a224141f3874080330dcc0e681150b6100468f8802f02e100360068601002202e401185c70b2a165c29285270afe162c018801f074a21844c086cd0dea08bc38d88e501d643b2008c00d004602e42928601002200ac2bf40118552008c2cb8595018a037c00680b90b8e149429386010f5e15fc018802f003e21840c8819b01ba08bc60b400d801a00643f280af00210066014800d017210d429390cb0046171c0c8819a802302e40068527079200a400c8023000e10d42e285c70b2a165c31286cd0dea031400882d301c6013406b803d0c4a062201ec0070d9a2eb41df8c28802302e400685270052006421a86cd0e3e15040268010805302e401185250a4e00348658da9086a0f242e38625005202bc0238081221600f2040c89b0792001c64f4047815e226c1e48007086a16ac07182d3007b001c36686f5031604c44c080470e3100a605c8527001a006401185950b2e031415480b5001a226c05c80230a4a149c8658da906ae171c2ca8aa70105003605c80230b8e16542928527086e00a405782a9001a00f41ab8065010242c43198aa708de36a40414081807a1bd4040403d801a00a405c8527004617142e385950a4a189405786cd18d200f408c8093003e05d4300400d805202bc05c8527086e008c2e2800d02c900f60b38600801b02e401185c50b8e03bc00640298172149c21b80230b8a171c2ca85970c4a0314014808f007a03bc20e403d811e111401e8861216900a601480b90a4e0464011823101ba0d5c627812f01950376118811902ee04bc7f08e9707fa3f72041c119189e1834489840d0686043a014c633005226041e280b900460d5c00385270232149431286cd0dea05140988c4f050a011c09a822e808f08b45d6838305a500a631980b90046208c02340238172008c3668527010603741e4855b0b9e048404180b90a4e03741e4855b0052173a06ec0b901061494011897b11de18dc36682730a4e1bd406e80e105f203c408c845f004e16ac86585cf12b2260438c838302910386366802319a5037605c85250a4e062c34e40838172149401188ef0d9a1bd4300805588da04ca011c8ef0d9a09cc05c8525032e1804366827313020c1c05c80230d5a149447781971a6a149c37a821100aa08141e4846f01c2313c2ad85eb009a173c3ea822d03420a1202ac0b913021b341398367060e008c10883130a4a1a1447782bd0d5a1aac0cb86371a6a149c37a80070f6217cc24e82d30106046402a843481070eac6278719050a03740418a27020e28c2011c0b90a4a1b3413985270c4a1bd40cc89810602015c09380232196258c237419981721494366827311de18040cbc6cd0dea2c644c0830101210646312827b1ae21caa0c4c2f50d3905de33f8e6a82e315fc300416594221b3437a872502ca0d3c28e80c510c60c9c0998d3282cb10b430040878ce21fda00ec01d010d004600e801080ab007402a412b803a04aa0b1c01d18e1056600e8aaa82a3007422c414f803a150a0a4c01d0861051600e85fa827f00742814137803a108a09ac01d093d04ce00e84b6826300741ef4127803a0e82091c01d1411047e00e87fc823700742ef4117803a2eea006c01d0019045600e84a0821b00740ef410b803a07d2084c01d0725041600e861481e7007430840f1803a0ab2076c01d04e903ae00e896681d3007412940e1803a0c5a06bc01d0c99034600e8196818f007466f40ab803a0852002c01d0009026e00e821a812300743284081803a1f3a03ec01d2171015e00e86b0802b010400a80ab01361b841a0807d065201a402b8081012223840828533018e17e428440c7803a0d24370832919be031c48b8605040e)))) (q (q (ReplayFast.packedGroup 6 0x3b1475380e7119a114c0da829f09020e741cd913d07ba06da06bc08701ab028c43a8cd715c103460d180ef1725033604386cb024a0b7c05c84f7020e0b2c3b287ab02a61cfc17e40c98142151a063c99b134e15cc0304081810226544d040818af60202062c06117be15cc5f44017802e3e22040c56d131d01e60058043014606340f4808100f203143a340bb808602ea042c00b0109031605f90f68177061403c4071896a06340388084816b028c85f831c803f007c1fe84ea816301842bd8c86815f081400940a983763552053cfa5210e14e483f40a39a96021a04ac1f1046608bc38080948127078c2c1408f809e017a038c08f207d01be7ac8f610a723c8202ec00900e2017403780b90126172405388070bd204bc1188a970145029e038805d00120a14489806f001a1e6c053845f124a18ec6198821083202a4112840d019e01b431640a9857e098c0368608814f0174038806f001a1e6c14289131162225c49240a391620f240818fdc8127024c2f4823100e2017409788b1050a002401a83c91d2e3f740368972812701c402e80a3012601bc05c85251226295409d81010c1a1822051c05d00e222140374093872201c402e806f01721494080838f0d0a18342c240718aba07b42e781010af207b42ae819d084a04040f6809280bb08f4080805d00e220a42ac81ed033a03d41ac405d80ba08f40f6807080bb156402e85ce812f3b9c4748e7e80bb04042fe882906f616cc04b8da901ea190c017857f0a0e052c76b85fd02960c340808ee11cfe0c2475180d908a605f40d3805d03b9025e08080938c1a17f2048cf5d1e8a19c47b1408fa08614e47ce408d8d9e259442685db12fa172c37c8b4d00ad0216021808e810709ac0f340798492079a028c1a503cd013e2ab81e68087154c0f340418dee079a01dc6f5029d00de00083788063000468040158d52047a000c0010936021a007c2e90bca015a000c0011302021a000c327002a021c366800f017200c4291897b035e00dc05c86cd0a4606bc1d580010076001c05c800f0a46101c30082050c1900ee1c28af08063021c05c8031105618c400080410d0500e611885a28063010c0438007004e003c22d8001006208c41e4822d03020a1408c8f3503063c92018c82b0086021c013838f06d600540008085007200c406286cd000e003c37a8daf00be00ec1714043810e02e4415800100830b3c1ba852a80771c040468d1321be1dc408d4015810e02e404386cd082200ec00a90ed10561a0450b83708073009c1c84015801e021c3668015092a058c01c864b0e2200ec32e84111012001c2a98249021a161c5dc403f8dea02ac12b4015801e021c366816300720054000852a8077003c04386cd02c600e400a8407000e2ed417f40158dea120c00a875280731b3437a812b0ca500ae03e8234802b054420a400f8056021a000c6f5006a0034000803b068e00fa000c015007200342f480010c4a079c00785d7081e010c041804104ee159c29d81d70fd90106006862503ce003c20785e9000218dc32a8b530082024a021c00d001e17a4000845d00a218dc45140158c4a079c00685e90002005431b86550126003c2078b530083205c20b87fa802b0034027800d002a367c13c8b37015234fc59c4015849617a400686d501261ae431281e7001e00042eb84470ff6200c1ae881501220104484848f05c20052020c0410676010a028c00f0bce189422e844703ce18dc02880790efe00ec115803e80a3117432e86d70c82156c392805080e705bc0f34001800201ca049c0010b1902460008ba2810f000414c4083800227da03cc001114901c600080d480df00043db404f800221c2021c001182901060008b80807f0004576403b80022d9200ac001176d003e00088fa801712540f340018002003c00a80410bb6002c06688bb101a00fc4648009007500fe01f8043001e000402085db019a005436e83f5013a079c3908519035a29f2020c16b001e01bc0bd8041009d01be000800f02d61b8469081e7002a010c15b809d105e425c01f872110a6074c19d8347162601ba007c00f002901be29f834715c5003e01f8043001e01c42a78079001e0adc41b872f0b6a0b1425f400f807e010c03c8bcb001e01bc04e400f8002316c01f804300f2024415b88311796024c10f800f0c661c8441b872f06ee1fac3ed8225013a0bbc19d809701061ccc56c81e70bb6021c0684093856e20c404e806f067602ec0af406f9a1e14fc23f806e8123010c4bf4087800218cc10740838fb62f2c255868b0d0e1c8453e8d1f0c52036c31f86730a7e021c42b407981460002021c043009f00fc390404382d6316c021804f17ba1de2027c043068207b44ae8910808700042f48a7c808301042a280008083000400791e5106e1cbc01f86e1009e34841fa804300821b740584043809e0004007910b054205b452e822f03fa1b844048d2123b60fd40d883f1043e12542a986f723ca20dc3c6803f18b604fc03c81cf0f2201040648193031a002c2fe806b00da32b44cf82631d4e39740e98043067607da03cc5f9018d013e000804f001d00060008abe80df143c2518720809b1d840f3402589e6015a000c0010125008609181e680030d0401082b71062201400085e71026088c1a08021056e20c44028813043e22fc1d680832272) (ReplayFast.packedGroup 6 0x1c6425e84b3014600740b3872306ae021405b80c3003e1834040401f82c2008c0028472803b021c04685070462007a00cc087001e002c05c80170dd60c9425c84bd0966005411e80a3094e1bd40008863039200ec00e8ccb0032091c310865f057a009441583830712295402f807504e6141c38c863501be1cd401c860d085610e42ee80bb01ca051a012c087045a0eac38c81bf0e72079200cc0870172005c375800b0146180c391400f810e002c05c84b3002e1bac007801d064a00fc05181c90dea12f400a823d004a08b438c89c9037e006200ec0530039009604380b9002e1bac007800107060aa45d6400f810e028c05c800b19ae005c37584b3002a08f400780b30012008c012838914aa141c003801e804b021c05c800b0966005c375800f0166028c66b8325017e09540048023002a02b403280c1097a08b401883b50cd603b41d581e51736141c28d814b012100660438017064a02e4051813b00161bac25e84b3002a08f411683ab0e3242fc39c80ed03c9003e0438017064a02e4051813b00161bac25c84bd0966005411e87f10032012400480e9001e008c11683ab0e3207944e480ec804722ec03e8236801f021c00b832501721bac00584b3014604ec00c8009002a12e402484bd047a022c02f800f000e17cc30680571232235c6cc817e801f021c00580b9002e0c94375800901e212cc1d18549001d006604380150016028c66b83c1046208f400c81f30a0e007e0c180ca8033021c00b832501721bac00584b30146335c00480e9002a12f409d83c3078208c400c842b097208f41bd91150b5e011400f808b0a0e1c6430685b90072061c2ee401f810e005c19280b90dd6002c25980a3001203a41e0813b047a08b45e4809a803301944e9800901be00dc38c4017810e0354005c0870172008c04381af014608f405c8015110a002400587010962010c2af8019071242fc4e48b9b008e009c3418005003e02f400b8c6a803f059c0ba803d005e02a200cc00b0c02021c00f80a3110a006200fc087017212ec2af80430e02221411e80a3018204ec300860308da11ac33d801f0c1a235a00fc4330102421a00bc669048e174c06380c50c1e0182005c087002a005c0608885003e028c00581cf023a18040b3846b007a0212005c087017208f400a90bf0182028c24b800b096a260c0b88087007a059c5de80bd18d610cc0404017810e22140518016803f028c6a980f9039d005604380b9014600ac442801f0dd600540608017801204cc3004015810e02e400f86eb110a00ac00b8451004a005434f907507e63b8200ac087002e114405c801f0dd622140158014804b3b3c83483f720c600560518167001201540a881330afe063c0618085007a00546018024802f021c00f88850056028c3f880171712101c3004017810e007c44287f103d202e4375802b047a028c0198535002e01344be8009004a1aac31087d700c6300c01e404d810e08f405180330a6a00ac0b3803d005615840c68c03039d005e043823d014600cc29a85610056005c0b3818f07f2063401ec09713ca0ff40534017802e00ca01bc0e9045900ce043802b047a01e40264017810e007c44280b90066002411e80a3005614d463580810fe20e2437580170222044c25a818d01d200dc1188b48806f01ec546807d0129005e0158561039e300c043856100562214051813d051e005a019c087047a028c05c802b0ac2007c29a8c6b016202041c483850dd6221409e85b7046200cc0e786991806068421e8017812e01bc0a080168067158425a8195089a32e437c806b01d2045c14082af045a28a452083551455007e04388850056028c4c081af10ea1a8400f803700660f840948d32806f021c0158875014603040bc8d32803f021c2b0802b035e1a840e78113003e078c1c68391038a186a00fc0871302221401980870ac200ac0d786a1039e260405c823d014601e429a80a31a66059c0c6801f00e100ae04385610ade021c05c84bd0966158405186f9110a035c375803d0056176c2dd8ccb011a30a402b80ab020a0ba2015c087007a02bc05c856101ae1bac05186f9097a1a44259823d005600dc02c80ef0882096408b8b890342016c03980fb18b608b407985e300ee0a0467a40778a6a146c3a2806d0101016e20d80a3011201dc0558b2680b318d401bc087007a02bc44286f90ac202e425e8691152e00dc3f281a30d02195c32c8092807b021c05c80d70dd612cc37c888501d2028c66b80af0ac204f425e803d00b20e3c05280070b7617e4013806b00b60eac1da801702820242052c087007a016405c80d70dd612cc37c888501d202bc2b080a3027a08f4015805b01362a5c05240af810e035c05c84bd0ac20e24068409b81360ed2052c087017215241d180d70dd6221437c84b301e2003a04dc3ab19ae005c057847f08c100f604380b901ae1bac25986f9110a03a40518561027a12f41c1838501de1c6411685f90079016604380b901ae1bac25986f9110a03a40518cd70ac204f425e823d008a001c2dd80a518da09e40138ac3071d011602c80e901463b5c06c809b1d4639ac73c89771dc23b1411a80e7119a114c0da829f1d2e12041cd804503fe0f5c1dc40a5810e028c66b8561027a001c03580a512ee3b845ef847f17cd036602c8ed71d4639ac73c89771dc2)) (q (ReplayFast.packedGroup 5 0xf74363805d017213dc3ec87e10fc60fac69d814302ad000e04380030002001405c852b001200d2001c40d0006002c1db80050a09002e0438001000a02e4295805d001a13dc29f88bf1006202c84b876707020f942578a4b16d22dd403686c30c76055420284cf0e0d000e0438001000a02e4295805d16fe2dc424383b718ba14fa000c0870172149404e800308fe000400586310c662b1420683b500da135c1188e968017021c05c8525013a000c23b8005081a026400383c916c229241188ab504fa01b45f24001810e02e4292809d000611dc206800509ee002c003800114922d645b0806d076e004c020808f13a2033c00d4013810e002c00380b90a4a0274001847700022d840028b59076e292427b89570fba0d7c43d8ab48003021c00580670016005400980870016000420680b90a4a027400284f7002e01b400c8b7513c61e6c1db801b83aa182a00cc00509fe021c05c8525013a103427b83b70842255c3ee835f10f626f200bc0870016000405c8525013a10340028a4b14b210844d74015810e001400580070002103405c8525013a2db45cc89d90842004e02080a10051002e04380b90a4a0274001847f081a001417383b516e201b400a8b950026002c1d683ef002e1dcc40880410191005e41185bb0ac613c40ad4013810e02e4292809d00060b9c3f083eb0b26021c05c8525013a000c23f840d09ee00140094015810e02e4292809d000611fc0028b71076e002c3ee835f0621004e3b989df03aa055a005c087017213dc00284af12ae008440340038012021c4428087002602e400184e509ba005452880170016294a00bc0870a7e02e4292809d002600545288007076a000c1ca80051496138426e840d09ee18e42ec89891096207c20587db00a220444ab800f0509005600183950a7e021c002801314960edc05c800309c2137420684f7118222fc244880b01060f9402787bf135d004e50a840c801725f423d4003881a285420680030015003e0028a4b076e0ec452885bb1491002e7de8a8f1dc1000e007800b031a0654043800b03d205ec3688885035e3e347888fa51486076c1c4905920460bdc0018fff0426404a007c0130819002e2068a15000a04641428f5c800b021c00c800f0172005c3758325001612e425980150146001407a837d01ee04e409d802d003622ec05f80ad0182002412786df0e46015c12381590cd20a443188448800b021c00c800f001602e400b86eb064a12e425e84b3002a08f400e8389217e272405a87f1001225f4011800500ae091c1168669057a0eac507804903c900760438019001e002c05c80170dd60c9425e8015047a) (q (ReplayFast.packedGroup 4 0x2c62d828d001a001c55f4011800a2f2a006c00314f9002e02580008007000419d815f0022002c0028003001a3432008c00b000a298c00040038006017400940038006002e000800b020e003a006c47f1429002e0438001068e02e40058009064a13dc008800d1076004c1d58585128e24fc4a6848705be12ac45787dd12921cbc2dd894b1992250a009cc5b00da00540098a14802b001408c8e6a8027021c05c883b001200142ae8e6b10c2087405e809f0869004604e847f001e00041a3833b142a28aa005c087110a002a007c1730001002e04381af0da20004005833b068e2b62005c0051796000419d800102be03345654003800a034c000c0870002001405c840d0a56017400181190c9e2ba4001c087081a000400280b90a56000c0f6855d001646b43ac80690a8e22f40e6800f1a6610d4068400f800a11ac2bf858b10c22ab2005c0870002001405c852b0aba0c9409e81ed081a000c30688611a5a08743004003810e000400280b90006158c206852b03da002c1928009027a16ec04f8231133e2a0c00780fd00fe0782005c08700d2004442f4003810e002c001800108c618cc44286a311bd002e002850515ee00043aa840d00da257c0438001000a02e4295855b00ba0464206800307ba002c44089d90c66110c732400b810e) (ReplayFast.packedGroup 1 0xd0404380090006000400385b4800308c400280090232000400583ed1e71002e00488c500010026043800b00120a24006400b810e0044000800f020e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33846 : (runProg 6 (evenMask 217) (s33846,get4 s33846 0) p33846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h68 h76 h84 h86 h90 h93 h100 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s33846 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7627,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4978 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1836 36),(R Z5542 u93 93),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2611,(R Z6584 u104 104),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4123 u84 84) u86 86),(R (R Z7838 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z5151 u84 84),Z1079,Z1079⟩,⟨(R u36 Z2048 36),(R Z5807 u117 117),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z6783 u28 28) u68 68),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z440,Z4669,Z440,Z440⟩,⟨Z1368,(R (R Z5288 u86 86) u117 117),Z1368,Z1368⟩,⟨(R u36 Z2247 36),Z6104,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u126 Z3207 126),(R (R Z6957 u52 52) u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4862 u76 76),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1614,(R Z5388 u90 90),Z1614,Z1614⟩,⟨Z2417,Z6352,Z2417,Z2417⟩,⟨Z3498,(R Z7267 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R (R Z7716 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z866,(R Z5051 u117 117),Z866,Z866⟩,⟨Z1902,(R (R Z5568 u93 93) u117 117),Z1902,Z1902⟩,⟨(R Z2663 u116 116),Z6640,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4221 u86 86),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1148 7),(R Z5182 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z5845,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),(R Z6815 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z497,(R Z4742 u76 76),Z497,Z497⟩,⟨Z1392,(R Z5316 u90 90),Z1392,Z1392⟩,⟨Z2269,Z6176,Z2269,Z2269⟩,⟨Z3320,(R (R Z7066 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z703 u94 94),(R Z4888 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5411 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2443,Z6404,Z2443,Z2443⟩,⟨Z3551,Z7370,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R (R Z7759 u28 28) u104 104),(R u1 Z41 1)⟩,⟨Z926,(R (R Z5072 u84 84) u86 86),Z926,Z926⟩,⟨Z1969,Z5636,Z1969,Z1969⟩,⟨Z2831,Z6692,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z331 71),(R Z4316 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,(R (R Z5203 u86 86) u90 90),Z1197,Z1197⟩,⟨Z2185,(R Z5972 u68 68),Z2185,Z2185⟩,⟨(R u57 Z3022 57),(R (R Z6851 u68 68) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,(R (R (R Z4770 u76 76) u86 86) u93 93),Z548,Z548⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5338 u90 90) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2334,Z6240,Z2334,Z2334⟩,⟨Z3373,(R (R Z7116 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),(R Z4927 u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,Z5442,Z1755,Z1755⟩,⟨(R Z2479 u64 64),Z6464,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3654,(R (R Z7486 u52 52) u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4014 u76 76),Z7799,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5102 u84 84) u93 93),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z5766,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2869,(R Z6733 u68 68),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z368 71),Z4450,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R (R Z5230 u86 86) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2222,Z6036,Z2222,Z2222⟩,⟨Z3071,(R (R (R (R Z6876 u52 52) u68 68) u104 104) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z618,(R Z4812 u76 76),Z618,Z618⟩,⟨Z1579,(R Z5367 u90 90),Z1579,Z1579⟩,⟨(R u126 Z2393 126),Z6296,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R (R Z7170 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z784,(R Z4950 u90 90),Z784,Z784⟩,⟨Z1805,Z5492,Z1805,Z1805⟩,⟨(R u121 Z2547 121),Z6524,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3715,(R (R (R Z7559 u52 52) u104 104) u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3780,Z7637,(R u1 Z10 1)⟩,⟨(R u1 Z828 1),Z5015,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5550 u93 93),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2633,(R (R Z6596 u52 52) u116 116),Z2633,Z2633⟩⟩,⟨⟨Z269,(R Z4130 u84 84),(R (R (R Z7848 u52 52) u104 104) u116 116),Z269⟩,⟨(R u30 Z1087 30),(R Z5165 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2941 57),(R Z6790 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,(R Z4710 u117 117),Z459,Z459⟩,⟨Z1373,(R Z5295 u86 86),Z1373,Z1373⟩,⟨(R u36 Z2251 36),Z6116,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6980 u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4866 u76 76),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1649,(R Z5396 u90 90),Z1649,Z1649⟩,⟨Z2426,(R Z6362 u28 28),Z2426,Z2426⟩,⟨Z3505,(R (R Z7276 u52 52) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R (R Z7732 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z879,(R (R Z5058 u84 84) u86 86),Z879,Z879⟩,⟨(R Z1923 u117 117),(R Z5578 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6652,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4256 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R (R Z5187 u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5853 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2960 121),(R Z6831 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z515,(R Z4749 u76 76),Z515,Z515⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5325 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2289 u100 100),Z6192,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3324,(R Z7077 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4900 u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R Z5417 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,Z6420,Z2449,Z2449⟩,⟨Z3572,(R (R Z7409 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R (R (R Z7764 u28 28) u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z942,(R (R Z5077 u84 84) u90 90),Z942,Z942⟩,⟨(R Z1974 u104 104),Z5715,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2837,(R (R Z6704 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z335 7),Z4334,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1206,(R (R Z5207 u86 86) u90 90),Z1206,Z1206⟩,⟨Z2196,(R Z5984 u68 68),Z2196,Z2196⟩,⟨(R u57 Z3033 57),(R (R Z6858 u68 68) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z555,(R (R Z4778 u76 76) u86 86),Z555,Z555⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5343 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2344,(R Z6256 u28 28),Z2344,Z2344⟩,⟨Z3382,(R Z7133 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),(R Z4935 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1759 u100 100),Z5463,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2493,Z6480,Z2493,Z2493⟩,⟨Z3666,(R (R Z7499 u52 52) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4026 u76 76),(R (R (R Z7810 u52 52) u104 104) u116 116),(R u36 Z159 36)⟩,⟨Z1032,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1032,Z1032⟩,⟨(R u71 Z2019 71),Z5777,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2875 u117 117),(R Z6744 u68 68),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4542,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5234 u86 86) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2233,Z6052,Z2233,Z2233⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z6883 u52 52) u68 68) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z625,(R (R (R Z4822 u76 76) u93 93) u117 117),Z625,Z625⟩,⟨Z1588,(R Z5373 u90 90),Z1588,Z1588⟩,⟨Z2402,(R Z6310 u28 28),Z2402,Z2402⟩,⟨Z3439,Z7198,Z3439,Z3439⟩⟩,⟨⟨Z798,Z4960,Z798,Z798⟩,⟨(R Z1815 u100 100),Z5502,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6536 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3733,Z7584,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R Z7648 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z5020,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R (R Z5555 u93 93) u117 117),Z1885,Z1885⟩,⟨Z2652,(R Z6612 u104 104),Z2652,Z2652⟩⟩,⟨⟨Z291,(R Z4162 u84 84),Z291,Z291⟩,⟨(R u7 Z1132 7),(R Z5169 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),Z5829,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6797 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z473,(R (R Z4733 u76 76) u84 84),Z473,Z473⟩,⟨Z1378,(R (R Z5303 u86 86) u117 117),Z1378,Z1378⟩,⟨Z2255,(R Z6132 u28 28),Z2255,Z2255⟩,⟨Z3257,(R (R (R Z7029 u52 52) u104 104) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z682,(R Z4871 u76 76),Z682,Z682⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5401 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2433,Z6376,Z2433,Z2433⟩,⟨Z3519,(R (R Z7290 u52 52) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R Z7742 u28 28),(R u65 Z33 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z5063 u84 84) u86 86),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5583 u93 93) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),(R (R Z6666 u52 52) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4274 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5194 u86 86) u90 90) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2163,(R Z5859 u117 117),Z2163,Z2163⟩,⟨(R u121 Z2964 121),(R (R (R Z6837 u52 52) u68 68) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z535,(R (R (R Z4754 u76 76) u84 84) u93 93),Z535,Z535⟩,⟨(R u30 Z1450 30),(R (R Z5330 u90 90) u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6212,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3337,Z7083,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4907 u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1723 36),(R Z5423 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2453,Z6436,Z2453,Z2453⟩,⟨Z3611,(R Z7463 u104 104),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3974 u76 76),(R Z7771 u104 104),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z5082 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),Z5741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2849,(R Z6713 u68 68),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z339 7),(R Z4390 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5221 u86 86),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2209,(R Z6004 u68 68),Z2209,Z2209⟩,⟨(R u121 Z3047 121),(R (R Z6864 u68 68) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z564,(R (R Z4790 u76 76) u90 90),Z564,Z564⟩,⟨Z1557,(R (R Z5348 u90 90) u117 117),Z1557,Z1557⟩,⟨(R u126 Z2377 126),Z6272,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7153 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z758,(R Z4941 u90 90),Z758,Z758⟩,⟨Z1763,Z5474,Z1763,Z1763⟩,⟨(R (R Z2506 u104 104) u128 128),Z6492,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3674,Z7513,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z194,(R Z4046 u76 76),(R Z7823 u104 104),Z194⟩,⟨Z1047,(R Z5121 u84 84),Z1047,Z1047⟩,⟨(R Z2024 u104 104),(R Z5783 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2888,(R Z6757 u68 68),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),Z4595,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5268 u86 86),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2239,Z6068,Z2239,Z2239⟩,⟨(R Z3120 u128 128),Z6905,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4837 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1600 u93 93),(R Z5379 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2406,Z6324,Z2406,Z2406⟩,⟨Z3447,(R (R Z7213 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z805 u76 76),(R Z4966 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u36 Z1820 36),(R Z5512 u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6552 u28 28) u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3754,(R Z7594 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5038 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z5559 u93 93),Z1895,Z1895⟩,⟨Z2659,Z6628,Z2659,Z2659⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4191 u86 86) u90 90),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u7 Z1141 7),(R Z5176 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z5834 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),(R Z6810 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4737 u76 76) u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1388,(R (R Z5308 u86 86) u117 117),Z1388,Z1388⟩,⟨(R u36 Z2259 36),(R Z6152 u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R Z3261 u128 128),Z7049,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z693,(R Z4882 u76 76),Z693,Z693⟩,⟨(R u1 Z1675 1),(R Z5407 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2438,Z6392,Z2438,Z2438⟩,⟨Z3546,Z7309,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R Z7750 u28 28),(R u1 Z37 1)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z5068 u84 84) u86 86),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1956,Z5616,Z1956,Z1956⟩,⟨Z2826,(R Z6680 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z327 71),(R Z4294 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,(R (R Z5199 u86 86) u90 90),Z1177,Z1177⟩,⟨Z2173,(R Z5956 u68 68),Z2173,Z2173⟩,⟨Z3018,(R (R Z6845 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4765 u76 76) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5334 u90 90) u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2310,(R (R Z6226 u52 52) u116 116),Z2310,Z2310⟩,⟨Z3353,(R (R Z7093 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R Z4919 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5430 u93 93),Z1729,Z1729⟩,⟨Z2463,Z6448,Z2463,Z2463⟩,⟨Z3645,(R (R Z7472 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3986 u76 76) u90 90),(R (R (R Z7789 u52 52) u104 104) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,(R (R Z5087 u84 84) u90 90),Z971,Z971⟩,⟨(R u7 Z1990 7),(R Z5749 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,(R Z6719 u68 68),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4408 u93 93) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1233 u84 84),(R (R Z5226 u86 86) u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2216,(R Z6020 u68 68),Z2216,Z2216⟩,⟨(R u121 Z3057 121),(R Z6870 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,(R (R Z4796 u76 76) u90 90),Z599,Z599⟩,⟨Z1569,(R Z5363 u90 90),Z1569,Z1569⟩,⟨(R u126 Z2386 126),(R (R Z6286 u52 52) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R (R Z7161 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z779,(R Z4946 u90 90),Z779,Z779⟩,⟨(R u36 Z1768 36),Z5481,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u57 Z2518 57),Z6508,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R Z7527 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4082,(R (R Z7828 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R Z5138 u84 84),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨(R u36 Z2042 36),Z5795,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2908,(R (R (R Z6762 u52 52) u68 68) u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),(R Z4636 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,(R Z5278 u86 86),Z1361,Z1361⟩,⟨Z2243,Z6092,Z2243,Z2243⟩,⟨(R u126 Z3197 126),(R Z6927 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4856 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1605 u93 93),(R Z5383 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2412,Z6340,Z2412,Z2412⟩,⟨Z3471,(R Z7253 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z809 u76 76),(R Z4974 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u36 Z1827 36),(R Z5519 u93 93),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2605,(R (R (R Z6564 u28 28) u52 52) u116 116),Z2605,Z2605⟩,⟨Z3759,(R Z7607 u104 104),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R (R Z7628 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4981,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5544 u93 93),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R Z2612 u116 116),Z6588,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z247,(R (R Z4124 u84 84) u86 86),(R Z7843 u104 104),Z247⟩,⟨(R u30 Z1081 30),(R Z5155 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2054,Z5810,Z2054,Z2054⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6786 u68 68),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z452,Z4671,Z452,Z452⟩,⟨Z1369,(R Z5289 u86 86),Z1369,Z1369⟩,⟨Z2248,Z6108,Z2248,Z2248⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z6969 u52 52) u116 116),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z657,(R Z4863 u76 76),Z657,Z657⟩,⟨Z1637,(R Z5389 u90 90),Z1637,Z1637⟩,⟨Z2418,Z6354,Z2418,Z2418⟩,⟨Z3500,(R (R Z7270 u52 52) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R (R (R Z7725 u52 52) u104 104) u116 116),(R u65 Z26 65)⟩,⟨Z873,(R Z5053 u117 117),Z873,Z873⟩,⟨(R Z1920 u117 117),(R Z5571 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2664 u116 116),Z6644,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4240 u86 86) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),Z5846,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),(R (R (R Z6816 u52 52) u68 68) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z499,(R Z4745 u76 76),Z499,Z499⟩,⟨Z1393,(R Z5318 u90 90),Z1393,Z1393⟩,⟨Z2271,Z6180,Z2271,Z2271⟩,⟨Z3321,(R Z7072 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z704 u94 94),(R Z4893 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z6408,Z2444,Z2444⟩,⟨Z3564,(R (R Z7375 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R (R Z7760 u28 28) u104 104),(R u1 Z42 1)⟩,⟨Z938,(R (R Z5073 u84 84) u90 90),Z938,Z938⟩,⟨(R Z1971 u104 104),(R Z5647 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2833,(R (R Z6694 u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z332 71),Z4318,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1200,(R (R (R Z5204 u86 86) u90 90) u117 117),Z1200,Z1200⟩,⟨Z2187,(R Z5974 u68 68),Z2187,Z2187⟩,⟨(R u57 Z3030 57),(R Z6853 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z550,(R (R Z4773 u76 76) u86 86),Z550,Z550⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5339 u90 90) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2336,Z6244,Z2336,Z2336⟩,⟨Z3375,Z7124,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),(R Z4929 u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,Z5454,Z1756,Z1756⟩,⟨(R (R Z2480 u46 46) u64 64),Z6468,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3656,Z7489,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4018 u76 76),(R (R Z7801 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5105 u84 84) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z5769,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2872 u117 117),(R (R Z6738 u28 28) u68 68),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4467,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u57 Z1248 57),(R (R (R Z5231 u86 86) u93 93) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2223,Z6040,Z2223,Z2223⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6878 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4816 u76 76) u93 93),Z620,Z620⟩,⟨Z1584,(R Z5370 u90 90),Z1584,Z1584⟩,⟨(R u126 Z2394 126),Z6300,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R (R Z7172 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z787,(R Z4951 u90 90),Z787,Z787⟩,⟨Z1808,Z5493,Z1808,Z1808⟩,⟨(R u121 Z2548 121),(R (R Z6526 u52 52) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3716,(R (R Z7562 u52 52) u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3782,(R Z7638 u104 104),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R Z5017 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5551 u93 93),Z1871,Z1871⟩,⟨(R Z2634 u52 52),Z6600,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,(R Z4138 u84 84),(R (R Z7849 u52 52) u116 116),Z270⟩,⟨Z1088,(R Z5166 u84 84),Z1088,Z1088⟩,⟨(R u57 Z2091 57),Z5822,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2945 57),(R (R (R Z6791 u52 52) u68 68) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,(R Z4716 u117 117),Z460,Z460⟩,⟨Z1374,(R Z5297 u86 86),Z1374,Z1374⟩,⟨Z2252,Z6120,Z2252,Z2252⟩,⟨(R (R Z3234 u61 61) u64 64),Z6988,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4867 u76 76),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5397 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2427,(R Z6364 u28 28),Z2427,Z2427⟩,⟨Z3510,(R Z7284 u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z7737 u28 28),(R u65 Z30 65)⟩,⟨Z882,(R (R (R Z5059 u84 84) u86 86) u93 93),Z882,Z882⟩,⟨Z1924,(R Z5579 u93 93),Z1924,Z1924⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6656 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4259 u90 90) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R Z5189 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5854,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),(R Z6832 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z517,(R Z4750 u76 76),Z517,Z517⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5326 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6196 u28 28),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3326,Z7078,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),(R Z4903 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),(R Z5418 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2450,Z6424,Z2450,Z2450⟩,⟨Z3574,(R (R Z7421 u52 52) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3895 u76 76),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z67 65)⟩,⟨Z943,(R (R Z5078 u84 84) u90 90),Z943,Z943⟩,⟨Z1975,Z5724,Z1975,Z1975⟩,⟨Z2838,Z6708,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z336 7),Z4342,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1207,(R (R Z5208 u86 86) u93 93),Z1207,Z1207⟩,⟨Z2198,(R Z5988 u68 68),Z2198,Z2198⟩,⟨(R u57 Z3034 57),(R Z6859 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z557,(R (R (R Z4780 u76 76) u86 86) u117 117),Z557,Z557⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5344 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2345,Z6260,Z2345,Z2345⟩,⟨Z3384,(R Z7134 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z749 71),(R Z4936 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),Z5464,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6484,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3670,Z7503,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4030 u76 76),(R (R Z7813 u52 52) u116 116),(R u36 Z160 36)⟩,⟨Z1038,(R (R Z5112 u84 84) u93 93),Z1038,Z1038⟩,⟨(R u71 Z2021 71),(R Z5779 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2876,(R (R (R Z6746 u52 52) u68 68) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z398 1),Z4562,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1293 30),(R Z5241 u86 86),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2236,Z6056,Z2236,Z2236⟩,⟨Z3107,Z6894,Z3107,Z3107⟩⟩,⟨⟨Z626,(R (R Z4824 u76 76) u93 93),Z626,Z626⟩,⟨Z1589,(R Z5375 u90 90),Z1589,Z1589⟩,⟨Z2403,(R Z6312 u28 28),Z2403,Z2403⟩,⟨Z3443,(R (R Z7200 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z799,(R Z4962 u117 117),Z799,Z799⟩,⟨(R Z1816 u100 100),(R Z5505 u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6542 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3735,(R (R Z7586 u52 52) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R (R (R Z7680 u52 52) u104 104) u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5028,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z5556 u93 93),Z1888,Z1888⟩,⟨Z2655,Z6616,Z2655,Z2655⟩⟩,⟨⟨(R Z294 u86 86),(R Z4168 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u7 Z1135 7),(R Z5170 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),Z5830,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2949 121),(R Z6798 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z484,(R (R Z4734 u76 76) u86 86),Z484,Z484⟩,⟨Z1379,(R Z5304 u86 86),Z1379,Z1379⟩,⟨(R u36 Z2256 36),Z6136,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3258 u128 128),(R (R Z7032 u52 52) u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z683,(R Z4874 u76 76),Z683,Z683⟩,⟨Z1659,(R Z5402 u90 90),Z1659,Z1659⟩,⟨Z2434,Z6380,Z2434,Z2434⟩,⟨Z3522,Z7300,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7745 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5065 u84 84) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5585 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),(R (R Z6668 u52 52) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4284 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R Z5195 u86 86) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,Z5861,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6841 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z538,(R (R Z4758 u76 76) u84 84),Z538,Z538⟩,⟨(R u30 Z1455 30),(R (R Z5331 u90 90) u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6216 u104 104),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3341,Z7084,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),(R Z4911 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1724 36),(R Z5425 u93 93),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,⟨Z3613,(R (R Z7466 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3978 u76 76) u84 84),(R (R Z7774 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R (R Z5083 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),Z5744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2850,(R Z6715 u68 68),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z340 7),(R Z4392 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z5222 u86 86) u93 93),(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z2210,(R Z6008 u68 68),Z2210,Z2210⟩,⟨(R u121 Z3048 121),(R Z6865 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4792 u76 76) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1560,(R Z5349 u90 90),Z1560,Z1560⟩,⟨(R u126 Z2380 126),(R Z6276 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,Z7154,Z3390,Z3390⟩⟩,⟨⟨Z770,(R Z4942 u90 90),Z770,Z770⟩,⟨(R Z1764 u100 100),Z5476,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2507,(R Z6496 u28 28),Z2507,Z2507⟩,⟨Z3675,Z7518,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4058 u90 90),(R Z7824 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R Z5123 u84 84) u117 117),Z1049,Z1049⟩,⟨(R u36 Z2035 36),(R Z5785 u117 117),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6759 u68 68) u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4602,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5270 u86 86),Z1341,Z1341⟩,⟨Z2240,Z6076,Z2240,Z2240⟩,⟨(R (R Z3123 u116 116) u128 128),Z6906,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z647,(R Z4849 u76 76),Z647,Z647⟩,⟨(R Z1601 u93 93),(R Z5380 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2407,Z6328,Z2407,Z2407⟩,⟨Z3449,Z7224,Z3449,Z3449⟩⟩,⟨⟨(R Z806 u76 76),(R Z4969 u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u36 Z1822 36),(R Z5513 u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2592,(R Z6554 u28 28),Z2592,Z2592⟩,⟨Z3756,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,Z7705,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z5041,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R (R Z5562 u93 93) u117 117),Z1897,Z1897⟩,⟨(R Z2660 u116 116),Z6632,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4192 u86 86) u90 90),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u7 Z1143 7),(R Z5177 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),Z5836,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2953 121),(R Z6811 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4738 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1389,(R (R Z5309 u86 86) u117 117),Z1389,Z1389⟩,⟨(R u36 Z2260 36),Z6160,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3317,(R (R Z7051 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z699 u94 94),(R Z4884 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5408 u90 90) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,(R (R Z6394 u52 52) u116 116),Z2439,Z2439⟩,⟨Z3547,(R Z7354 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R Z7751 u28 28),(R u1 Z38 1)⟩,⟨Z917,(R (R (R Z5069 u84 84) u86 86) u117 117),Z917,Z917⟩,⟨Z1957,(R Z5628 u117 117),Z1957,Z1957⟩,⟨Z2827,(R (R (R Z6682 u52 52) u104 104) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4298 u90 90) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z5200 u86 86) u90 90),Z1182,Z1182⟩,⟨Z2175,(R Z5960 u68 68),Z2175,Z2175⟩,⟨(R u57 Z3019 57),(R (R (R (R Z6846 u28 28) u52 52) u68 68) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4767 u76 76) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5335 u90 90) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6228 u52 52) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3355,(R (R Z7105 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z733 71),(R Z4920 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z5435,Z1743,Z1743⟩,⟨Z2472,Z6452,Z2472,Z2472⟩,⟨Z3647,(R Z7474 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3990 u76 76),(R (R Z7792 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R (R Z5088 u84 84) u93 93),Z973,Z973⟩,⟨(R u7 Z1992 7),Z5752,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2859,(R Z6720 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z344 7),(R Z4416 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z5227 u86 86) u93 93),(R (R Z1234 u84 84) u86 86),(R (R Z1234 u84 84) u86 86)⟩,⟨Z2217,(R (R (R Z6022 u52 52) u68 68) u116 116),Z2217,Z2217⟩,⟨(R u121 Z3058 121),(R (R (R Z6872 u52 52) u68 68) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z606,(R (R Z4797 u76 76) u90 90),Z606,Z606⟩,⟨Z1574,(R Z5364 u90 90),Z1574,Z1574⟩,⟨(R u126 Z2388 126),(R (R Z6288 u52 52) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z7163 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z780,(R Z4947 u90 90),Z780,Z780⟩,⟨(R u36 Z1771 36),Z5486,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u121 Z2535 121),Z6512,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4105 u117 117),(R (R Z7830 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5142 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u36 Z2043 36),Z5797,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6764 u68 68),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4648,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R Z5279 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u36 Z2244 36),(R (R Z6094 u52 52) u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u126 Z3198 126),Z6939,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z652,(R Z4858 u76 76),Z652,Z652⟩,⟨Z1606,(R Z5384 u90 90),Z1606,Z1606⟩,⟨Z2413,(R (R Z6342 u52 52) u116 116),Z2413,Z2413⟩,⟨Z3472,(R Z7254 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4975 u93 93) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1829 36),(R Z5520 u93 93),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2607 u116 116),Z6572,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3760,(R Z7613 u104 104),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R (R Z7630 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z825 1),Z5002,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R Z5547 u93 93) u117 117),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2613,Z6592,Z2613,Z2613⟩⟩,⟨⟨Z267,(R (R Z4126 u84 84) u90 90),(R (R (R Z7844 u52 52) u104 104) u116 116),Z267⟩,⟨Z1082,(R Z5158 u84 84),Z1082,Z1082⟩,⟨Z2083,(R Z5813 u117 117),Z2083,Z2083⟩,⟨(R u57 Z2939 57),(R (R Z6788 u68 68) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z453,Z4682,Z453,Z453⟩,⟨Z1370,(R Z5292 u86 86),Z1370,Z1370⟩,⟨Z2249,Z6112,Z2249,Z2249⟩,⟨Z3231,Z6976,Z3231,Z3231⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4864 u76 76) u117 117),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1638,(R Z5390 u90 90),Z1638,Z1638⟩,⟨Z2423,Z6356,Z2423,Z2423⟩,⟨Z3501,(R Z7273 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R (R Z7728 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z875,Z5056,Z875,Z875⟩,⟨(R Z1921 u117 117),(R Z5575 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2665,(R (R Z6646 u52 52) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),(R Z4248 u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5184 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,(R Z5849 u117 117),Z2131,Z2131⟩,⟨(R u121 Z2958 121),(R Z6818 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z503,(R (R Z4747 u76 76) u117 117),Z503,Z503⟩,⟨Z1427,(R Z5321 u90 90),Z1427,Z1427⟩,⟨Z2274,Z6184,Z2274,Z2274⟩,⟨Z3322,Z7074,Z3322,Z3322⟩⟩,⟨⟨Z705,(R (R Z4894 u76 76) u117 117),Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R Z5414 u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2446,(R Z6412 u28 28),Z2446,Z2446⟩,⟨Z3568,(R (R (R Z7390 u52 52) u104 104) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R u1 Z43 1)⟩,⟨Z940,(R (R (R Z5074 u84 84) u90 90) u93 93),Z940,Z940⟩,⟨(R Z1972 u104 104),(R Z5649 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2834,(R (R Z6696 u52 52) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z333 71),Z4319,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,(R (R Z5205 u86 86) u90 90),Z1203,Z1203⟩,⟨Z2188,(R Z5976 u68 68),Z2188,Z2188⟩,⟨(R u57 Z3031 57),(R (R (R Z6854 u52 52) u68 68) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z551,(R (R Z4774 u76 76) u86 86),Z551,Z551⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5341 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2339,Z6248,Z2339,Z2339⟩,⟨Z3376,(R (R Z7126 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),(R Z4931 u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,Z5455,Z1757,Z1757⟩,⟨Z2481,Z6472,Z2481,Z2481⟩,⟨Z3658,Z7492,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4022 u76 76),(R (R Z7806 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R (R Z5107 u84 84) u93 93),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z5771,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2873 u117 117),(R Z6741 u68 68),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z387,Z4524,Z387,Z387⟩,⟨(R u121 Z1276 121),(R (R Z5232 u86 86) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z6044,Z2224,Z2224⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z6879 u52 52) u68 68) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4818 u76 76) u93 93),Z621,Z621⟩,⟨Z1585,(R Z5371 u90 90),Z1585,Z1585⟩,⟨Z2396,Z6304,Z2396,Z2396⟩,⟨Z3433,(R Z7192 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z788,(R Z4952 u93 93),Z788,Z788⟩,⟨(R Z1813 u100 100),(R Z5499 u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2556 u117 117),(R (R Z6528 u52 52) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3719,(R (R Z7564 u52 52) u116 116),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,Z7639,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z5018,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1877,(R Z5552 u93 93),Z1877,Z1877⟩,⟨(R Z2635 u52 52),Z6602,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z284,(R Z4150 u84 84),Z284,Z284⟩,⟨(R u30 Z1090 30),(R Z5167 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2093 57),Z5827,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2946 57),(R Z6794 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z461,(R Z4719 u117 117),Z461,Z461⟩,⟨Z1375,(R Z5301 u86 86),Z1375,Z1375⟩,⟨(R u36 Z2253 36),Z6124,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3254,(R (R Z6990 u52 52) u116 116),Z3254,Z3254⟩⟩,⟨⟨Z679,(R Z4868 u76 76),Z679,Z679⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5399 u90 90) u117 117),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2428,Z6368,Z2428,Z2428⟩,⟨Z3512,(R (R (R Z7285 u52 52) u104 104) u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z885,(R (R Z5060 u84 84) u86 86),Z885,Z885⟩,⟨Z1925,(R Z5580 u93 93),Z1925,Z1925⟩,⟨(R (R Z2744 u54 54) u61 61),Z6660,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4260 u90 90) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5191 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5856,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),(R (R Z6834 u68 68) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z518,(R (R (R Z4751 u76 76) u84 84) u86 86),Z518,Z518⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5327 u90 90) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2291 u76 76),Z6200,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3328,Z7079,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4904 u84 84) u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z5421 u93 93),Z1712,Z1712⟩,⟨Z2451,Z6428,Z2451,Z2451⟩,⟨Z3609,(R (R Z7459 u52 52) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3903 u84 84),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z958,(R (R Z5079 u84 84) u90 90),Z958,Z958⟩,⟨(R Z1976 u104 104),Z5731,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2839,(R (R Z6710 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z337 7),Z4350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1217,(R Z5216 u86 86),Z1217,Z1217⟩,⟨Z2200,(R (R Z5990 u28 28) u68 68),Z2200,Z2200⟩,⟨(R u121 Z3045 121),(R Z6860 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z559,(R (R Z4783 u76 76) u86 86),Z559,Z559⟩,⟨Z1553,(R Z5345 u90 90),Z1553,Z1553⟩,⟨Z2346,Z6264,Z2346,Z2346⟩,⟨Z3385,(R (R Z7143 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4938 u90 90) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u100 100),Z5466,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2503 u128 128),(R (R Z6486 u52 52) u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3671,Z7508,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4038 u76 76),(R (R Z7815 u52 52) u116 116),(R u36 Z161 36)⟩,⟨Z1044,(R (R Z5113 u84 84) u93 93),Z1044,Z1044⟩,⟨(R u71 Z2022 71),Z5780,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2877 u117 117),(R (R Z6754 u28 28) u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4590,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1294 30),(R Z5266 u86 86),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2237,Z6060,Z2237,Z2237⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6899 u52 52) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z629,(R (R Z4825 u76 76) u93 93),Z629,Z629⟩,⟨Z1597,(R Z5376 u90 90),Z1597,Z1597⟩,⟨Z2404,Z6316,Z2404,Z2404⟩,⟨Z3445,Z7203,Z3445,Z3445⟩⟩,⟨⟨Z800,Z4964,Z800,Z800⟩,⟨Z1817,Z5506,Z1817,Z1817⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6544 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3737,(R Z7590 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R (R Z7683 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R Z5032 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z5557 u93 93),Z1893,Z1893⟩,⟨Z2657,Z6620,Z2657,Z2657⟩⟩,⟨⟨Z295,(R Z4170 u84 84),Z295,Z295⟩,⟨(R u7 Z1137 7),(R Z5171 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z5831,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2950 121),(R Z6802 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4735 u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1384,(R Z5306 u86 86),Z1384,Z1384⟩,⟨(R u36 Z2257 36),Z6144,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R Z3259 u128 128),(R Z7043 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z689,(R Z4875 u76 76),Z689,Z689⟩,⟨(R u1 Z1672 1),(R Z5405 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2435,(R Z6384 u104 104),Z2435,Z2435⟩,⟨Z3524,(R Z7302 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R (R (R Z7746 u28 28) u52 52) u116 116),Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5066 u84 84) u86 86),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5610,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2821 u86 86) u117 117),Z6672,(R (R Z2821 u86 86) u117 117),(R (R Z2821 u86 86) u117 117)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4288 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z5197 u86 86) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,Z5867,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6842 u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4762 u76 76) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1458,(R (R Z5332 u90 90) u93 93),Z1458,Z1458⟩,⟨Z2295,Z6220,Z2295,Z2295⟩,⟨Z3351,Z7087,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R Z4915 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1725 36),(R (R Z5427 u93 93) u117 117),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2459,(R (R Z6442 u52 52) u116 116),Z2459,Z2459⟩,⟨Z3620,(R Z7469 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z3979 u76 76) u84 84),(R Z7777 u104 104),(R Z87 u68 68)⟩,⟨(R Z968 u84 84),(R (R Z5085 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),Z5746,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2856,(R Z6716 u68 68),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z341 7),(R Z4396 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5224 u86 86) u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2212,(R (R Z6012 u68 68) u104 104),Z2212,Z2212⟩,⟨(R u121 Z3055 121),(R Z6866 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4793 u76 76) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1566,(R Z5350 u90 90),Z1566,Z1566⟩,⟨(R u126 Z2382 126),Z6280,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,(R (R Z7156 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z771,(R Z4943 u90 90),Z771,Z771⟩,⟨Z1765,Z5479,Z1765,Z1765⟩,⟨(R u57 Z2509 57),Z6500,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,(R (R Z7520 u52 52) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4060 u90 90),(R (R (R Z7825 u52 52) u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z5124 u84 84),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u36 Z2036 36),Z5787,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6760 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4603,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R Z5271 u86 86),Z1355,Z1355⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6918,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4850 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1602 u93 93),(R Z5381 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2409,(R Z6332 u104 104),Z2409,Z2409⟩,⟨Z3469,Z7227,Z3469,Z3469⟩⟩,⟨⟨(R Z807 u76 76),(R Z4970 u93 93),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u36 Z1823 36),(R (R Z5517 u93 93) u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2593,(R Z6560 u28 28),Z2593,Z2593⟩,⟨Z3757,(R (R Z7603 u52 52) u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R Z7707 u104 104),(R u65 Z22 65)⟩,⟨Z859,Z5046,Z859,Z859⟩,⟨Z1898,(R Z5563 u93 93),Z1898,Z1898⟩,⟨(R Z2661 u116 116),(R Z6634 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4199 u86 86) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5178 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),Z5837,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2954 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4740 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1390,(R Z5311 u86 86),Z1390,Z1390⟩,⟨Z2261,Z6168,Z2261,Z2261⟩,⟨Z3318,Z7061,Z3318,Z3318⟩⟩,⟨⟨(R Z701 u94 94),(R Z4886 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5409 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,(R (R Z6396 u52 52) u116 116),Z2440,Z2440⟩,⟨Z3548,(R (R Z7357 u28 28) u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z919,(R (R Z5070 u84 84) u86 86),Z919,Z919⟩,⟨Z1960,Z5629,Z1960,Z1960⟩,⟨Z2828,(R (R (R Z6684 u52 52) u104 104) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4300 u90 90) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1193,(R (R Z5201 u86 86) u90 90),Z1193,Z1193⟩,⟨Z2177,(R Z5964 u68 68),Z2177,Z2177⟩,⟨(R u57 Z3020 57),(R Z6848 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z545,(R (R (R Z4768 u76 76) u86 86) u90 90),Z545,Z545⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6232,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3357,Z7107,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4921 u86 86) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1744,Z5436,Z1744,Z1744⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6456 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3649,(R (R (R Z7481 u52 52) u104 104) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4006 u76 76),(R (R Z7796 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R Z5094 u84 84),Z976,Z976⟩,⟨(R u7 Z1993 7),Z5754,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2860,(R (R (R Z6729 u52 52) u68 68) u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u71 Z362 71),(R Z4420 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R (R Z5228 u86 86) u93 93),Z1235,Z1235⟩,⟨Z2219,(R (R (R Z6024 u52 52) u68 68) u116 116),Z2219,Z2219⟩,⟨(R u121 Z3059 121),(R (R Z6874 u68 68) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,(R (R Z4798 u76 76) u90 90),Z609,Z609⟩,⟨Z1577,(R Z5365 u90 90),Z1577,Z1577⟩,⟨(R u126 Z2390 126),Z6292,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R (R (R Z7165 u52 52) u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z782,(R (R Z4948 u90 90) u117 117),Z782,Z782⟩,⟨(R u36 Z1773 36),Z5487,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2541 121),(R Z6516 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3712,(R (R Z7544 u52 52) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4117,(R (R Z7832 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z5148 u84 84),Z1077,Z1077⟩,⟨Z2044,Z5800,Z2044,Z2044⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6769 u28 28) u68 68),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4654,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R (R Z5281 u86 86) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,(R (R Z6096 u52 52) u116 116),Z2245,Z2245⟩,⟨(R u126 Z3204 126),(R Z6941 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z653,(R Z4859 u76 76),Z653,Z653⟩,⟨(R u30 Z1608 30),(R Z5385 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2414,(R (R Z6344 u52 52) u116 116),Z2414,Z2414⟩,⟨Z3473,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3473,Z3473⟩⟩,⟨⟨Z811,(R Z4976 u93 93),Z811,Z811⟩,⟨(R u36 Z1831 36),(R Z5532 u93 93),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2608 u116 116),Z6576,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3761,(R (R Z7616 u52 52) u116 116),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R (R Z7632 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),Z5011,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5548 u93 93),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2632,(R (R Z6594 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨Z268,(R (R Z4128 u84 84) u90 90),(R (R (R Z7846 u52 52) u104 104) u116 116),Z268⟩,⟨(R u30 Z1084 30),(R Z5163 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2086 57),Z5815,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),(R Z6789 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,Z4698,Z456,Z456⟩,⟨Z1372,(R (R Z5294 u86 86) u117 117),Z1372,Z1372⟩,⟨(R u36 Z2250 36),Z6114,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6978,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z663,(R Z4865 u76 76),Z663,Z663⟩,⟨Z1640,(R (R Z5393 u90 90) u117 117),Z1640,Z1640⟩,⟨Z2425,Z6360,Z2425,Z2425⟩,⟨Z3503,Z7274,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R (R Z7730 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z877,(R (R (R Z5057 u84 84) u86 86) u90 90),Z877,Z877⟩,⟨(R Z1922 u117 117),(R (R Z5577 u93 93) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2735,(R (R Z6648 u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),(R Z4254 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5186 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z5852,Z2136,Z2136⟩,⟨(R u121 Z2959 121),(R (R (R Z6827 u52 52) u68 68) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z514,(R Z4748 u76 76),Z514,Z514⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5323 u90 90) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2280,Z6188,Z2280,Z2280⟩,⟨Z3323,Z7075,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),(R Z4897 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5416 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2448,Z6416,Z2448,Z2448⟩,⟨Z3569,(R (R Z7393 u52 52) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R Z7763 u28 28),(R u1 Z44 1)⟩,⟨Z941,(R (R Z5075 u84 84) u90 90),Z941,Z941⟩,⟨(R Z1973 u104 104),Z5651,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2836,Z6700,Z2836,Z2836⟩⟩,⟨⟨Z334,Z4330,Z334,Z334⟩,⟨Z1205,(R (R Z5206 u86 86) u90 90),Z1205,Z1205⟩,⟨Z2189,(R Z5980 u68 68),Z2189,Z2189⟩,⟨(R u57 Z3032 57),(R Z6856 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z553,(R (R Z4775 u76 76) u86 86),Z553,Z553⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5342 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2342,Z6252,Z2342,Z2342⟩,⟨Z3378,(R Z7130 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),(R Z4932 u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,Z5462,Z1758,Z1758⟩,⟨Z2487,(R Z6476 u104 104),Z2487,Z2487⟩,⟨Z3663,Z7497,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z158,(R Z4024 u76 76),(R Z7808 u104 104),Z158⟩,⟨Z1027,(R (R Z5110 u84 84) u93 93),Z1027,Z1027⟩,⟨(R u71 Z2018 71),Z5772,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2874 u117 117),(R (R Z6743 u68 68) u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4534,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5233 u86 86) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z6048,Z2230,Z2230⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z6881 u52 52) u68 68) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z623,(R (R Z4819 u76 76) u93 93),Z623,Z623⟩,⟨Z1586,(R Z5372 u90 90),Z1586,Z1586⟩,⟨Z2401,Z6308,Z2401,Z2401⟩,⟨Z3437,(R Z7197 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z794,Z4953,Z794,Z794⟩,⟨(R Z1814 u100 100),Z5500,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2560,Z6532,Z2560,Z2560⟩,⟨Z3722,(R (R Z7566 u52 52) u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R (R Z7641 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5019,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5554 u93 93),Z1879,Z1879⟩,⟨(R Z2637 u52 52),Z6604,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z288,(R Z4154 u84 84),Z288,Z288⟩,⟨Z1129,(R (R Z5168 u84 84) u117 117),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z5828 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z6795 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,Z4722,Z462,Z462⟩,⟨Z1376,(R Z5302 u86 86),Z1376,Z1376⟩,⟨Z2254,Z6128,Z2254,Z2254⟩,⟨Z3256,(R (R Z7020 u52 52) u116 116),Z3256,Z3256⟩⟩,⟨⟨Z680,(R Z4869 u76 76),Z680,Z680⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5400 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2430,Z6370,Z2430,Z2430⟩,⟨Z3517,(R (R Z7288 u52 52) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7741 u28 28),(R u65 Z32 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z5062 u84 84) u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1928,(R (R Z5581 u93 93) u117 117),Z1928,Z1928⟩,⟨(R u126 Z2809 126),Z6664,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4272 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z5193 u86 86) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5857 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R Z6835 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R (R (R Z4752 u76 76) u84 84) u90 90),Z519,Z519⟩,⟨(R u30 Z1449 30),(R (R Z5329 u90 90) u93 93),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6208,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3335,(R (R Z7080 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4905 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1713 36),(R Z5422 u93 93),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2452,(R Z6432 u104 104),Z2452,Z2452⟩,⟨Z3610,Z7461,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3915,Z7769,(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R (R Z5081 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z5737,Z1977,Z1977⟩,⟨Z2842,(R (R Z6712 u52 52) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z338 7),(R Z4371 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1228,(R (R Z5218 u86 86) u117 117),Z1228,Z1228⟩,⟨Z2207,(R (R Z5992 u28 28) u68 68),Z2207,Z2207⟩,⟨(R u121 Z3046 121),(R (R (R Z6861 u52 52) u68 68) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z561,(R (R (R Z4785 u76 76) u90 90) u93 93),Z561,Z561⟩,⟨Z1554,(R Z5346 u90 90),Z1554,Z1554⟩,⟨Z2347,Z6268,Z2347,Z2347⟩,⟨Z3386,(R (R Z7150 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z754,(R Z4939 u90 90),Z754,Z754⟩,⟨(R Z1762 u100 100),Z5471,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z6488 u52 52) u116 116),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3672,(R (R Z7510 u52 52) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z162,(R Z4042 u76 76),(R (R Z7817 u52 52) u116 116),Z162⟩,⟨Z1046,(R (R Z5114 u84 84) u93 93),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z5782,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,(R Z6756 u68 68),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4594,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1305 30),(R Z5267 u86 86),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2238,(R Z6064 u28 28),Z2238,Z2238⟩,⟨(R (R Z3119 u116 116) u128 128),Z6903,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z632,(R (R Z4834 u76 76) u117 117),Z632,Z632⟩,⟨Z1598,(R (R Z5378 u90 90) u117 117),Z1598,Z1598⟩,⟨Z2405,Z6320,Z2405,Z2405⟩,⟨Z3446,Z7204,Z3446,Z3446⟩⟩,⟨⟨Z804,Z4965,Z804,Z804⟩,⟨(R u36 Z1819 36),(R Z5511 u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6548 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3738,(R Z7593 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,(R Z7693 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z5035,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z5558 u93 93),Z1894,Z1894⟩,⟨Z2658,(R (R Z6622 u52 52) u116 116),Z2658,Z2658⟩⟩,⟨⟨(R Z296 u86 86),(R Z4171 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u7 Z1139 7),(R Z5172 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z5832 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),(R (R (R Z6804 u52 52) u68 68) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4736 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1386,(R (R Z5307 u86 86) u117 117),Z1386,Z1386⟩,⟨Z2258,Z6148,Z2258,Z2258⟩,⟨(R Z3260 u128 128),(R Z7048 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z691,(R Z4876 u76 76),Z691,Z691⟩,⟨(R u1 Z1674 1),(R Z5406 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2437,Z6386,Z2437,Z2437⟩,⟨Z3545,Z7308,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R (R Z7749 u28 28) u104 104),(R u1 Z36 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z5067 u84 84) u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1955,Z5615,Z1955,Z1955⟩,⟨Z2825,(R Z6676 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R Z4292 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R Z5198 u86 86) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,(R Z5871 u117 117),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6844 u28 28) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1461,(R (R Z5333 u90 90) u93 93),Z1461,Z1461⟩,⟨Z2306,Z6224,Z2306,Z2306⟩,⟨Z3352,Z7091,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4917 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1726 36),(R Z5429 u93 93),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2461,(R (R Z6444 u52 52) u116 116),Z2461,Z2461⟩,⟨Z3644,Z7470,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3982 u76 76) u86 86),(R (R Z7780 u52 52) u116 116),Z88⟩,⟨Z969,(R (R Z5086 u84 84) u90 90),Z969,Z969⟩,⟨(R u7 Z1987 7),(R Z5747 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2857,(R Z6717 u68 68),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4406 u93 93) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u86 86),(R (R Z5225 u86 86) u93 93),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2213,(R Z6016 u68 68),Z2213,Z2213⟩,⟨(R u121 Z3056 121),(R (R (R Z6867 u52 52) u68 68) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1568,(R Z5351 u90 90),Z1568,Z1568⟩,⟨(R u126 Z2384 126),Z6284,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3415,(R Z7158 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z777,(R Z4945 u90 90),Z777,Z777⟩,⟨(R u36 Z1767 36),Z5480,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u57 Z2512 57),Z6504,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3689,(R Z7524 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4068 u93 93),Z7827,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R Z5126 u84 84),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,⟨(R u36 Z2041 36),Z5794,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6761 u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4624,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5277 u86 86),Z1358,Z1358⟩,⟨Z2242,(R Z6084 u104 104),Z2242,Z2242⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6925,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4852 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1603 u93 93),(R Z5382 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2411,Z6336,Z2411,Z2411⟩,⟨Z3470,(R Z7250 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z808,(R Z4972 u93 93),Z808,Z808⟩,⟨(R u36 Z1825 36),(R Z5518 u93 93),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2596,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2596,Z2596⟩,⟨Z3758,Z7605,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R Z7713 u104 104),(R u65 Z23 65)⟩,⟨Z864,Z5050,Z864,Z864⟩,⟨Z1899,(R Z5565 u93 93),Z1899,Z1899⟩,⟨(R Z2662 u116 116),(R Z6636 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4200 u86 86) u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5181 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z5842,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),(R Z6814 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,(R Z4741 u76 76),Z493,Z493⟩,⟨Z1391,(R (R Z5313 u90 90) u93 93),Z1391,Z1391⟩,⟨(R u36 Z2262 36),Z6172,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3319,(R Z7063 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z702 u94 94),(R Z4887 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5410 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,Z6400,Z2441,Z2441⟩,⟨Z3550,(R Z7358 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R (R Z7754 u28 28) u104 104),(R u1 Z40 1)⟩,⟨Z922,(R (R Z5071 u84 84) u86 86),Z922,Z922⟩,⟨Z1968,Z5631,Z1968,Z1968⟩,⟨Z2830,(R Z6688 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z330 71),(R Z4304 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1195,(R (R Z5202 u86 86) u90 90),Z1195,Z1195⟩,⟨Z2183,(R Z5968 u68 68),Z2183,Z2183⟩,⟨(R u57 Z3021 57),(R Z6849 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z547,(R (R Z4769 u76 76) u86 86),Z547,Z547⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5337 u90 90) u93 93),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6236,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3372,Z7114,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4923 u86 86) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1746,(R Z5439 u117 117),Z1746,Z1746⟩,⟨(R (R Z2477 u46 46) u64 64),Z6460,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3651,(R (R Z7484 u52 52) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4010 u76 76),(R Z7798 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R Z5095 u84 84),Z982,Z982⟩,⟨(R u7 Z1995 7),Z5759,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2868,(R Z6732 u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z363 71),Z4434,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5229 u86 86) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2220,Z6032,Z2220,Z2220⟩,⟨(R u121 Z3060 121),(R (R Z6875 u68 68) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z615,(R (R Z4799 u76 76) u93 93),Z615,Z615⟩,⟨Z1578,(R Z5366 u90 90),Z1578,Z1578⟩,⟨(R u126 Z2391 126),Z6294,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R (R Z7168 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z783,(R Z4949 u90 90),Z783,Z783⟩,⟨Z1791,Z5489,Z1791,Z1791⟩,⟨(R u121 Z2542 121),Z6520,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3713,(R (R Z7550 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4119,(R (R (R Z7835 u52 52) u104 104) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5150 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u36 Z2047 36),Z5801,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R (R Z6777 u52 52) u68 68) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z436,Z4666,Z436,Z436⟩,⟨(R Z1365 u28 28),(R Z5284 u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2246,Z6100,Z2246,Z2246⟩,⟨(R u126 Z3205 126),Z6955,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z654,(R Z4861 u76 76),Z654,Z654⟩,⟨(R u30 Z1609 30),(R Z5387 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2415,Z6348,Z2415,Z2415⟩,⟨Z3489,Z7265,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),(R Z4977 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1833 36),(R Z5533 u93 93),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2610 u116 116),Z6580,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3762,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33846 ok33846)
