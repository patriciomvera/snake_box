import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s21262 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7084324429206577840156) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 6493884492663606050824) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14698602707) (lf 3227975)) (node (node (lf 79174032212100) (lf 119852807700520) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 855758702970912776) (lf 3288719399) (lf 3288719399)) (lf 52232909938767) (lf 3219847)) (node (node (lf 10134659219) (lf 116553870164020) (lf 10134659219) (lf 10134659219)) (node (lf 483381) (lf 7231817312605183361044) (lf 483381) (lf 483381)) (lf 62129454227529) (lf 9328607284)) (node (node (lf 720662262378037388) (lf 981890277923356730) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 855771897110446112) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3260681) (lf 125351036780568))) (node (node (node (lf 1204359) (lf 8412535038512355262492) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 6493929528659879837704) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 990909030104334484) (lf 3473749)) (node (node (lf 81000834017446539126980612) (lf 981901273039798312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 6051198665889813790732) (lf 12819226791) (lf 12819226791)) (lf 1843423) (lf 112159246352408)) (node (node (lf 46732801122309) (lf 117653516124212) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575599) (lf 6494001592850987663380) (lf 12953575599) (lf 12953575599)) (lf 13503521126143666798638) (lf 9060286522)) (node (node (lf 10805829787) (lf 981901273039798330) (lf 10805829787) (lf 10805829787)) (node (lf 1663051) (lf 7453277329477995986980) (lf 1663051) (lf 1663051)) (lf 3277079) (lf 125351036878872))) (node (node (node (lf 4630618117) (lf 954848888547246108) (lf 4630618117) (lf 4630618117)) (node (lf 10920940888539839889416) (lf 7231844327605877866504) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1843415) (lf 3490145)) (node (node (lf 647215) (lf 981879282806980652) (lf 647215) (lf 647215)) (node (lf 132504104607917) (lf 6125012663782550487052) (lf 132504104607917) (lf 132504104607917)) (lf 1603338648727339076) (lf 954848891969896476)) (node (node (lf 118209782145171) (lf 1080980466318344244) (lf 118209782145171) (lf 118209782145171)) (node (lf 13356277955) (lf 7231862349700968775702) (lf 13356277955) (lf 13356277955)) (lf 132507124990128) (lf 126453166161992)) (node (node (lf 87045020344130017658339344) (lf 105560230395968) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 130305886871693) (lf 792726999885283370) (lf 130305886871693) (lf 130305886871693)) (lf 3227943) (lf 131948912001048))) (node (node (node (lf 581639) (lf 105557411659816) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 7453232278088559411208) (lf 24741897609229) (lf 24741897609229)) (lf 999920078253801626) (lf 3162479)) (node (node (lf 2214731785) (lf 981879282807144492) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 7305676342096147333132) (lf 34638307581975) (lf 34638307581975)) (lf 108203214782563847118798918) (lf 116557292929064)) (node (node (lf 85232590957989897410068490) (lf 131948912394292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 7305631313796454940698) (lf 117111747289283) (lf 117111747289283)) (lf 1949918) (lf 85765396856856)) (node (node (lf 2885984291) (lf 8412697194487219961932) (lf 2885984291) (lf 2885984291)) (lf 15101173905) (lf 3309873) (lf 1026940568519524376)))) (node (node (node (node (lf 155659) (lf 819740897712701468) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 5682263782215928414216) (lf 125355869642914) (lf 125355869642914)) (lf 14698569875) (lf 3408201)) (node (node (lf 1138699) (lf 981890277923356712) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 882780300735184904) (lf 4228243499) (lf 4228243499)) (lf 15101321431) (lf 85770966892555)) (node (node (lf 10403111059) (lf 7114014772) (lf 10403111059) (lf 10403111059)) (node (lf 532525) (lf 6125039689778361270292) (lf 532525) (lf 532525)) (lf 61030076604459) (lf 119856096297012)) (node (node (lf 990879889489035404) (lf 112155286896698) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023044291) (lf 891800694129475616) (lf 127008023044291) (lf 127008023044291)) (lf 3244301) (lf 981879282806915096))) (node (node (node (lf 1335435) (lf 981870486714007580) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 675614717875765256) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12618104422856248672278) (lf 3359067)) (node (node (lf 112711552868493) (lf 1026940568519524392) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055115281) (lf 7010429357724455305228) (lf 26941055115281) (lf 26941055115281)) (lf 1843361) (lf 123154362794008)) (node (node (lf 85771907383428) (lf 126450682888244) (lf 85771907383428) (lf 85771907383428)) (node (lf 864796144030826654) (lf 855765300040679444) (lf 864796144030826654) (lf 864796144030826654)) (lf 132507192058031) (lf 126453166161978)) (node (node (lf 10671579287) (lf 1008926169741606970) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 882795693897973796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3522841) (lf 954863182198259736))) (node (node (node (lf 11074084997) (lf 8486457122796149047324) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 6125057697579801018376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 52232909840411) (lf 3391845)) (node (node (lf 1302673) (lf 1080958476085526572) (lf 1302673) (lf 1302673)) (node (lf 1080969475564880044) (lf 693631315408535564) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 125909316706469) (lf 1008892087766876188)) (node (node (lf 963870385950048390) (lf 1008926169741606964) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13624729795) (lf 747680008495218710) (lf 13624729795) (lf 13624729795)) (lf 679987) (lf 1035944471588290644)) (node (node (lf 123705863954589) (lf 8855446067257749012544) (lf 123705863954589) (lf 123705863954589)) (node (lf 14832738445) (lf 8191246189211708604484) (lf 14832738445) (lf 14832738445)) (lf 3408169) (lf 1080969471201902616))) (node (node (node (lf 1630343) (lf 119852807651368) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 6494019600652427411464) (lf 97318390292621) (lf 97318390292621)) (lf 14832853205) (lf 3375473)) (node (node (lf 10805715085) (lf 8412697176895033917484) (lf 10805715085) (lf 10805715085)) (node (lf 12819292339) (lf 792710507210866700) (lf 12819292339) (lf 12819292339)) (lf 127008828350631) (lf 125353654517800)) (node (node (lf 8043492070650799079562) (lf 954863182198407222) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747289221) (lf 7305793443383040573466) (lf 117111747289221) (lf 117111747289221)) (lf 15973728446) (lf 85766739034136)) (node (node (lf 12013838499) (lf 8486484175180238897236) (lf 12013838499) (lf 12013838499)) (lf 15034056848) (lf 3522869) (lf 1035951066443415576)))) (node (node (node (node (lf 548883) (lf 981870486713958428) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 6493920521460625080328) (lf 30239321546787) (lf 30239321546787)) (lf 186922681647124) (lf 3342667)) (node (node (lf 614411) (lf 116553870278696) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 891787499989942280) (lf 7449600047) (lf 7449600047)) (lf 14967070879) (lf 85771235328024)) (node (node (lf 14161240211) (lf 954868679756480564) (lf 14161240211) (lf 14161240211)) (node (lf 368669) (lf 7305631310497920057364) (lf 368669) (lf 368669)) (lf 16175177933) (lf 126453166161972)) (node (node (lf 4228128799) (lf 123151745351738) (lf 4228128799) (lf 4228128799)) (node (lf 1035945575395639430) (lf 747687705076613156) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3244303) (lf 3892740120))) (node (node (node (lf 1597603) (lf 1080949679992553500) (lf 1597603) (lf 1597603)) (node (lf 57727112241189) (lf 6272586614173472079880) (lf 57727112241189) (lf 57727112241189)) (lf 14967038151) (lf 3211615)) (node (node (lf 6346382602072256233604) (lf 1080989262411497512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695639569) (lf 8191020978444014092300) (lf 62125695639569) (lf 62125695639569)) (lf 7181492323) (lf 131950455947288)) (node (node (lf 954848892909928580) (lf 981896874993221684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953575601) (lf 891794097059708948) (lf 12953575601) (lf 12953575601)) (lf 1974385) (lf 1026926277217255488)) (node (node (lf 14966579351) (lf 1035951066443415610) (lf 14966579351) (lf 14966579351)) (node (lf 119860392116362) (lf 792724800862027814) (lf 119860392116362) (lf 119860392116362)) (lf 3277083) (lf 112155286781976))) (node (node (node (lf 13221601413) (lf 8486511165991677591580) (lf 13221601413) (lf 13221601413)) (node (lf 95669055742090) (lf 7231862342004387381256) (lf 95669055742090) (lf 95669055742090)) (lf 1558295504352788506) (lf 3539301)) (node (node (lf 1302663) (lf 954857684640153644) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 7453205258689818394636) (lf 3691421747) (lf 3691421747)) (lf 125909249589412) (lf 9328558120)) (node (node (lf 13745439023113) (lf 1026943867054456884) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235375299) (lf 792716004769005590) (lf 15235375299) (lf 15235375299)) (lf 1728691) (lf 1026943869403299936)) (node (node (lf 864779649745649808) (lf 981902372551442504) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8707854107422429315212) (lf 1071964470836527172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3244331) (lf 954875276826345496))) (node (node (node (lf 40133852274697) (lf 7113965608) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739076749) (lf 8191120055436793167880) (lf 130303739076749) (lf 130303739076749)) (lf 15101305037) (lf 3482023)) (node (node (lf 11879456905) (lf 100060390408244) (lf 11879456905) (lf 11879456905)) (node (lf 12819292311) (lf 6051207677487115059220) (lf 12819292311) (lf 12819292311)) (lf 127008761233574) (lf 9329000488)) (node (node (lf 1286173) (lf 100062672257078) (lf 1286173) (lf 1286173)) (node (lf 1026932878448541828) (lf 7305649331493499338784) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3227907) (lf 1080949679992307736)) (node (node (lf 15235080355) (lf 1035947768177016922) (lf 15235080355) (lf 15235080355)) (lf 1728595) (lf 3244351) (lf 819740897712603164)))) (node (node (node (node (lf 1138821) (lf 85769020932124) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 666607518621007880) (lf 56628540203047) (lf 56628540203047)) (lf 14295916693) (lf 3490125)) (node (node (lf 1663115) (lf 7114129448) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 999873891047030792) (lf 16040468655) (lf 16040468655)) (lf 23623114846) (lf 100064618266648)) (node (node (lf 29139004497941) (lf 1026926274868150324) (lf 29139004497941) (lf 29139004497941)) (node (lf 11732417495893667069982) (lf 6493992585651732906004) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15906480301) (lf 100064618414134)) (node (node (lf 6375596059) (lf 131948912115770) (lf 6375596059) (lf 6375596059)) (node (lf 57729259970569) (lf 765702103586127908) (lf 57729259970569) (lf 57729259970569)) (lf 3195157) (lf 116553870114840))) (node (node (node (lf 1409359877) (lf 8412580074508629049372) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 693629116385280008) (lf 26940786647049) (lf 26940786647049)) (lf 122609976533143) (lf 3342687)) (node (node (lf 385041) (lf 94561892728876) (lf 385041) (lf 385041)) (node (lf 106114751783085) (lf 6272568601973985820684) (lf 106114751783085) (lf 106114751783085)) (lf 15504007363) (lf 85771235573788)) (node (node (lf 84022336846697872777953286) (lf 1008922871206674484) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115624206496) (lf 7305631311597431685142) (lf 106115624206496) (lf 106115624206496)) (lf 202317723664432) (lf 117656804573256)) (node (node (lf 35736342732825) (lf 954868679756546112) (lf 35736342732825) (lf 35736342732825)) (node (lf 13758980293) (lf 882796793409601574) (lf 13758980293) (lf 13758980293)) (lf 3277089) (lf 123151745237016))) (node (node (node (lf 1105927) (lf 864785690750451752) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 6494001586253917896712) (lf 26941055131685) (lf 26941055131685)) (lf 122610245066907) (lf 3359083)) (node (node (lf 1187857) (lf 1080958476085575724) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 738667311682322444) (lf 12282388627) (lf 12282388627)) (lf 61029942616135) (lf 105562176487464)) (node (node (lf 1261025489527668744) (lf 125351439925300) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 46734412161093) (lf 891795196571336726) (lf 46734412161093) (lf 46734412161093)) (lf 7986667575) (lf 126453166194790)) (node (node (lf 1008911880453079184) (lf 1035953265466703944) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 6375989319) (lf 3178801) (lf 1035944469373550616))) (node (node (node (lf 79791760605864921497911300) (lf 105557411708968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062944631225090188) (lf 7453277314084833198088) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14832738461) (lf 3506547)) (node (node (lf 1450129) (lf 100062672109620) (lf 1450129) (lf 1450129)) (node (lf 1581239) (lf 8191029990041315360788) (lf 1581239) (lf 1581239)) (lf 57731273498665) (lf 94567328710700)) (node (node (lf 18143888187405) (lf 105557948629050) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834058006599) (lf 747685506053357600) (lf 47834058006599) (lf 47834058006599)) (lf 3482023) (lf 105557411561496)) (node (node (lf 29140078370853) (lf 5903588682303826657288) (lf 29140078370853) (lf 29140078370853)) (lf 14430150867) (lf 3522881) (lf 1008892084880736284))))) (node (node (node (node (node (lf 155653) (lf 7822194192156302082076) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 7305541231908302716936) (lf 125905692565667) (lf 125905692565667)) (lf 14430134467) (lf 3260743)) (node (node (lf 79174032212100) (lf 123151745237032) (lf 79174032212100) (lf 79174032212100)) (node (lf 4228259887) (lf 7305793433487435923464) (lf 4228259887) (lf 4228259887)) (lf 12913148743045081579550) (lf 3416479)) (node (node (lf 10403094675) (lf 119852807700532) (lf 10403094675) (lf 10403094675)) (node (lf 483373) (lf 7305604288900155785236) (lf 483373) (lf 483373)) (lf 62129454227497) (lf 9060286516)) (node (node (lf 990879889489084564) (lf 1008911876090232890) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821732469624815622) (lf 7305793446681575456800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3293449) (lf 94561490010136))) (node (node (node (lf 1335431) (lf 864776894657544220) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 7231799291609604079624) (lf 819750800901554310) (lf 819750800901554310)) (lf 1761367) (lf 3490133)) (node (node (lf 86321394720901) (lf 1026937269984591912) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452263) (lf 6124985642184786214924) (lf 16040452263) (lf 16040452263)) (lf 15101321377) (lf 116557292929048)) (node (node (lf 83418980732527781374738436) (lf 119852807815220) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575583) (lf 7010510426915794632724) (lf 12953575583) (lf 12953575583)) (lf 13503521126143398363182) (lf 9328721978)) (node (node (lf 10805829783) (lf 1008922871206674490) (lf 10805829783) (lf 10805829783)) (node (lf 58829979623499) (lf 792723701350400036) (lf 58829979623499) (lf 58829979623499)) (lf 3293463) (lf 126450682724376))) (node (node (node (lf 4630683653) (lf 1035913683047874588) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331913224) (lf 7305631303900850290696) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1843413) (lf 3514795)) (node (node (lf 81605370723245044590002182) (lf 1008900880973856812) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030833297) (lf 6272586616372495335436) (lf 132503030833297) (lf 132503030833297)) (lf 1603338648727339044) (lf 954848892238331932)) (node (node (lf 118209782210711) (lf 981902372551442484) (lf 118209782210711) (lf 118209782210711)) (node (lf 13624713411) (lf 738672809240461334) (lf 13624713411) (lf 13624713411)) (lf 974947) (lf 9060565064)) (node (node (lf 87046200935750735069642768) (lf 1080969471201968192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14832738501) (lf 882802290967740464) (lf 14832738501) (lf 14832738501)) (lf 3260711) (lf 963875879145439256))) (node (node (node (lf 1122439) (lf 4832264232) (lf 1122439) (lf 1122439)) (node (lf 3288703013) (lf 8191102041038283653128) (lf 3288703013) (lf 3288703013)) (lf 990912328639266970) (lf 3285391)) (node (node (lf 3288473609) (lf 94565114118188) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 7453250294686092181516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 108203214782563847118798886) (lf 117656804573224)) (node (node (lf 120407194837147) (lf 100060390441014) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907840311491) (lf 720660609754202138) (lf 125907840311491) (lf 125907840311491)) (lf 1949886) (lf 819740897712504856)) (node (node (lf 2886000675) (lf 8486484170782192386124) (lf 2886000675) (lf 2886000675)) (lf 16174915729) (lf 3391797) (lf 119853881704472)))) (node (node (node (node (lf 286731) (lf 85765799706652) (lf 286731) (lf 286731)) (node (lf 125355399856260) (lf 5903624711100845686792) (lf 125355399856260) (lf 125355399856260)) (lf 8043744303020015894674) (lf 3457353)) (node (node (lf 106507) (lf 1008911876090232872) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 8781532959386884407304) (lf 7449468971) (lf 7449468971)) (lf 15101321375) (lf 9060024331)) (node (node (lf 12013723795) (lf 131948912001076) (lf 12013723795) (lf 12013723795)) (node (lf 532509) (lf 6272613642368306118676) (lf 532509) (lf 532509)) (lf 1630363545429098570) (lf 125353654517812)) (node (node (lf 1302559) (lf 116553870278714) (lf 1302559) (lf 1302559)) (node (lf 117661100425350) (lf 6272640672762163413028) (lf 117661100425350) (lf 117661100425350)) (lf 3260685) (lf 1026915279751708696))) (node (node (node (lf 1597579) (lf 1008892084880883740) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 8781325793804024987656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14967038163) (lf 3391835)) (node (node (lf 95118293049477) (lf 1035947767908483112) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672361) (lf 7231790286609372577804) (lf 62125695672361) (lf 62125695672361)) (lf 1859683) (lf 125353386082328)) (node (node (lf 954848892909928580) (lf 7114129460) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 7305793440084505690132) (lf 1581121) (lf 1581121)) (lf 16175194287) (lf 131950724382778)) (node (node (lf 12819095707) (lf 1026940568519524410) (lf 12819095707) (lf 12819095707)) (node (lf 981896882577490058) (lf 891802893152731172) (lf 981896882577490058) (lf 981896882577490058)) (lf 3162395) (lf 981884780365135896))) (node (node (node (lf 13221568645) (lf 8855392004271011168284) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 6272631650169745866760) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1558297154224275530) (lf 3424613)) (node (node (lf 1433745) (lf 819749694074175532) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 6272613637970259607564) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 130307497435301) (lf 1035913685531148316)) (node (node (lf 963870386419851398) (lf 1026940568519524404) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 14161600707) (lf 6494019608349008805910) (lf 14161600707) (lf 14161600707)) (lf 1666396739890462770) (lf 1026938372113596502)) (node (node (lf 106113677893777) (lf 963886874261880904) (lf 106113677893777) (lf 106113677893777)) (node (lf 15906480269) (lf 891820485338775620) (lf 15906480269) (lf 15906480269)) (lf 3457321) (lf 112155286896664))) (node (node (node (lf 22541666164741) (lf 123151745187880) (lf 22541666164741) (lf 22541666164741)) (node (lf 95119232770189) (lf 7231889363602151653384) (lf 95119232770189) (lf 95119232770189)) (lf 14832853197) (lf 3408241)) (node (node (lf 11879456909) (lf 8855419034664868462636) (lf 11879456909) (lf 11879456909)) (node (lf 12282388647) (lf 7305793435686459179020) (lf 12282388647) (lf 12282388647)) (lf 131407143297191) (lf 126452897726504)) (node (node (lf 981871590655615114) (lf 981884780365283382) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377182341) (lf 882790196339834906) (lf 125908377182341) (lf 125908377182341)) (lf 3162371) (lf 963856087935844376)) (node (node (lf 15235063971) (lf 8855419056655101018196) (lf 15235063971) (lf 15235063971)) (lf 16107798672) (lf 3359031) (lf 1080987063388209176)))) (node (node (node (node (lf 548899) (lf 1008892084880834588) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 7231790284410349322248) (lf 56627600613411) (lf 56627600613411)) (lf 1531270608053633044) (lf 3375437)) (node (node (lf 1155211) (lf 119852807815208) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 8781541966586139164680) (lf 11879702699) (lf 11879702699)) (lf 14967038111) (lf 9060024344)) (node (node (lf 7748434236364146507923) (lf 963875879145439284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 720657311219318804) (lf 1564735) (lf 1564735)) (lf 16175177901) (lf 9060565044)) (node (node (lf 6375612447) (lf 125351037042746) (lf 6375612447) (lf 6375612447)) (node (lf 57729259987013) (lf 6494019616045590200356) (lf 57729259987013) (lf 57729259987013)) (lf 3260687) (lf 105557411659800))) (node (node (node (lf 7158066364012550996100) (lf 7822284264148849655836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 7231817306008113594376) (lf 26940786663433) (lf 26940786663433)) (lf 14967038103) (lf 3244383)) (node (node (lf 7526974222789667537028) (lf 126450951569448) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91880723694654925561987088) (lf 666609717644263436) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15504023779) (lf 85771235426332)) (node (node (lf 116558702747780) (lf 1008918473160097844) (lf 116558702747780) (lf 116558702747780)) (node (lf 12953575585) (lf 999880488116797460) (lf 12953575585) (lf 12953575585)) (lf 62129856913457) (lf 1035933476472012864)) (node (node (lf 14966841503) (lf 123152416636986) (lf 14966841503) (lf 14966841503)) (node (lf 1679437) (lf 7305793449980110340134) (lf 1679437) (lf 1679437)) (lf 3293467) (lf 116553870163992))) (node (node (node (lf 11074183301) (lf 8855446047466539712540) (lf 11074183301) (lf 11074183301)) (node (lf 94569476931722) (lf 7305649318299359805448) (lf 94569476931722) (lf 94569476931722)) (lf 122610379350227) (lf 3359079)) (node (node (lf 1433735) (lf 981879282807029804) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 720652913172807692) (lf 3959857203) (lf 3959857203)) (lf 1062975421309026468) (lf 100064618266664)) (node (node (lf 18143619768329) (lf 1035951066443415604) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 7305793441184017317910) (lf 1613893) (lf 1613893)) (lf 15168323762) (lf 1035951068658057312)) (node (node (lf 1008894837821505680) (lf 1026940568519524424) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5302214727) (lf 999907975907491910) (lf 5302214727) (lf 5302214727)) (lf 3260715) (lf 981896874993221656))) (node (node (node (lf 40134926082057) (lf 131948911951912) (lf 40134926082057) (lf 40134926082057)) (node (lf 792728653582860428) (lf 7010555456314998652936) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101304989) (lf 3359091)) (node (node (lf 1187977) (lf 954863182198259764) (lf 1187977) (lf 1187977)) (node (lf 12282290327) (lf 6124994653782087483412) (lf 12282290327) (lf 12282290327)) (lf 130857387475110) (lf 94567328546860)) (node (node (lf 18143888236565) (lf 8043735279319965663286) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276495052932) (lf 738678306798600224) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 3252619) (lf 94560953106456)) (node (node (lf 12013887651) (lf 8855473108646722584676) (lf 12013887651) (lf 12013887651)) (lf 5839167571) (lf 3277119) (lf 85765799608348)))) (node (node (node (node (lf 1204357) (lf 1080949679992504348) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 6051207670890045292552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14832804037) (lf 3375445)) (node (node (lf 1155085) (lf 954875276826345512) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 5534689831825006821388) (lf 11745452199) (lf 11745452199)) (lf 193520556818464) (lf 9328607256)) (node (node (lf 46731190542357) (lf 105560230330420) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732412989545260630046) (lf 7231862348601457147924) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1957999) (lf 1035927978913873974)) (node (node (lf 4228112407) (lf 981896874993221690) (lf 4228112407) (lf 4228112407)) (node (lf 1477237857281687620) (lf 7010555471708161441828) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 3162391) (lf 117653515960344))) (node (node (node (lf 2483101701) (lf 8486367050803601473564) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 6051252706886319079432) (lf 57727649128485) (lf 57727649128485)) (lf 999917328870719638) (lf 3375457)) (node (node (lf 647185) (lf 864785690750517292) (lf 647185) (lf 647185)) (node (lf 132503030849709) (lf 6493929530858903093260) (lf 132503030849709) (lf 132503030849709)) (lf 1035953273856082082) (lf 864776899422322716)) (node (node (lf 84023517438318590189256710) (lf 1026937269984591924) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 720658410730946582) (lf 4765294659) (lf 4765294659)) (lf 16175194349) (lf 119856096297032)) (node (node (lf 53328528777241) (lf 981890277923422272) (lf 53328528777241) (lf 53328528777241)) (node (lf 14832738507) (lf 891803992664358950) (lf 14832738507) (lf 14832738507)) (lf 3195173) (lf 125351036928024))) (node (node (node (lf 73735) (lf 981879282806915112) (lf 73735) (lf 73735)) (node (lf 3288703019) (lf 7010510420318724866056) (lf 3288703019) (lf 3288703019)) (lf 122610245001371) (lf 3391851)) (node (node (lf 1140957193) (lf 864785691287486508) (lf 1140957193) (lf 1140957193)) (node (lf 100067571941522) (lf 6494001588452941152268) (lf 100067571941522) (lf 100067571941522)) (lf 61029942616103) (lf 105562444922920)) (node (node (lf 1269787) (lf 1080989262411497524) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 6125039693076896153626) (lf 55530505183301) (lf 55530505183301)) (lf 1941725) (lf 131950724382826)) (node (node (lf 1008911880453062800) (lf 125351439925320) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 7449731143) (lf 3211569) (lf 1080980466318344216))) (node (node (node (lf 79791760605869319544422404) (lf 4832313384) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062946280693858444) (lf 8191147077034557440008) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8265136760400524181660) (lf 3252619)) (node (node (lf 1204243) (lf 105557411708980) (lf 1204243) (lf 1204243)) (node (lf 1573046) (lf 675621314945531924) (lf 1573046) (lf 1573046)) (lf 62129454243913) (lf 1026915282369413164)) (node (node (lf 86322065875085) (lf 918839882200645690) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 7305676353091263610912) (lf 56630687899719) (lf 56630687899719)) (lf 3178761) (lf 116553870016536)) (node (node (lf 55528357437477) (lf 6051162634893771505672) (lf 55528357437477) (lf 55528357437477)) (lf 14698586323) (lf 3547567) (lf 1026906483658653724))))) (node (node (node (node (node (lf 286725) (lf 8412490002516081475612) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 7453115184498247565320) (lf 125905692565637) (lf 125905692565637)) (lf 14430134419) (lf 3293511)) (node (node (lf 9195012228) (lf 131948912001064) (lf 9195012228) (lf 9195012228)) (node (lf 7449485359) (lf 7453367386077380771848) (lf 7449485359) (lf 7449485359)) (lf 123710025195735) (lf 3383707)) (node (node (lf 12013707411) (lf 123151745237044) (lf 12013707411) (lf 12013707411)) (node (lf 483357) (lf 693635713455046676) (lf 483357) (lf 483357)) (lf 57731139051561) (lf 112159514787892)) (node (node (lf 990879889489084556) (lf 1026926274868150330) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768226848774) (lf 882793494874718240) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3178765) (lf 94561892663320))) (node (node (node (lf 1597575) (lf 85766739279900) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 7305586267904576503816) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 52232641372183) (lf 3539285)) (node (node (lf 95118293082253) (lf 981902372551442472) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 6272559594774731063308) (lf 16040583343) (lf 16040583343)) (lf 15101321377) (lf 116557561364504)) (node (node (lf 117108525670547) (lf 123151745351732) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819292335) (lf 747678908983590932) (lf 12819292335) (lf 12819292335)) (lf 13503516619794991923246) (lf 125353654517818)) (node (node (lf 12819112095) (lf 981902372551442490) (lf 12819112095) (lf 12819112095)) (node (lf 58829979639883) (lf 7305793448880598712356) (lf 58829979639883) (lf 58829979639883)) (lf 3326231) (lf 7113965592))) (node (node (node (lf 9463472261) (lf 7822338307344378200092) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 7453205256490795139080) (lf 58827831877675) (lf 58827831877675)) (lf 15034138836) (lf 3539297)) (node (node (lf 1187979) (lf 1026915279751774252) (lf 1187979) (lf 1187979)) (node (lf 132504104607889) (lf 7231817308207136849932) (lf 132504104607889) (lf 132504104607889)) (lf 1603336999258325028) (lf 981870489734168604)) (node (node (lf 819742003734659206) (lf 1008923970718318644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161584323) (lf 6494001593950499291158) (lf 14161584323) (lf 14161584323)) (lf 811091) (lf 9329000520)) (node (node (lf 87046201075363972919787536) (lf 8412724209487914467392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15906480325) (lf 891809490222497840) (lf 15906480325) (lf 15906480325)) (lf 3309863) (lf 1026926274868150296))) (node (node (node (lf 1237127) (lf 112155286732840) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 747672311913824264) (lf 26941055082509) (lf 26941055082509)) (lf 999919527894007962) (lf 3309935)) (node (node (lf 3288604689) (lf 8043699245025388494892) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 765688909446594572) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407143526599) (lf 123154362794024)) (node (node (lf 120407060603027) (lf 981884780365168694) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 6272631660065350516762) (lf 125908377182403) (lf 125908377182403)) (lf 1818814) (lf 85765799510040)) (node (node (lf 11208532131) (lf 8043744303011894837332) (lf 11208532131) (lf 11208532131)) (lf 16175079569) (lf 3473717) (lf 1080983764853276696)))) (node (node (node (node (lf 548875) (lf 864776894657495068) (lf 548875) (lf 548875)) (node (lf 1026915284114751620) (lf 6051198663690790535176) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1744981) (lf 3490121)) (node (node (lf 221195) (lf 1026926274868150312) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 7453376393276635529224) (lf 4228243495) (lf 4228243495)) (lf 14967070935) (lf 112159246352395)) (node (node (lf 14161207443) (lf 105557948629044) (lf 14161207443) (lf 14161207443)) (node (lf 434221) (lf 6493974571253223391252) (lf 434221) (lf 434221)) (lf 1630363545429098538) (lf 126452897726516)) (node (node (lf 2214846491) (lf 117653516124218) (lf 2214846491) (lf 2214846491)) (node (lf 126457193447558) (lf 6494001601647080685604) (lf 126457193447558) (lf 126457193447558)) (lf 3162383) (lf 1080958476085461016))) (node (node (node (lf 1335443) (lf 1026906483658801180) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 5903651732698609958920) (lf 26940786663461) (lf 26940786663461)) (lf 14430134471) (lf 3440987)) (node (node (lf 112710479093893) (lf 1026943867054456872) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695672337) (lf 7305577262904345001996) (lf 62125695672337) (lf 62125695672337)) (lf 6913040483) (lf 126452897726488)) (node (node (lf 116558702747794) (lf 131948912115764) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356162593) (lf 882786897804951572) (lf 35738356162593) (lf 35738356162593)) (lf 16040911023) (lf 105562176553024)) (node (node (lf 14966579355) (lf 1080983764853276730) (lf 14966579355) (lf 14966579355)) (node (lf 112163810721930) (lf 7231889380094826070054) (lf 112163810721930) (lf 112163810721930)) (lf 3195163) (lf 105557411708952))) (node (node (node (lf 10000375941) (lf 8265105201110486532124) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 6493992579054663139336) (lf 783720904639398026) (lf 783720904639398026)) (lf 1558297154224275482) (lf 3457381)) (node (node (lf 1302667) (lf 864785690750566444) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880016) (lf 7231844329804901122060) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 129757741859012) (lf 94567328481320)) (node (node (lf 7896026205551422750854) (lf 119853881704500) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235342531) (lf 765694407004733462) (lf 15235342531) (lf 15235342531)) (lf 1859795) (lf 1035945571099918422)) (node (node (lf 123705863938193) (lf 1026937269984591944) (lf 123705863938193) (lf 123705863938193)) (node (lf 121509793800333) (lf 909834883848290372) (lf 121509793800333) (lf 121509793800333)) (lf 3522857) (lf 116553870278680))) (node (node (node (lf 40133852209157) (lf 125351036878888) (lf 40133852209157) (lf 40133852209157)) (node (lf 130304007577765) (lf 7305676339897124077576) (lf 130304007577765) (lf 130304007577765)) (lf 14832853149) (lf 3441009)) (node (node (lf 1187981) (lf 8412724198492798189612) (lf 1187981) (lf 1187981)) (node (lf 12282388631) (lf 882782499758440460) (lf 12282388631) (lf 12282388631)) (lf 130857387704518) (lf 126453166161960)) (node (node (lf 981870491076804746) (lf 1008906378532159542) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1026937276964839618) (lf 6125057710773940551712) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 3187075) (lf 1026906483658555416)) (node (node (lf 11476983971) (lf 8412697199984778100822) (lf 11476983971) (lf 11476983971)) (lf 131956429389968) (lf 3408183) (lf 774704900767809564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483658752028) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 7305577260705321746440) (lf 56628540153895) (lf 56628540153895)) (lf 186922681532436) (lf 3391821)) (node (node (lf 1269899) (lf 125351037042728) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 8191264170624869285896) (lf 11879702695) (lf 11879702695)) (lf 1008928926708973726) (lf 94567328481304)) (node (node (lf 1220629) (lf 981890277923356724) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 8781370836397368541204) (lf 35738356244535) (lf 35738356244535)) (lf 15906676941) (lf 9329000500)) (node (node (lf 2080595991) (lf 126450682888250) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 7010528450110397169700) (lf 40136939708425) (lf 40136939708425)) (lf 3293455) (lf 4832264216))) (node (node (node (lf 1089541) (lf 7896071240443822080028) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 7305604282303086018568) (lf 57727649128487) (lf 57727649128487)) (lf 14430036119) (lf 3277151)) (node (node (lf 7527046280383705464964) (lf 1080990361923141672) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 8781316788803793485836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15369789635) (lf 774704907143184412)) (node (node (lf 1237015) (lf 112157300195380) (lf 1237015) (lf 1237015)) (node (lf 106115691323553) (lf 6493974572352735019030) (lf 106115691323553) (lf 106115691323553)) (lf 202317723713640) (lf 1035933476740448320)) (node (node (lf 8191210140627843104918) (lf 1080987063388209210) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 182524098199620) (lf 7453367402570055188518) (lf 182524098199620) (lf 182524098199620)) (lf 3178785) (lf 117653516009496))) (node (node (node (lf 13221666949) (lf 94561490010152) (lf 13221666949) (lf 13221666949)) (node (lf 95668988559498) (lf 738665112659066888) (lf 95668988559498) (lf 95668988559498)) (lf 122610379350219) (lf 3408231)) (node (node (lf 1433759) (lf 1008900880973905964) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 6493992581253686394892) (lf 3959873587) (lf 3959873587)) (lf 129757741613220) (lf 100059182333963)) (node (node (lf 18143619751945) (lf 123152416636980) (lf 18143619751945) (lf 18143619751945)) (node (lf 42336097181763) (lf 882787997316579350) (lf 42336097181763) (lf 42336097181763)) (lf 7986798679) (lf 1035953267949748324)) (node (node (lf 1008911880453079196) (lf 1035947767908483144) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 6375989323) (lf 3309867) (lf 981901273039798296))) (node (node (node (lf 79790579942186610048679940) (lf 100059450884136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1062946280693907620) (lf 7231916385199915925512) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14832804045) (lf 3391859)) (node (node (lf 11879587985) (lf 981884780365135924) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 6493929535256949604372) (lf 105015642742935) (lf 105015642742935)) (lf 62129454243941) (lf 94567328596012)) (node (node (lf 18143888236557) (lf 8412697182392592056374) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276964839556) (lf 6494001599448057430048) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 3318163) (lf 3489988632)) (node (node (lf 15235113123) (lf 5460866824533992112136) (lf 15235113123) (lf 15235113123)) (lf 6107603027) (lf 3309887) (lf 864776894657396764)))) (node (node (node (node (lf 1335429) (lf 819740898920677404) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 6124994647185017716744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14832803989) (lf 3391829)) (node (node (lf 80999653353768227677749252) (lf 981896874993221672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 5682263784414951669772) (lf 12819226795) (lf 12819226795)) (lf 23623114784) (lf 105562176487448)) (node (node (lf 46732801155093) (lf 112155286896692) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691372719) (lf 738671709728833556) (lf 106115691372719) (lf 106115691372719)) (lf 62129856929895) (lf 1035927979182309430)) (node (node (lf 6375596055) (lf 1008918473160097850) (lf 6375596055) (lf 6375596055)) (node (lf 12101532526851584983048) (lf 7231916400593078714404) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 3211543) (lf 119852807651352))) (node (node (node (lf 4630585349) (lf 864776897476165660) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 6125039683181291503624) (lf 57727112224777) (lf 57727112224777)) (lf 15101255893) (lf 3408225)) (node (node (lf 253963) (lf 94562832252972) (lf 253963) (lf 253963)) (node (lf 132504104607919) (lf 7305586270103599759372) (lf 132504104607919) (lf 132504104607919)) (lf 1876069) (lf 864776899690758172)) (node (node (lf 84023517546408279848181766) (lf 1035944469373550644) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5033730115) (lf 6272631657866327261206) (lf 5033730115) (lf 5033730115)) (lf 16175194289) (lf 123154362794056)) (node (node (lf 53330676293661) (lf 1008911876090298432) (lf 53330676293661) (lf 53330676293661)) (node (lf 15906480331) (lf 7305703380186586021930) (lf 15906480331) (lf 15906480331)) (lf 3162407) (lf 126450682773528))) (node (node (node (lf 188423) (lf 1008900880973791272) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 7231871349203642138632) (lf 26941055131661) (lf 26941055131661)) (lf 999920078253867210) (lf 3441003)) (node (node (lf 2214731789) (lf 8412580083304722071596) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 7305658327697637818380) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 57731273252903) (lf 9060286504)) (node (node (lf 50031738724379) (lf 126450951569460) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 6272613645666841002010) (lf 55531042054213) (lf 55531042054213)) (lf 1933532) (lf 85764591550488)) (node (node (lf 1335331) (lf 126450951569480) (lf 1335331) (lf 1335331)) (lf 7449862223) (lf 3244337) (lf 981902372551442456))) (node (node (node (lf 79791760605869320014209030) (lf 112155286781992) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 792708308187611144) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 3449251)) (node (node (lf 1543675923) (lf 4832313396) (lf 1543675923) (lf 1543675923)) (node (lf 34638576050203) (lf 6125012668180596998164) (lf 34638576050203) (lf 34638576050203)) (lf 62129454243881) (lf 1080958477897957420)) (node (node (lf 121506840682645) (lf 954868679756480570) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687883331) (lf 7305703374689027883040) (lf 56630687883331) (lf 56630687883331)) (lf 3211529) (lf 119852807553048)) (node (node (lf 55528894308389) (lf 6124949611188743929864) (lf 55528894308389) (lf 55528894308389)) (lf 14295916739) (lf 3162439) (lf 774704901304713244))))) (node (node (node (node (node (lf 548869) (lf 8855211860285916020764) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 630578721601978376) (lf 94569074278532) (lf 94569074278532)) (lf 14698569923) (lf 3342663)) (node (node (lf 9664798854) (lf 105557948629032) (lf 9664798854) (lf 9664798854)) (node (lf 3154468903) (lf 8191237149027105013768) (lf 3154468903) (lf 3154468903)) (lf 15101321435) (lf 9059893259)) (node (node (lf 14161191059) (lf 125351036928052) (lf 14161191059) (lf 14161191059)) (node (lf 532533) (lf 6051252713483388846100) (lf 532533) (lf 532533)) (lf 62129453998121) (lf 116557561364532)) (node (node (lf 990878240020267148) (lf 105560230330426) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768159698950) (lf 7453376406470775062560) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3195149) (lf 954857684640038936))) (node (node (node (lf 1204363) (lf 954848888547131420) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 7453160220494521352200) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12618104422856248672326) (lf 3359063)) (node (node (lf 112710479126669) (lf 1008926169741606952) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605737) (lf 6493920523659648335884) (lf 35737416605737) (lf 35737416605737)) (lf 1843421) (lf 117656804573208)) (node (node (lf 117108525670533) (lf 125351037042740) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819292319) (lf 792714905257377812) (lf 12819292319) (lf 12819292319)) (lf 16175194343) (lf 126450682773515)) (node (node (lf 14966595743) (lf 1008923970718318650) (lf 14966595743) (lf 14966595743)) (node (lf 99739700883462732043010058) (lf 7453367401470543560740) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3424537) (lf 131948911951896))) (node (node (node (lf 10000343173) (lf 8412670146501176623132) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 720650714149552136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1794139) (lf 3375461)) (node (node (lf 1187975) (lf 94565113954348) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 7305604284502109274124) (lf 864788446912544912) (lf 864788446912544912)) (lf 1603338648727093284) (lf 1008892087498440732)) (node (node (lf 963857191810515078) (lf 117654858416180) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235326147) (lf 7305658333195195957270) (lf 15235326147) (lf 15235326147)) (lf 811059) (lf 981901276328181844)) (node (node (lf 106113677910173) (lf 8486511185782886891584) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758931085) (lf 7305793463174249873470) (lf 13758931085) (lf 13758931085)) (lf 3326247) (lf 1035933474257109016))) (node (node (node (lf 1368199) (lf 116553870114856) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 8781397851398063046664) (lf 97318390292645) (lf 97318390292645)) (lf 15101305051) (lf 3342703)) (node (node (lf 9731940489) (lf 8412670155297269645356) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 7305703363693911605260) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 131407143526567) (lf 125353386082344)) (node (node (lf 711654513434574986) (lf 1008906378532044854) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377247941) (lf 6493992588950267789338) (lf 125908377247941) (lf 125908377247941)) (lf 15973728446) (lf 864776894657298456)) (node (node (lf 11476967587) (lf 8412697198885266473044) (lf 11476967587) (lf 11476967587)) (lf 16107962572) (lf 3506485) (lf 1026943867054456856)))) (node (node (node (node (lf 286739) (lf 85766739230748) (lf 286739) (lf 286739)) (node (lf 125355869642884) (lf 6124985639985762959368) (lf 125355869642884) (lf 125355869642884)) (lf 186922681647172) (lf 3195211)) (node (node (lf 352267) (lf 112155286896680) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 8191246156226359771144) (lf 7449468967) (lf 7449468967)) (lf 122610245099679) (lf 85770966892568)) (node (node (lf 12013756563) (lf 918839882200645684) (lf 12013756563) (lf 12013756563)) (node (lf 434205) (lf 7231844334202947633172) (lf 434205) (lf 434205)) (lf 16175177957) (lf 126450682724363)) (node (node (lf 2214846487) (lf 119852807815226) (lf 2214846487) (lf 2214846487)) (node (lf 126458200121478) (lf 7010510435711887654948) (lf 126458200121478) (lf 126458200121478)) (lf 3211535) (lf 100059182432280))) (node (node (node (lf 1597587) (lf 85769020981276) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 6125012661583527231496) (lf 22542605918217) (lf 22542605918217)) (lf 14430134423) (lf 3473755)) (node (node (lf 112711552966797) (lf 1035953265466703912) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446953) (lf 7453151215494289850380) (lf 62126769446953) (lf 62126769446953)) (lf 7181475939) (lf 126453166161944)) (node (node (lf 116558232961156) (lf 954875276826345524) (lf 116558232961156) (lf 116558232961156)) (node (lf 1441187619047604256) (lf 8191246162823429537812) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 131957436235950) (lf 1008911878707740736)) (node (node (lf 12819095703) (lf 1026943867054456890) (lf 12819095703) (lf 12819095703)) (node (lf 119860459298954) (lf 7305703377987562766374) (lf 119860459298954) (lf 119860459298954)) (lf 3244315) (lf 4832313368))) (node (node (node (lf 11074117765) (lf 8412724189696705167388) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 7010501413119470108680) (lf 783720904639398026) (lf 783720904639398026)) (lf 1558297154224209946) (lf 3506533)) (node (node (lf 1433739) (lf 94562832302124) (lf 1433739) (lf 1433739)) (node (lf 1080969475564863632) (lf 7305631306099873546252) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 129757741858980) (lf 9060122664)) (node (node (lf 18143619768341) (lf 1080983764853276724) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 7305703369191469744150) (lf 14161633475) (lf 14161633475)) (lf 1859763) (lf 1035945571368353878)) (node (node (lf 123708011454621) (lf 1080980466318344264) (lf 123708011454621) (lf 123708011454621)) (node (lf 130305886822541) (lf 999906876395864132) (lf 130305886822541) (lf 130305886822541)) (lf 3195179) (lf 125351037042712))) (node (node (node (lf 22541666230281) (lf 126450682724392) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577741) (lf 7453250292487068925960) (lf 130304007577741) (lf 130304007577741)) (lf 15101305045) (lf 3457393)) (node (node (lf 10805715081) (lf 100059450884148) (lf 10805715081) (lf 10805715081)) (node (lf 12819292327) (lf 891789699013197836) (lf 12819292327) (lf 12819292327)) (lf 130857387704486) (lf 9060565032)) (node (node (lf 981871590588432522) (lf 1026920777310076982) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 954875284410613892) (lf 7231862355198526914592) (lf 954875284410613892) (lf 954875284410613892)) (lf 3195139) (lf 1035913683047514136)) (node (node (lf 12013854883) (lf 8855419057754612645974) (lf 12013854883) (lf 12013854883)) (lf 16107962512) (lf 3211583) (lf 85765396955164)))) (node (node (node (node (lf 1106053) (lf 1035913683047710748) (lf 1106053) (lf 1106053)) (node (lf 56628540137507) (lf 8191020976244990836744) (lf 56628540137507) (lf 56628540137507)) (lf 14295916741) (lf 3457357)) (node (node (lf 1400971) (lf 126450682888232) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 909801898499457032) (lf 12819243183) (lf 12819243183)) (lf 1843297) (lf 9328558104)) (node (node (lf 29138736029715) (lf 1008911876090232884) (lf 29138736029715) (lf 29138736029715)) (node (lf 96111964126363120197550110) (lf 6125057704176870785044) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15906676909) (lf 100064886734902)) (node (node (lf 4228112411) (lf 7114129466) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 7305676355290286866468) (lf 57729259986953) (lf 57729259986953)) (lf 3326223) (lf 112155286732824))) (node (node (node (lf 872488965) (lf 8043645193033766928412) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 7453178234893030866952) (lf 57727112241161) (lf 57727112241161)) (lf 122609976631495) (lf 3318163)) (node (node (lf 253969) (lf 819749693805723692) (lf 253969) (lf 253969)) (node (lf 91882494649641645491159056) (lf 6051207673089068548108) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 15369789603) (lf 85771235524636)) (node (node (lf 47832447000599) (lf 981901273039798324) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460897) (lf 7231844335302459260950) (lf 12953460897) (lf 12953460897)) (lf 1657386792662138928) (lf 116557292929096)) (node (node (lf 1318945) (lf 918839882200711232) (lf 1318945) (lf 1318945)) (node (lf 182524098150412) (lf 8191237165519779430438) (lf 182524098150412) (lf 182524098150412)) (lf 3244321) (lf 119852807700504))) (node (node (node (lf 13221798021) (lf 94561892663336) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 6272640657369000624136) (lf 1417261) (lf 1417261)) (lf 122610245066955) (lf 3506535)) (node (node (lf 783713206245867654) (lf 1026915279751823404) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 12282388643) (lf 7305649320498383061004) (lf 12282388643) (lf 12282388643)) (lf 1892455) (lf 9328607272)) (node (node (lf 1261021641035644936) (lf 1080987063388209204) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 46734143692867) (lf 8191246163922941165590) (lf 46734143692867) (lf 46734143692867)) (lf 7986798647) (lf 125353654567012)) (node (node (lf 8265006124671624773776) (lf 119853881704520) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7449731147) (lf 3326251) (lf 1026937269984591896))) (node (node (node (lf 79791760533807327459983364) (lf 981884780365135912) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907596) (lf 7305703361494888349704) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14832803997) (lf 3424627)) (node (node (lf 1319057) (lf 1008906378532012084) (lf 1319057) (lf 1319057)) (node (lf 855784546461073558) (lf 7305586274501646270484) (lf 855784546461073558) (lf 855784546461073558)) (lf 57731273498697) (lf 864785695783780396)) (node (node (lf 15944730714125) (lf 8855419040162426601526) (lf 15944730714125) (lf 15944730714125)) (node (lf 56629748359235) (lf 7305658338692754096160) (lf 56629748359235) (lf 56629748359235)) (lf 3350935) (lf 3892641816)) (node (node (lf 1351717) (lf 5682227753418909384712) (lf 1351717) (lf 1351717)) (lf 6107619411) (lf 3350935) (lf 954848888546983964)))) (node (node (node (node (lf 1597573) (lf 7822239228152575868956) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 6272568599774962565128) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14295802005) (lf 3424597)) (node (node (lf 81000833945388945089052676) (lf 1026932871938015272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 5903624713299868942348) (lf 16040452267) (lf 16040452267)) (lf 15101321437) (lf 9060286488)) (node (node (lf 46732801187861) (lf 116553870278708) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575607) (lf 6272640663966070390804) (lf 12953575607) (lf 12953575607)) (lf 110620845065368920025317422) (lf 105562444922938)) (node (node (lf 6375858207) (lf 1080976068271767610) (lf 6375858207) (lf 6375858207)) (node (lf 1477237857281671176) (lf 7305703376888051138596) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 3227927) (lf 123151745187864))) (node (node (node (lf 1409392645) (lf 8855301932278463594524) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 6493974564656153624584) (lf 57727649128457) (lf 57727649128457)) (lf 1761493) (lf 3440993)) (node (node (lf 647199) (lf 954857684640104492) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 6051225687487578062860) (lf 106114751766673) (lf 106114751766673)) (lf 57731139018789) (lf 85771235688476)) (node (node (lf 84023517546408279781031942) (lf 116555346772020) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 6493992586751244533782) (lf 5033746499) (lf 5033746499)) (lf 16175177905) (lf 126452897726536)) (node (node (lf 53330676293657) (lf 1026926274868215872) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758980237) (lf 7453277332776530870314) (lf 13758980237) (lf 13758980237)) (lf 3211559) (lf 7114014744))) (node (node (node (lf 319495) (lf 3892740136) (lf 319495) (lf 319495)) (node (lf 3020251173) (lf 7305658325498614562824) (lf 3020251173) (lf 3020251173)) (lf 999920078253867162) (lf 3457387)) (node (node (lf 3288473613) (lf 864785693569187884) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 747674510937079820) (lf 1499191) (lf 1499191)) (lf 61029808136231) (lf 9328721960)) (node (node (lf 85231410240267290920763402) (lf 1080990361923141684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 7231844337501482516506) (lf 55531042086981) (lf 55531042086981)) (lf 16040845503) (lf 774704900767711256)) (node (node (lf 2617548835) (lf 8043735291414593568844) (lf 2617548835) (lf 2617548835)) (lf 16175079629) (lf 3260721) (lf 1008923970718318616))) (node (node (node (lf 79174032212100) (lf 116553870164008) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719403) (lf 7305766411889671651336) (lf 3288719403) (lf 3288719403)) (lf 53332690034775) (lf 3187075)) (node (node (lf 1812127763) (lf 112155286782004) (lf 1812127763) (lf 1812127763)) (node (lf 532539) (lf 6272586620770541846548) (lf 532539) (lf 532539)) (lf 57731273269289) (lf 100064886702132)) (node (node (lf 121506840682637) (lf 963875879145439290) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 792721502327144480) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3227913) (lf 123151745089560)) (node (node (lf 55528894341157) (lf 6272523563778688778248) (lf 55528894341157) (lf 55528894341157)) (lf 14295916691) (lf 3211591) (lf 774704901707366428))))))
set_option maxRecDepth 524288 in
private def p21262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc5a66ac29d04a9330e02f8cc2986b03fc02e8c3498e3019c6384c01812e3002126c09704992fb607b8bec816b024c05a4bd780ce2f5a111c06704450eb604c83ac8457019c115422780ce089a112c067044908a6033822884ab025c12a424f812e093a5efc09717bd05160328144829701940a5414d80ca0532059c093016502c604980b0829301940a4414780ca051a0b4c09502d1059e04a816682db02540b6438f80d20e3a63cc09718f1334e1a4838a99a30a9406b4c5f98be01d2615c065185531660718c58999f14542ae4ccd80ca068c0a24ccb8506039419682b29907065c02f82e1190532462528bf0871b0084017838c8903120409f85a30bea0c6a240c48119220c6a664c4a907dd322e0d384a303a5313625181d4872301a41c84c1d989a17d631b85f48b8b322c2e245c1851a065c17e8c1d0636170433d85f08c2317dc3084beb81e2035a2d5c67f0b5520de41b82ff10512f8607e814f0271164e04a81ad1969030e04b8be08107164c0614045808a018c041457780922faa043c0c901a2021a03fc023003a01fa050c5770141329e078859f80c6021a2c8c05b0186016c2c8867b0b3e329c09c4cc7811e316a662c5fd0af519d633a865499530cfc6544c3d987a030a661c2871839330607c8cbc997f17fc307c6810c1d32f604b829301ad0ebe04c83ae8b1b016c061858d0cfe15ec03c8005194132ee16180d69887030c621813a8c03030c2c685910cfe19ec2bd860100ee001c1bf4cb981f231f221ec43d06dd31f60338c7c996f0a6465ac0f901ad32ce2118c5a99630b846144caf85c2316a652c0e307a63292656c0e307b2137465245978b2e030a655c05b02a604ea654c5090751329e16f8222994b08fc1cb857380b615ca63ac15318e9328e2c680c29943094410e4c919922030a33ac6830cea152a64fc1e704f5327602981289937016c117803b00e932662bf85dc992f054c0708233050230a264ac05b007a0e6403b4c938316032406a8523063214c419582cc9853016c62686370b8a086c00780051851313602d85830b46313261ecc3d043d32462c985f38cc617ca2eac6370ba930c604b8c3084a7079c1294c8f83ce09da646c101183d181e2fb8606991718dc2d94c89860220922bbc5770185321e027826b03ce081a2c7c58f018530b617e80c3185a057a639c09718e5094e04b826704a5317e62f81c0990b079461c4c8381fe04e2123c2fd048d30560338c1499030fd42074c7f85fe270263ec29501ad31de63b890898f70c0c4844c798526095263bc2ff1235261e1808307130d31d602d80e1031e070409c8c450b6d20be180882e98e707b414d825498e30a5411145cb8ce2172a60ac295182918ae341862a8ba331142e845958b2a030a30ec6830c3931be0e7833898db035c635c0190101215642b830110a91ffe18087fe983f01940d78c1e98d301240404c6780c603cc0434c658366035a631c1e309be0882630c67b0b81317e2db857f8cf615fa62cc05f04663162042c063008e021262ec1530381316e02e80c3188604fa2edc0f7095207622e7c5cf0bb60ad262cc03900e9161e34085869847152c611864698a3023c02f81e318a2092462bc5bf18831a042e74c3d988217022dec05f18a115de2c6867f0b0915d630380c30aee165a2b6c5bd0b8a15b42ba857b0c0a30f262ac591018515ce061858d0b2215b42b9857b0c0230f661e807898a719ec3004c5183c60872627c33f084a0e1a626c075000604e2625c04917d1312607b80d68bb71a042ed4c478132035a61fcc3f0185311633d859e9887167c620c67b0b2130fe2c98bf9027117862ba85e0987b001c1c0459b8cfe166a61dc05d007603840a98c1980ea030c60c857a98730a8461bc06705de088a2d8c6630b61309661285bc986b065409c4c338cfe16f22d6c6810b5930c60f382548bfb19fc2fe4c2f818630b62d686810b1d05ae04a816a985704040a245a18b42198c2e14c29827201d4613c59b184b19fc2bd45998d021662611c6850ce5083e04b820e8d6b05d435a4c218aea171232dc6830cb5307e178814484a3171406185750b29083e14e82508413082400e820e82df02540b74c1d83c6086a0b7c10902dd306e15980c30bb2306633f858c982f019c1508c1583ca088a337c41f025d15e62bc866e81cf007c01882068097012c040408381ce020a609c09502dd3046293856283df07bc0f88552980711e460145e38d06178a2f5c6850bd5303e1fa8410981b11ac2ae42e5826e0b9233bc6770a95187e33e861e8c531a143144c0b8c36189e3428626981330142a94c0786720af616282bd01ad3016016802f0975300e0e580a70309093614e824c98030a6c1274bff87e6103a5fec01b005e0dba21bc439086e044a1d8c09906920ec25fdc2b50b7a19fc2ec46038c062fe633185a097ef07a40f5855297eb01a41c6438b80d20e2a5f9c09907612fc60d3849483b703bc5f441d583b603240ea4bef8a3215725f6c4a507dd2fae03180f101052fa6031808297cf127c2ae43ab81320d0c1d54be580d20d041c6408180c603cc04043ab87720eaa5f1c4790ab92f8614f825097bf07b412646498d0619225eec51908e21572228c3a308a12f5e2758bd697b7153427884ed0546088a5ecc3fd07fe00ca5ebc1ed053608aa5eac37b0735) (ReplayFast.packedGroup 6 0x15741868a4f06021bd2527c019005236b428b820a8e2f2afc38b82fd171e293c1198b9a8e2f2e5459e82e117151c1e28184c28dff024c0138019012e025409781870ab609dc180830d0de91b0e37f87168d6f026404a84691b5d1a9635b86c30d2e047c35246c38236046438346b78d221adc08e86c28d73367c6d186b89b3f0c146cf42e58ab20b92605c3f3082110a62ac8137023610a4605841098c717a43124b658126009c00c809518c6060255fc093012e025455f8b6504ba2d9a6d7c3fb08c536b60498097012a09cc13c83370ab606125aec0190052081a560c093012a2d6c57e817915812bfe28982769587024c04b809515862d740bc8afe9a6f0f4c69b4dab803200a41054da9813202546d3c401091a11926d2c26d0595368e18086b68dff0c0437f4da1804e03340a2471f8e3e0c1c3804d9f861e1c026cecc950273309c09c489b852a32fa2a1c8a311360d6c44844278a8615142134d9b83e607d42a94d99811e09fc2ca4cbf83ca08921d4c3d3067e0e1c65f83a88ad7017c0ef856a9b2f03d419b82c69b2b0f5c19f84df070d364e07f8c429b230eb45f9846b1abd363e04883d50c853636146819f18a9362e0d581669b13069406b4d8781ea069c06b4d85866a0ca26c1c4af098933b602b8cec9b0306946c04a45948a0dfa6c0c44103b10d36218834d0ac213945fa4d7f80a604ba6bec4eb045535ee14b83288def1bdc18386f28a4314242904d79812e0a7406b4d7787562aba6bac2a1044535ce07e80ff1539310e02e8c429ae3015c0194d6f87b613641c04af9835204240a64af795f210c457b4d6d83560a7419442cf84de03ac05a42c9859e032c1644d6b84ea09dc0bf82709ad311e405781889acf24146b2c30d11a9358e413830b12f9358625684c29abf100422f41338206059a096c133003604b26aec34917e9356e26083758c9619721b6c36d003e0dd26acc0ed0169355e30e8649098215142074d5587f610826a9c54d099e133402b834506dd354631e84989a9f049c2104d4d896e12d40194d4b87f6117265dc2bb1975073629580d6839307340e480d68e4f0b0419c470f8e1e0c043934d4980be18146298c211a8f3154005821c9a8b024c07480d69a87006c1034d4188f2300c06b8093030934fe1a0838a8ceb19d42714d3d80a202ca69dc2fd063534e6029820a9a6f0cfc1cb8cc58702331403c4d35834e312233bc05d084a19dc301813e8b0b00fc02e80dd1a6a19cc2cd8584969f2d441cb8b4e9a6b05e404e431785060cb418b4d33807a038c11f839900f134c6141832d0b2a17d418b4ad188e60622522ccc500ed28165028a4501b62b42502c0e101ba2812697c2990a7a14ba696c1a90212059a695c51907a134a60d481449a4f066c1708138890b1004233848508b9349621c838a9a47059c0b5811108b9173e12c81e10b9d345e21a81491a2e0e2a690c4a70ab9347614c8d1c9a3f13942a94d1d8a7a0b3268dc093030d346623b855c9a2f0bb468ac34d0696154a616c08f051230b2612cc250439320e1708c830b42086a689c6610c5a112a2e8c5d1049534460ef8c9b184a086a687c341086a0e2a686c1b10289342e19882cc9a130cc41944d0780362fa2682c1af052e0cc417883289a070a641634d018a7e157267fc5110ab9057e17e819702bd33f61668cfb8a2609e267cc297036632d267bc51117c533d60d98cd099e7108c0a34cf189ae2fd2677c147005e0e2a676cca106e533ae14084db0a66147a674c439071d339e1a0836e97f70a0426d853317f60872672c425027d336666c832899c710cc0a54ce186820e4266fc023040d337621184d7072109c6138855c99b711d42ae420d97ee083266cc2a50ac132b619982fa8b9f09fc2e78248995718a42254ca987921572652c59b1869070607f818d0b12162c62285b90272070416f8ca386560ca2650c347068a154a64bc075184e30d2649c4890ac1318e0978c5188ee0612627c0f707d130f60a98c348bdf31042f7459180ce1642240c19f090130ee1ee8c928143022c0504be180be3282342c05f18791a0e0488ca48d030a04656456d80c215b233fc18f1875170602f85c0848f023c123467d812232a233dc3dd090519e60308c628cef0f546274673831e2f82338c0691969199e0c78caa8ccb063c64b4663850e314203cc05b00f101d602d807480f7016c03d407780b601da03ec05b00f9057e046815e8437017c10d4249811e09220b0c08d02c10e0e0308382870301841c0409d811602721bfc06106fd0e1e0308386870b01841c2422180be088210ec05f0439087e02f821e827f017409f413b80ba04ea09ec05d027904e602e8138874f02441d3409f8116027a125c08f04950ea604883a88cc319f433b45a78cfa169a325c67d0c9518563418614802b19ec00a46438cfe328a2b5c67f0ad517ee33f86608bf317ec2fc45e98bf617a22e6c5fb0b9916a62fd85a88c83190c32046238c86188a30cc6430c311836321860c8cbf19c432f46178ce2185a305c6710c151936338864c8ae31a142b846598d0a1962329c6850ca517de2fb86668c7317dc31c46378c6e199231ac6630c6916e633185b88adf1a042b745bb8d0216ea2a5c6790a9515c6339854a802b15c400a456f8ade00522b5c56b0029317e070805b18bd335e17e81970512)) (q (ReplayFast.packedGroup 6 0x1a40328ac78a9a10ea399c733094e2b1a399c0c70e652b1e390855c82fb0344063817d03a529fe07182330502190c621857b000601d253ec1e317c116f614385bc8e43031c1e2872107d529ee1178d1094e711c41b74a2d89be1ab250bc0171ab227e6289855c8ea70ca453f4743845a36f2337c06d0e8601a4031866f09422a3c54c83930ea62a1a213c42709c119be036866f07320e5403484a117a519be0368743094219ba4fbc025002e0dcc28a836e8ea7107c34c466f80d2008400b87530cde2f223a9c3970d32107c5e74751818e0fa23a1c75100d21d0c5974751818e1d441ca8397165a2ccc25087328ea3018c50b8743894201b22e5c5e50b96090239ec4b3099d0dde1bb8a648e73183c2df4737851a32c2399c3e9093617e2398c73116c205dc567473182f205cc563472f80d2019459c815116211cb619981d88e43009400b85110a1e0dc2371c0250dc51c6e19f83a68e3306546c946ef88d21572373c6e5141627d40ba8a088dcb1b944fc817714591b960bc817313ed1b8e28883ac8dc3004c0028cc48dbb143c26646d9895a1302369c3010e411b3e28b855c8d8f047420a469f85a212b46b0855718451a7611085a1027d1a660108017025d1a2e06383e90936303232bc49b0ab9191620e855c8bc7031c1f48cdb0937031c1f7851107d10dde1168a7c865f01a403382178a4e13ca08bcdc306e501b619785e30d9e1b7434982f9018e018c010801707de0fa46df85110a82149c375806d042e10fc370812f022e047450c421780d2019403186e31b8e0dec51241178d9e1a4c034806700c6008400b86e1025e047450a807189ba283a036c5e3018e0fbc1f48511065e36fc2a085270dd61bbc258851b0a621b74372869305f201b41cb839909ee1b9c038815302a2371c24d843f0c7a1b8430e841480e31b3c349806900ca008400b8b5306ce1114370812f023a2bda036c69300da01c417c86d30aae1b3c345832b00d2019402c8021002e191410c82170cae2d3c5ac82b706f60ddc2ee86e3002a10fc08b812f15f5195e17c86d30d26008400b815302a2371c170843f025e2c4c1998b288c8b019c0328b4909c6054c6e686568bc70cbc17c80c700ce019432283ef07d236fc28885410a36149c34c80730e321c0c39f874305a208542ab84b10d3a2d245d884e302a208e42f186548d3b0344063806700ca08fc5a281530aba1a7c5ba4699818e0fbc1f485111b7e1504293806700ca018c01080170d8e1a7438c87030d32287409b8739087e1cdc097811d141d1b1e06880c700c62a642af855d06721a7e23c81d28d3b01a4033806309fe1c6c34c8a5f072617e452e469980ca018c11a8a7b1442157c1708a728c8b1a6434f80c700d2019c03183ef07d236fc28885410a4e1ab410a84ff177629941ca8bb90bf30f0c2ae432f818e1b6419786450d3a1aa40de85f90d1d1aee3568dc30d551a760df81b90d8e031c2fc4645818e1cbc34e81bb0d7617e61f78cf707d10cbe06880c703b201a4033806307de17e4197872d0d3a01cc5218a3d148e137428287331b861cc22fcc73d0d510cbe24d86450bf20cba39ec06900ce018c39e8073148628f452384dd0a0a1d4c6e18750865f019c0318dd3148e2de46e78233065d374e03380631ba628f411a832f147d374e11f8b75065f0cbc29e83130ac51b6636c83070d9d374651e8235147d373e033806316fe291a5bac237047e2dd26e6c6410935372e236855c964f2c9c508823716413726356869f06f61a9a6e3c6930dc604dc3694dc58a2e13526e1c06900ce370625984f09aa32efc6a84dbf8a7a0cc42b1431783220c5a6dec28117c115b62b6821c9b77043c08281829b7311b40c44db7851e08725bfcb7f04662de222cc45918251c2e0f782228cc711240b045d7832a03fc09f42b186a2154a156c287044105ee02a8370826705ec09942a9833604fa124c0910a12078c1248be1043a198c2e382ad0bee147a124c2a90492175c62085f70b1e0ac428f42a985560aa4385851e9b6b0f8406b4db386a20eb2317c65f0c5d211e6d98db50eda04744234db58232047c3eb4db38f42205408d893a9b63149c2b043f987f2154a6d7c35d082a1884312864d0bd213142a382dc9b5b0d746d0c4af0981367e18f85649ad7100422e8d5d0875356e0d28d78984b07f416e85e50bce193431184c30a8a10425dfc50106ba355a30cc6190c9d2e562578d5b0a151c0628e84b10a1519b628c80af04ed192e325866c8bc7178c16e46f5984a01e2379c6f30e021bd233ac2150ce91bce18186f28acf146c2b34b8f8a962e2e311840e95ff143c2ae470588ce1c12379c3010de52b8e0498019012e00a410582789597024c04b827704e6145c6d54ac38126025c1608afe957f156c13b46c3812602543614701861a1c02527c3d70a461c2e31b85948da31b440fc81ff0dd11b4636881fb0e151c5e0fd8709895e130a382c099012a121c23046ff812e2b0c37f817502ee2c2a37fcac30126025c552817315951b0e23981cf03091ae66d080cf018a02640498019012e00a45f482230d722d9419b8333039e1b0c37f87010da2293c10386f30e2e07ec3858715048a2afc2ae847908da1c1438483a315c609945df4abf818a145428783ec8e2f025c38b4a4f866e025c5278d6a8dff2d9419b86ff08ee) (q (ReplayFast.packedGroup 6 0x28f2135c749023a1c32134c0630cde291a108c0150422110c21f8043808601b2108c11706a600540348065004a005c1b986a31b86372422086a900da11f421d83f1081e187431e849c822f045c24b8041029e0054012801700da1094353843f06de27dc2fc41178082053c00a8025002e1aa42208443022e37220e1c1df0e850706250817d888e1252091c18f01ca310a06ec2df1ad902c60c780fd01ba31142db81c302f22bb204ec497031e038406980c7002e027406e8c4517f216dc2c081c3038a326c0b8832b016602c41ef82cd04e22e7206ec03f179d02862118666813f063c07080fd18b208cc140857b0afe166c619866706f60de46a3409d8e42031c1e383e90c8a1572021c4250d4d00fe0ce8039884a04ea00ac66f007e0104034801500862df401c809d04de027c06380170166157423983e8813f02741378ca8813b01a40638017016a02845c4403980d2019459c80fd00ce2ddc08a872f007201640128017159e022c06d817d0382162404e809f04ae0ecc06e8b711936077c2be856f0b320d540918b83081a0dba0e0c069159e036c0338b77022a1cbc01c857f00ea08dc5c4417d80d2034401081710381010e0208069002a00fc0688021008605c40be81c182ce1cc20bec041007e0054034804302e20454397806716ee31642c185e1050208cc07180c7002e02c412b830b056502861cc83c71705010e0348065167203f408a872f00ce2ddc62c857b0afa16642c380e300720164091840d00862e0c1ac8357013e1a845678b7b190e2dc42b580910d1a0efc5c3404380d2009400b836f07660f1c04f8ace802b00540c7806500d2064c5ab803f0082055408a80a117ce127c0218a1703121a3a050c06500d2019c5a3815501c200e406383e907662d641cc823716a601d41e3857d157a161c3494015807e01040aa80e1007203440638069004202841f4849b076605f4134855d08ea11e423583c302d21cc434486c103820e641ab80150b121a4c577401582aa038401c806900ca01642bf807516b2311407e8673042200520e0c0d301a201a40328aeb16a62da434980fd038216245e38c451a4d09a6063849b19520fa20bec0c707d200fc034804100ce05f456e83c717660e645dd417d80ca01a40338b4701fa031c1f483b309360554070803902f21a4c2c4858b188a16e433381c300da11fc2ae868b08f21b12050c17d094e02820bec03f0082055408a8ad100861a3a06ec01719bd010e0688171004201a4020803f00861cc40b4846702f215743908aeb07322bba021c171018e005c0598471014100fe03480630082019451280fd02fa19bc521814f031e04ec62285b7007e129c02180dd0dc5010e253849700c601a40328a25031e053c0e181790dc500fe031806900ca2894020817d0cde290c0c780fd029e04ec2d185e10b3a018c0348a43018e0fa41f785310d3209a401f804314060f1c54142698766161c031806900ca289407e806714be01643498a03078e2a0c1df8269151a29b419e86a084d3031c00b80b104ae019c034806314be09ac1348a5314ee08b414080e505691a4e0bc869284d7031c00b826b01611a661d9858700c601a40328a25148603f40338a5f022a034c02c802302e235a434c8a03078e0efc5418a8d00860cf4350824f14d91a8604781e30add1a6601f869381ba027a337c0c70cde12a41f4849b17c519be06880c70952074a322c025002e11bc539417d82fa018c0348065144a01042548a43029e018c0348a91088619141ef86b109f6140435d46458d4601a40318025002e1a841b783591505178e266854d084105f621185e30889010603480630cde1ccc3498041093605f43228a1482fb126c06383ef00d2019c032806307b228b45098a5d14462a240be819d084a13745208a9314ea14f434c84f3087e1d32549c4dd046a0a040728d49070e00340098dbc945b126c03183930c8a2862020c6930e6601a40318041145a12a45214a2d80c628b42548a40945b018c2548393148d010651686930e6619bc0348063094e32c45418a9100d2018c02086e39406028650b855c8083064c06e80410aba034c034806300b2008c050853f0a2614ec3718a77049e2a4c546828114da0f7426d82488143034c063806900c6016401183eb076614641de824f151a29b41ea8287014209741658a769963110c6584a17818e0f2c50b83ea99631ccc34980630d32284c1c98a18984701a403384f0981b01940318b2f94460e4c5144a2d8d261ccc034806700c6297c52e839314c91a4e0348067145a2cbc1cc8bbb0d262cbc1cc8a2d00d219145984bc985c21992322c021002e19140974693965e0e64516806900ca2d645e48b8902a6034c06380690d2608cc1178bc5175614fc6d24bc98952126a597c0690e6628b45958067176601945a98b2f09362f2c11b869302a605f45c14b2f80d21ccc5168067176601945a984a91706054c59782370d252d862878b4f89661332597c733145a01a45e54a2d872e0e543998b2f072a1ccc1cb8b4f095228b40a98b84969f28b41cb83950e6601945968b4f02a62d525a7c49b170a05f60be855c945b19bc3998395072e2cbc212819d07b22d3c343806900ce01645dc8a7f178614f42798a2d17a12d3e3378733072a0e5c5978425018e0fbc599c4410d4d2cbe0328b5495ef) (ReplayFast.packedGroup 6 0xb46a14343868600ca6b0c30d1ac1364e07c83e89b1b0b0413d4d81860e2412606cc13181935f617e87769ad310140894d6382c6117a4d1cd5f0aa524e649c83011345357e16b8d5e85db0bb42a94d618602235269dc4011a75357e16c80329a9f0a8c1124249851e092253fc05f14fd21e620282d90aa5217e43c82ff060e217a43cc87910c1162e16d8ca0828701842c54107828610ea082c105020e154a6a3cc13030134ee236845c85a70b4c1688966933f0c044cf4d298812117a43cc30110f1349e05282769a3711cc2ae4d11814a0afc13b4cdf880e0eb2665c3bd0ab93316257850a89c314742704cab823a36ba12dc4f50a3a096a1b0c36108411436186878884870aac121425f8a4e36c467c854084b7096c33586490cb61c2412f850c984b32ac3234b2f892a1592475c35d171d18360fe8b2e8a6f140c61243758c1a193a131c8eb129d096e257853704b6098c1ba850d895e14325dfc1fb0ee9221e281888681df03bc0c4482f977e20ba658c4b10aae1474271c21509c532a61588bf28c5f18bc2854c8980d2035a643c0310815239618688e49907249c18389be98b313dc6b04a8387460ed21cfcd570c120e7a46fc8df150530b648684c698470d7c5224c0d83060614605c04d025d3006151870a97f7133402b82068ce712cc3394bd18a362f1e23e856088a30aac29b44038806154a227c3a308a2113c2a28b9d88fa2e7428546698ca619a25dbc35917fd2ece23e8498973b146c2b04b8b823a303a5c3c2a304452dfe25984d096fb143c39e440f87ea0e8c1ac840f076a03a630b8620816b060c0c380e901692dee00e803106dd2dde06280cd03b22d925bac0951a352dc60c1818701d207625b4c343075923ae18688ea96af0e2c2784b4797ee081a59cc51517c5237e18388de90bb07fc0fe885c96670a542a04b2f83fe216a456c1f911592bde23483fb15df015c029842095072a0c4634a45948a3682575c35d1b5a29165c5864e900320045224a7583fe07f442c4a45948a29d2400c307061e2002402c30f1009181631b8604882304742084add884a2ac2451c1f911452b3e1888814957b0b442ab8570952712ac0fb84ce8ed304743b44a838612246a400c30d100129d63fe830910190ac61a782b094e703e41634a4586162912402c30d1009237e18688de948b0c4445d40b3809e02ca516c35f17fd28961a483ac8fcf06f40dc87e68d571aac1878c8892f30c14407474d8e9a20e2356c9790d590da623a83691a9d25e6183830112f1268618089a0922f241417f891693030c1c1808980942f240c17f8914942b00b46094a1382b606124fbc2d105b925f6017801f025d244607b818490230c14408490d8c46193a1a8c351068613320fac1f503ce133a447c0f707dd20f6187884a9067196c417c66b0a691d0e07c82cc8d831b043a14827880a154a411c405028210ea3b3c11f023a1d9a3e2c01f04151d463a88301060e25f23a8c90105fe2442270c37b09c11b861ae8bfe8d771b8435d470383fa2c72362c1a101ad130e00a870286eb0dd426146b18d8a1ac23a6c1bb0f891d262808dac8e872064185891a8e6706fc3b0472f86021d92390c1a103ad1c1e383870d861e0c044154707920a0c1440946e386020c3c41346e1861e20ba362c307061e0c0441146c1860e0c3c41e46b18d620c2c17f880a8d77242418288188d63203418288fa8d5b243417f88fc8d57203c18288fc8d53065c61646a796ea2dfa351c05f1b1919de0ce86768d430a2469d4699851a320a349c23517f5198e0cc866288530fcc21442478512091a33ec3d30cf919ee0cf867a8cf30a2c33c468f854635f2346c1091a5108460d682108d17137c1df4689853e035a343c4311a7d19ce27784ed05420bbc2188d3f09a219be0f282228caf0474605464583fa1c1a300c31f0ac516de14a82288b3300b400d820a8b171804000800d148916260f282268b0f153c278456d82a61cda2b5c0e3077d126e1998d8088b3096466543bf8dc215b2156c1e305590de62468d5e86af0c0417f879286ab014c098433d9ac60bfc182883284df12cc276426b948e281c5148585143109a61af835d111d0846088845883a3077c146821a822f07b460040fd81de167a04fc109183d027604e809f0ffa07f4402409f83f207ec40a409d8fda1fec0ff87ee80db0b1c28982cc80b303d40e881d9058e0b34021c47313f1009614a8224802f137c6db4015804a005c00a8043072a0e5c3a8865700ca0f0c5aa4043804a031c1f4801700ca018c0128015093615741e18b2e808311e40c44025802e00540128395072e129c032855d0e422d52012c017002a34843908c0c802f19bc020802502a21a1c00a8397072a005c07e80c700ce016404e804307de108c0368b85177206741ec80e1013e310c5e1828f0a7a2f42058c47508410276020802502a200541cb8395002e03f40338059092e12842538b8501c2045c5db809f013a02c208bc041004a054400a84251665009600b8041002a00940a780630cde09a41c98a40804b005c00a8025008601b408b847d15ed045e031843f18461a8c24d86ad099a1aac1ae84f71511009600b801500c6110435384a1084a2a1c1c98a98802f0054020811704221c840a880170836157200bc025002e0dcc6e1806700c609a413584dd0cde)))) (q (q (ReplayFast.packedGroup 6 0x2a945508259154d037e55084bf1555018663580610cee1b7c06f84d909ba0b7c06780930032025c0148095044a082c5248a57145e27f453381e104c2053452d86a10bde091a0a6c2f10abe28741bf8a6281bf1ca417c80de80c319dc03086de81bf0bfc39a4061819e00a41158099012e018406f8a610da2299c26c875881bf033404c8027012e13743aa871d01be108c0a683a70d5e04dc50f8a2714560a1c1e9833f0a1214943028d6e81bf13743aa80990056006404b874f087e1d041b983930a0229ac5428a8b050e0f4c19f85091c15018603084dd0c621d52030c0cf005208ac066802700c21c7406f874f029a287409b86ae8c631d041d3c5050dd9037e0158019087e1d041b9839314b901860678029045603340138061028a2872030c0cf005208ac04c8a6107a6024c4fe8095145e025c52b8061019a022407f819506fe298c2af8a5b05120bf41d384230942125422381610b62020c06f8d2f14b10e9e04b8a57012a28bc52d82fd0056006439184f707261d2c52e843f06e50dfe04a8a2f032a0264530833f07a600ac00c84250892120c319863118a6183c1bf83a707260ecc1b88a5c8da3295c2848a668d9b1b5c17f86da8cef19dc37d8c11019e03140498019012e00a410582cd04e61bc45258a690da208ec36646778dbe19dc37dc2f90d7119de04b87530df602545188a0309ae0b7c17782f109e6287c2af80ff0cee29c237dc0cf018a006401489ff09e6149c166820b0de3024c04b82730dfa1bc428187570df6091439246f18de237ec12286d68dfb1bf43ad82450e55280e06780cd065127fe0678029186d1d4e06780290ea630dc04b809914de025451b84d7019e03140448a6109e60a1c0f1855f0a4e2a540cc83d917c208d46858a788ea7026404980cd140a0ccc2ed46e993fe292c1328a688dbf1b7c04980cf018a006404b80290dd20be41058a530ea633f413947538126280c04b8a6d04c236dc366823b14ed1ba626b86b9019e00a41118a5f0032393c04b8a6d04621ba462b85bc8dd3025c53681e3012a28d40498a03019e033413082470ea51b7e72986e909f213dc36f46e9819e00640148e510dd1395620084649ca71bb40678019005239461128a5f0462393e1058a528b97172c16e4e4d806200bc16d4e4b8a2a1332724c47715fd20ce28088328f5312342b047638f1e1ea408f87629c8f2b0c37948ed88b62fc2456c86b12a207ec461485d90ba22b44764e4580ae082c721c03106e5390607683ea9c7f15ec03a4d3d878e34f2271c55709c538f62878e2b0a8116de70185b70a810d461a883ac9c77147429a4e39814a09ea22bc43119a50d3e1a7845717e538de15082ef0e1538d628b827a9c67145c26746738ac619cc2b04dd79bae00ca718c50f1bc138be249856485c7085417144e189f613821bbce2f06ee2952717ce2f046608bc5d14e2f972208e45d84e2d885e1c2a70dce190472386a715c56119f2158a612c3f5095e0d7c26083a3184938a623b84209c4f025c14f8c489a3b0a3410f468b87b61a2a5afc3371a392c4614f8254959b37742b24ac586b6130218eca21063a158a0bbcac502ee05cc5664ac5958a05e45af4b0396062ab2580ce27154505d65808175161d2c0e58881751605389e57e817516112c165898ab302ea2c125b1c17902ee2d8a712c23315bd386601d8e189c4708fc03e4e21846637a270fc1ef044938765fb8d3895f7054c57d4e1b99320aca70cc23900e92bd606483ea91b30c0446c4a218362052a508caf5144228422c5c031005e162a70bc27f056d214628b84cc907721443b781bf107538560f6829b0445384e6fe8229021a03540a24e118346060a023c047025d383e0a581490192341a706c349072120d66a48381001b00340098be08f8708f4507476b8f8606fc0de876a8f871f0c0dd88349c1713641c386050a3d382628982749c0f119c243845e9c0b04040a44e03854608a2700c1af0295195e30e86568973149c2764415823610521c4c4b9071213c2419c35b0c9714d432584c08a1720cc2854dff80ae0d0a1dac48d1a7503a61da80e917fd15ae140856a9bfb07bc1134dfb812e024c13986cc98cb03cc0318c649bf3025c14d80d699cb06746724af582aa054c57a46098c3a1822396c0d1018e1cb2369c0e300f10b8e16a82e28987130c00a86d29bef1004246843a9beb05440a78a469be7144c16085409be301a4033806509e2153c17b4def853e37b66cd82549bd713ac6a746a1832e1a82694c46d1a51373628b8dcc890301742404c3b852230ea527c091149d30fe02e8c3e9a6306446984de98b86160403a800504391c660468718857f0f7c1d642b9857e0ae406b4de789720e2a6f2c561054a15926f1c649098d378612f8c109bbf01541b74d878532361a6eec3230642035a6edc3210ac60a646374dd9812602641e8471b87aa112438d4dd79abe209a6eac4b506ca1332510c155029e28826e9c1cf15a1373e1fd83ff1825373625b8203099d07d60fa82549b9306846094dc7831206140818d7e9b8706940c04dbf931e248e1808922942b21a41d188648df30bfc45c424f942a093a34ac6950d9a01cc37c434381320d0a4bfc30112fd36de06280cf058d34a60b28d2897f7015c26641e98a9e07a45fd4daf81960fa26d6c1ab1825369606483e89a87) (ReplayFast.packedGroup 6 0x2a9c552853d04ce0b2a05cc0b9031627d404680ff155a13641ed83970ae6200c11e81e5154103fe0db813502b606d404680b913ea03fc0f28aa1047a19fc0f783d7069e2aba07fc0ff017203544fa880307ae2abc3fc834903160354068805913ea19bc16f8d9d1556015c5f283431abe13a4413838a900703fc046818b01aa164205cc0c901aa03444fa80b905160a441428aa515522a9c0f68d5b035e06ac54f8a9b153a054c12987f9954200ec11e8c970eb30b7c111471180b60a3c26d8be10c86001471f469380d2016406b8d7904fa0a8414b8aa515462a9c0f18759043a038c2e385f719d614243498aae8bdf06940d98a9f0bde2ac2011c1ed154a0794550802900461fe427581e10e222ab23fcc42300620e4455687f5884a1eb62af8ab08f0f09fc3bfc0f9154d1de61418cb9154d1dbe70a8aa48293088c01681488ebf0a8c297475d87321d6e5fa834115551d6602c84db19a22ad2291c4d705362a9414a8aa705462ad402e827d1b3218dc291853315651a760cd805d05c21a7462a8c5b18c2003c110469d8012002c34e46ed811e078c0e18dbd154208cc376475784fa0a5414b8aa31552078c17085bb844216842eb457d956a0f6c1ee83d7155a2ac4557848d076109261eb824885eb2fa44fa4201831e064454d82f5155107860f080f313e907860f081f709d62ab455984d701b200ec1cb823d00f234dc2be8aaf01f216ec553825904021bd406f475582a6051454d475384fe09646518e1a8e9f3214550474b801e08723a0c06317d51cd60b881668e63023c1448c548e570a041438aa719822a92394cd1507151c966508d708e47019c70c8075154200d40f2803d00663284555471f85e62a6a38ec1b1028d1c4667a8adc8de30f643788ab08dff19bc55046fd811e29f2116c22d0df708cc37bcaa118d227d237ac3b916d11bc61e98aaf013231922c6c4db0dd21632349c06909b608d46bc8aa503c616f43498c3304b215ec5508a2507722aac69986ed989627d2374c00100161bd2372c0691566016469a852917d91b7e0d78ce28db702044fa449b83161b6c54f8ccd0212052c54e819715520ccc24d80cb06511b6e0c6868d15391b4626f833b07b60e1a366c0a503110c2635a8303061223ea216c42d0aa51b2e0708c5c8d931b24130825915751b2655b825d167d1afe35f86c9100604743fe46c98232046c45f46bf8f0e1d7c08f87828d7b11b46b146b5860e0c3418088cc86af0d5c3d683070f211ace0a9813c8d5f37ac2758031072118be02681308b1b0a3c11b858c8bdf0f7433f4521851614822c2c76f1092047440b45758aea1614500823513f9161611b823f15b515d65748e25140d09ae19f86a70b0a09ac2ba82330c5d15d62ba8ade8b0b17bc11b823f168a161456d45ef8bde08d450e858513f917be50885ef140205e43b746a78d4e374452346a198ce01c2348c0ed07920fa233bc6910ced1a5634a8b6d046e28ea34ac23d046228f2348c691037e06ec3fa4691911606e43fc46778efe1de40de875c867f2c9c19f8a1904662c92317cae90b0a2d422bac58516910dde0878166867f0cfc11a8a0e80e30ddc31780710aea0ddc3178071149918c64308a75111918be1bb823b047a08c452c4575846a2922103c01d1c85053600c8029040d02260a684b30a4e0224276414d8a4e0532292c51315c512e62a684b886ff14541bf43a781260254628437f88ea0d9c6ec42c78126025c67d4207840e2df20ebc3a30c5e112a0a6c0c516c2143c2a083e90786340202cc05900562fd41638059018a053400c80cd0df600ac1c581d9012602540c08027087e04ba0a6c02b00b20e2c21f86fb018a00ac02c838b019e053416684311b61053637d82c70032009c09586a5074e031406681d7005205345658206867f08dc11f8b20829b00640628be90126025c139837f0d2a0cfc0a643a7819a03140eb80970dfe2c2c34886bd037e1b221bfc097012609cc04a8a091416149435a89f4867f098412e8b18858f0164015844107150226015852719260e2a036c51917c501862a784ec80b3018406780cd018a024c0138019012e00a404a86fb0c621a8411b8089159601b413c820b00b22d9409482c70e3e0cfc1bf86a5163e2c0458482fd0d222c8c0a982f115e50dfe35082370df6031406780891596033402c8b650032009c094806d0052025c049827904160b1c19f8dc10e3e025435b83a70c0a05741cb873a867f02545ad8ac115fa055434842c7818a033c16680290cee0892044c6a10c621bec06280cf058e08f411f805b0132024c0448019012e00a404a820706fe2e845b38b9f15aa2e4c11282f305de0f4c19f839701b6135c59f8b9b0702065414485748d431bec3664633819a1adc221843f09290dfe06780c5003200a4163820700e308dc11f823d171901863188061019a009c00c82f918d6176c38f8b65025201c436587110e6a1abc08c863280e3006401381290052033c1128da30126025437280710c0901863188061019e03141bf86a105f20b32350c0610c620dfc33bc53d04dd0dfe635837f003200a417c82070a4a1bda319c1b9141518c635c82fa8c0b1cc458145ef94ee137452c45258126025c25fc6e9097e27ec12c8a00897f09741308a4c874f1acc36584ff0d7d0dfe04980970a2e09da0a6c093012e)) (q (ReplayFast.packedGroup 6 0x7c6274855283c3068455a83db09ae02345598397093615ca0eec0f701f203cc54f8aa713ea054c1cb8e22836b00b411241af8042009c07980d6831700b41114049831609f40168223031606bc55a8291009106be0c5827d0042009c016800f01ae09545528289155208940f0874e8343139c2a9418b80422a8c007872a8293003c0a340ff851e109426f85ba81cb0f6c1eb8aad155e026433840d1953e063c16f80c5154e003c0a982ef15521de40da8ab28173054c0c780fb000635cc39a8c5e810f08cc3694063854a018c00780f118d901ee6348aa080ef3084156402388460e2a007c1f11566008c5518237001e038454f81a30342069454d8a9d15520b8404380770d32168c5fc80051842160403d84d71a39021e00780e1153e038c55380c901fe2d7c55a40398a7a0fba007c08700462a8c11b818b001e2ab426e8397106a0a3455481490072309c03e400f80462a8c11b80b91562021c0c580d1155e0244072814915521a8c630800f153610d41c5802f1a2d003e14682e10d0a086c26b800f19660e3a0a4c1a5035e2a7c0a98a9a81cb0344557809100462a8c11b80b91562021c0c58711156a039464a8c9b00ea2aac550800517ca135c5f08dbd026b0a1c2b340e58122008c551805f031603242bd85810afe16ac6c785b90d460a045548aa7034a06bc0d5853d153e2a6c54e83ef1ae6112424b816105fe0712068c023154608dc06a8d5d19a6135c0688aab007a0e6403c857b186616f455283b1080237b2068c3b91449021e0118aa3046e032405d80b915620f641ea8aad155e0d24043839915560ee46d282bf07d5021e05d80b915620f6455680870af60f54557834900f200d401e8aab19a60ee421e8da48173008c551818b036206cc0d38a9b01a22aa2043cc330182008c551808709ae16f410e8aa503ba035412a40878b3602ec0118aa3031602e45548087156206c40d38a9b01a315b454f40b9834a06bc0d581b3153e2a6c6b98ab10cce0f542118e0d155d021e1ea8d5d155d01fe07280e3153e03f44fa4039831606bc0d581b3153635cc01c8ab080f701ec1cc839715562f9455640778346068454d8c351539008e01180d505e638b40a44023810e008a024c2ef1551008e0248ab5153627d407f802300fd012654d8077019203540688223009237ac16f8aad0b3e27d40a98a9f0342069c0d28a9d1ae62ac455480b919c90346064801d17d203440118a9a81a307940f68aa500ee032454f81a1034a2a7455482fd16be2a945508aa704e6096442b40b98b3a16946208607017207740f281ed15422a94123825704b2365c55340b9844a37ac26b8aad15660f641cb80d080ff2a7c0d28aa9034e2ac40d08a9d00ee035403f82250446012426b82df156a30d41ee82910b46200c2fa863701c604d203fca9f034a2aa40d08a9d00ee07b46be8aa4804727d403b80e102a601fc55a804903ca2a8401d80750af6166c05c818b0356008c6b9813a80ff27d40a980e100ee062c1a7807f04ce0004001803b187e2a84142828b0acf2a9c1298aa484cf054c03b807f01c2062c1338075001204e2133c0ff00b601dc0c580e100fe325c60c8a9d052206ac554407780ee2a6c06480d504ce27d45f4801d05e6088a133c077153603542b382f30cdd01de06a826705be021c4fa807701fe054c0398ab5153e159c0d081a703ca32fc6b98ab11bd6135c5568ce5084a0f642d286070709099e06480d5044600740f28be90ace27d206fc1ad0ac901de55989f50316035406f823d047e2ac45508aa70cde0bcc17782eb05be2a6c5548077153e06846cb8a9d1ae6099c61a8aa50b3a0bf42d6866302c22abc2238ca8809303541128ab31bd62ab411182df09ae062c064804913ea0e5c06f8ab107b20bcc54d842501a2180c09e40df836206cc0d38a9b00ee2a7a024cab317d2012c0248b7f01be1e022b3caa1047a2aca0f8c08713e903fe07f8ab283df2ab426b838e81ff0d3c28d80d503de2a8c07f8a9b05e6088c114814903e210d4276434f87b60f741eb8aad1562115c55741ef89b608dc147818b03de2a6c0d18a9f01c216341cb8399155a343c55541ef851e062c0a98a9f0342069c0d28a9d15622aa404682e1043e1a142e185c701c617cc2fb813598762a9a07fc153153e06940d3856681a310941c2407f85be032406a82231c2a07945528aa1011e0a2c06885ef00fe27d2068c2df01aa088c00e80c917d202e6559807793ea0384554818b01aa034406680b9156a19fc0f7823d15420794337889b026a0bac16f84d709ce2ab42a9839701fe2ac40d68a9d1ae630f46ce85a517f22aac30385810e4a01dc204800707020f4c6bb41ef8cfe02e455a89f501c22aa40c580d500b61abc16f8c15154200ec70182231c2a01d426b84eb154a15fc0f78aad0e6234dc1ec8aaf069e2ac2357c0b9156a27d4070818b0ff22a8401d8c9700ea2a742bd81ad0b362ac43598423084a1abc55647f981722ad44fa80e1155204d4556839701fe01f4558857b035a166c61e8a9c8cff27d4554818b01aa2a9c14184d905be06d226cc9f515520cb414180e10cde2a8470d825704b22f7c55240b993ea038405c8a9d035a159a1a1ce15011e2a920dac0e1065a08fc60e8318826b03542758cbe81ff03840c580c901aa0e5c21283d902860a441418289156a) (q (ReplayFast.packedGroup 6 0x54c1a78a9f156a1a3c55182e115520a941998328835f028416f8027005a003c0d780cb156608fc11b8aa703a731f455141af8446139c551413b817602fc1c684d700be2a6c02480fb005e0e2c211813b17f237a4551819789d60d3c55a4023804604ea087c05f15360084013800f19f203e45548c7d05c22a8a050c01b0db60284553802f071610142118bf500be2a6c07d800f08622ac40ce813f17f2043c0a98a9f01ee12a41f783e919ee074a087c07f09ae017c54d80491c422a8c0f884eb021e2ad454e83dd0e31043603c80050435039611b86e90d09028602f8a9b01f600bc0508295052e0a4c5518aa9154a0e2c5fa842309ae0aa42d082ac8143009c00786708107023c02f8a9b009203ec013802d001e066c0418aa701422a8c14a8c7d0e8203d44fa8a9f02a6042461f80e5156a13ac1124109852a00b43ac408381062a74088810f005e028455181f117e9028602f8a9b0336012407d802f05c202842f8831a81433114630813f19ba0ab2041c05f1536066c07d80a102c2111c13380fb00be2a6c0cd80a102c20124047844701062a8c17084811562078c02e802f02120e442118c5b0bae0e942e8410989ae09241568ab50b861b942f98317153d020e047804900be2a6c0cd805d02b604340418bf91b3218dc017802d02122ad40cb84d707622acc55785330a12147a0cbc05f1536066c02480fb005e00b41c88423031b316c0c5c2df044d042615184eb0211043602f802f005a043434784eb05b235a41c8410d956a0f5c13340a180be2a6c0cd808f00ba01242d785b1188a020c0378aa301420a8c017857d0715028602f8a9b01f600bc0108027001e035c07b81af153e0e2c05089f4821308ac1c882df0846175a037c5b30bea17542d78c6103c60b84123821b054e335a02fc04901f600bc0848a9d011a062c0c6806f156a0a64152829f05462a9c5548aa5154601fc17e805f021a065c55684e9156215b4557866307aa30ba0cbc18b00de2ad41518aa3032e0a7c55281e30092006c0658299154e078410e824b89ba2aca0f0c23305e9065e0c5806f156a0a8c551805f02122a741528aa9053e2a9417e8299154e01fc0c6808d009203ec01785bf18c216b42dd8c54821b062c0378ab505462a8c14f8aa503c60a64553807f054a2aa40848a9d021a042c02484d71a3e2ab455982350ba6171410e406f8316065c5538293052a2a9455181e10b7e01bc26b85bd194e139c4fa406f83c216fc0c58197154e0a54551805f02122a7414b8aa905262a9417e81e3031a023402482910b1e0e3455684df002e329c4fa806f0f7907860848a9d0316065c553829715520a4c55282fd052a2a8c0f1818d009203ec0178c410b5a092c0b085090b55065e086810b005e00b40cb8aa303c22ab40f883910282089a0f0c197154601fc14489f5063a042454e810b021a012401682f303c2089a18ec23f15650a260c580cb1a0d065e116807f032e2ac41ee828880f701fc26f81c300f50a260c6805f02122a74046804918aa314c2ca8c21001e0a1c55684df002e1a1400982df070e108c0a54287801e10d46774199807a1d6a0cbc02f032e0f6c6928aac832f01fc0c68109153a0234024802f001e349455684df0d0a0b7c671418d8316032c0848a9d0042009c0078199031a065c5588a9f155233d4219831d0bb5062e0138021001e035c2ef858d156a0a240848a9d031a0a1c2b380270042003c06b80d903162a8c024802d0bdd0a1e1438aad005e33c2143c437155e163455a8567004e008400780d701b20a1c554818b1546042454e810d009200bc26f83db01ee2a7c0c685d90ae510de2c68ab50ace009c010800f01ae03640c58aa302122a74024802d07ae10dc55684df01ee2a7c0c685ef8dfa10f221bc02f0716163455a83d7004e008400780d701b2062c551805f02122a74046810b0092108c21b8ab10332112404186350905177e07b8a9e8bb3023434282df0dbd16362b380270042003c06b80d9050e2aa40c58aa300be042454e808d021a0124017802d0abe2ac40cc8573155e0f546c785950bb2308412a8aa50dfa330c26b82df0a5e0ca4298832b057a0adc5534567850e2aa40c58aa3045a341455344e7846e2aca143c4e70b620a1c24d8109153a062c551810d0216009c016856709ae347c5568ab30b1a10f42e9c197009203ec01782fd0dfa16ee0b083d30b57111c2d2cbf3155d16360078235046e2a9c3a089f48acf00bc143849b02122a740468049032e062c551805f004e008400780d70ace16542ea80fb005a095455281e30d520c44123457397e60eb4235845e8acf159c55883d907aa2ab4557856d9b220e422b3c4e9155a159c1e98aae8acf14bc1f183ac89d310e41c844e7850e01240c58aa30936009c010800f01ae177c2e1802d01ee32d40798a9f154e27d41968233056e14c429784d70b7a10f224dc021004e003c24d42878042009c00782870937036406b443d84aa2a9215fc39715650a46085810907ba0f6c1eb8ab1155a2abc21b8e0c850f2ad40848a9d032e062c551805f011a012407d802f005a095455281e305fa0a1c1258509155e0a2404185b102c20a2e2238bf28513042c084802f07ba0f6c5588aad086e0e2a143c08d009203ec2e98c410b62163c0b083db07ae111c556826787622aba0c5c2f30315) (ReplayFast.packedGroup 6 0x2a9a050c4df014104360358aa900c62ac40a180a18abe2ad2035c023155a017c54d806f1546017402480fb05c2028403d8c550b1e30fc2bf8c6102260dec1be806b03a2043437b406b80de2a8c02f8a9b00ba03ec00d82130ade01ac36d411380be2a6c02480fb187e017462a8c6118a601bc551802302262ab20a1c0a100de2a8c0318ab100262a740118aad0092008426f81090d0a08b42c98aa68213018c5588013153a00bc08440a180c62ac40098a9d005e0284084c09101fb2abc22d8bf28143028455380cb00de2a8c02f8a9b00ba012400d8c5518c203f455a829f154a078466140fd80462ab402484df045a087a050c06f1546008c556805f15360174024829905262ad455284df011e0944156406f80c62ac402f8a9b00ba0124007806f05360a8414a82a3154a2aa45538ab5011e066c03f85970c2203fc0848a9f0142108c25184948143042454f80fd13ea028426b805f153601740378295154e01fc024829b154a023c1508aa9033631546298023155a0afc1c2410980de018c558829b154a0a8c55a808f00920a54553807f00be2a6c02e82a11552066c2cb861101fe190c2da85950bea315462280fb0036003c19681090cce1b6a050c063156201bc14d8aa505462ad40478049052a2a9c03f805f153601741508aa90336165c30880ff0c8616d42ca85f501f600b400780a1153e0cb40c681098336108c24a8497038a04dc18c40ff80262a740118aad088e116c33e8aae814301bc14d8aa5011e012414a8aa700fe017c54d805d05422aa40cd85970c220a8c55a80631562004c54e8023155a028421184a311da2fc455784470cf902860378295154e01fc02f8a9b05422aa40cd829b154a023c02480fb005a0632037c0631562126c0098a9d00be2a6c02480fb0042009c016800f1a6a2a7c06b818f01e627d40a9806f0846128424a845b155e02442c8406f80c62ac40098a9d00462ab402f8a9b009203ec621814301220e545578aab08b60eaa031c02d00c62a8c03782a10eb2018c551806f0542017c54d819d00462ab4212804901f6126c62d8083811e31cc552406f80c62a8c037807f154e0a5424d406f9552008c55680fb00be2a6c0378ce5188a018c551819d084a01740248c5b0e622a9414d807a80df018c5518109154e01fc16f805f1536067401682270a46088a031cbc700de2a9c02f8a9b033a008c5568425009203ec0078299093601ec62d806305be0b8454f8d85155101ee016808f0879018e0378aa70532126c02f8a9b033a008c5568425009203ec6218c5b02a60b844fa8063155101be00d806f0db5003626f822d001901be03f805f153606740118aad084a01241198017849600366a4800d070d004e00b8013156a00840138025801e32da00bcaa700fe017c54d81950092023402e806f0b2e18e40128aa3002e0b845548013156a157c5588023155a017c54d8425032a00bc241844708921692037c05f15360094551801705c22aa40098ab500462ab41ec87ac802f2a9c00b80251546008c556805f15360084013800f00de2aa403d86f101ae03dc4fa8665153d01ee553806f155201fc0098ab500be2a6c0ca808d00462ab402480fb0fea316a037c017004a2a8c02f8a9b0042009c00780d701e603dc4fa8bc9153d005e03f8013156a0094551805f153606540118aad009203ec01782a5053e2aa455282e105fa01bc2dd80a080270094551805f153606540468023155a012426f83db0026005c553807f00f6056c4fa82e1048e2aa200bc01300462ab40128aa309be017c54d819501f6003c1498297154a2aa40f1875705fa0b8407f84230cf22ac42df85ad03820582009c49b00462ab41ed80251546137c02f8a9b032a023402e80490b2a165c610860702b6020c553822d00f6005c4fa8013000a0e1c09b8c188107017c54d80251546056c1708aa90106003c684415b80462ab41ed805f15360654024808d00ba165c30385951842009455184df01f630fc089c685044208b400981df154e0e0455080730aee27d2041c023155a0f6c0128aa309be017c54d8195011a01240108027001e0b7c24d8685045a32d45534025805a020c089807f004a2a9a089c083022600b40ad829b05420a545528aa9154e062c050415b810606d209dc4a10929044e0118aad00be2a6c0108027005a003c1ed8ab50546312465a822b01ae03cc06889f4810700b461c8083156502860118aad00be2a6c046819501f6012462d8425156201742ca85f50b1e16b40af82fd19ae05c4698832b189a2a7a041c15b00462ab402f8a9b0042009c00780830546126c06b80f703ba03e40798a9f0af62a9c4fa859b187a054c16f84d881070184276854d0225008e02f8a9b005e008c0ce8ab108620e2a011c05f153602840418aa305c22aa40d789f502760e3426b82df0092003c123802304933424553402380be2a6c05082e1155206bc4fa838d09ae012407d802f00fe08cc1248333153e054c6f48bf9004509261c680490276135c0d789f500be2a6c05082e11552091c16f800f0651091e14b829d154e2a9403f82330df9020e0d789f502760e3405082df00be2a6c02e802d09d631c470a8223156a2acc5538aa5054214cc03f823f1552066c0418d99062a178470b41af8036020209dc01b0db6028416f805f153600b400781af0276))))) (q (q (q (ReplayFast.packedGroup 6 0x5a006c013001e0bcc0a24007801a001c5568069004a0124551828118ce27d4119807f00b6003c00a8ab300b2035c14f8aa5011e008462a86fd0afe135c699875a804300540038aad00d2003c559805901ae0a940104015956600545578ab5000e2ab4006802500922a8c1408c6713ea08cc03f805b001e14cc26d8693149e0086554819b033e064454d8ab1153e33a46088bec802b001c5568d5d09ae01240038aad004a0054554800d15460a0403f8cd308461a7421a8a9a802b001c5568349001a01a40128049154601fc0078d79154a0e2c6ae84d70dda10d422b8a9b033a2ac2006c00d1536001c5568069004a319c4fa800f069e2ad400a8ab107aa2abc6238d5d004214a46648a9e802b0d3c55a800d1536001c5568c670862008c372838e801b001c1438aac800f004c007800d017e001a006c0491546092c63389f5004a08cc140807f01722aca003c00d19e60034032801507a60f64557800715610056012804915460a0463389f5046601fc00b400798ce27d40078c47000e0e542508062800f00940248aa30502319c4fa823300fe1a2c55a8ab3053e137455285bd0b8e30cc303857b0706001c043400d804a0124551828118ce27d4119807f1536017c26b800d156a2acc02c839701721a0c1ec8aaf1562008c252801500ce2aa43968cf480cf08cc1708d1d0b8630cc5fc857b0552000c0434015894a108c64888ed08aa061c645400d80be135c63389f5004a01245518a9b050208cc03f800f0d160f6c00680150dfa10945528ab109420fbc6bc8c1080bf2a6c012804915460a0463389f5046601fc02d805f156a137c1ed800d0e1e2f843428643000a04dc71f405f953600940248aa30502319c4fa8233001e2acc26e83970e1e15ac3418681155e2ac401184a500be2a942de8c330af634cc031caab07720fa202fc73f1c4d0126031829b154a0a8c55a802500fe319c4fa8ab3047e14cc0248aa10b9e017c28485dd155e15fc37a8d3315550126012806305462ad4559853318ce27d411f829b154a09f4033807f002607940248dff15560e64699858300d6178415a824510f501ae63389f5047e1bd45558399113101260f2802518ce27d411f806305362a941518ab5019e019c0098aaf0a1201246998aab00ae00cc1a08aad072e2262031c0671566003c02c80d680bf09fc05b4025954e0094559405d8eaa2a7a012c0590122009402c800f09b6137455a8aad05323222012cc6713ea00940338aa3046e1bac012805d00d2019c27980d30abe0cc46d882cc80bb319c4fa8067154608dc03280631536004c0078aa91be2066c39b875500be2a7a012c05918ce27d40078025046e074a012c025156a016463389f5001e01e405d8aa309e60a3c65e80d7154a01ac14b808f0b7a2aa42e18c610c6a030402e8a9b03360b841a780e48183319c4fa839915561a1c1a786a3156102ee02c800f18f901e602c8079012302445514079804a2ad463389f5001e0a3c65e8aa500d616f4619857b00f22ab41ed80b880f3319c4fa875d18ce27d40cc807881730e5c1df402580b2009205bc2590569028600981488123003c65c407b8d961cd454e407780ee080416f8aa700fe004c00782ef15520cb403d82f305d62a6c39180b9027101ee5548aa5012a2a7417e86d680ef054c38f406f828e051421782ec80d7018c4fa405d8026003c0a38145084610e416f8ab10cf61704223805c80c7038454f807f154e003c02fc3370bb501766098a9c8093003c0338df9154a15ec2fd805901ae31f41518aa7156a14cc1eb852080472a7c4fa815300ba0124553853d004601a455683d3155e02ec06080671546034c06382e114f62a84165826d0aba2f9c1dd83ec80bb017c0078cb700b9017e02c8ab28093019c0248aa280bb2a7c4fa8aa70042003c06b80491546157c06889f50042054c26c40499792008e2af8aa880430a8c1528aa317922aa2009c02f00462ab40098a9d00420f641e980fd156100860098a9d00be2a6c02480fb0042009c007806315620174035807b01ae03dc2c980f3153e2a9c4fa8153024501ae02e806f1546008c556805f15360124035807701222ad426f869d15520a5c14e8aa7154a08b42de85c70c0e36543688aaf07562aaa03bc05d00de2a8c0318ab100462ab402f8a9b01f602dc03f8aa7021e0a64149813f156a2a942d184df00ed024602e806f1546017c54d804901f60a9414f8aa9154a066c1708cc680d701740378aa300c62ac40098a9d00be2a6c02480fb08b62abc048806b01422ad41528aa9033632ba050c06b00262a740318ab108b62abc223805d00de2a8c0118aad00be2a6c02484df0d3a0ea45548509053a2a92035c05d00c62ac402f8a9b01f602dc03f8aa7021e0a64149813f156a2a942ce860f01fd01760378aa300c62ac40118aad001e108c02e807f09362a9c250810f05320a4c24a8ab5154a137c156873901fd017602f8a9b0846018c5588013153a0084013805d031e066c54f8aa91a6a128c0658bf106420594390405d80de2a8c0118aad00d62aa402e8297053a0a945538aa5156a023c0f184df045a36f202ec10900de2a8c08682df00d62aa40118aad00c62ac400780a100ba09240e186fa80bb01bc5518013153a017c54d805d009200b437e8be1154a077c1268d6d1542094c12b832b1836) (ReplayFast.packedGroup 6 0x562084c03f0a26372c4a68c8106b22f8c49a40ff811600fc28989550e261c5424e81b703761c9c40c8ddd19aa344207ec07301c314141ae839e81b309bc6e0873d01a30a8c33740c788d633fa060c0c907dd022e060808b11f20be4360408b8116030440c80d108fa1e9421480c6818303044b0887101b2141c49540d981c2237c239855d10e203044b080e112360abc0688489128e121c4a683f701b211f428b851912b224d4495835b0a7219ac30a862b076e113404d8a1281c3034424587130e2a376c06b80e1090e304c08180fb81da374a072c2d505c9038623981cf009a061406887130e2a122c0708ddb1a823562070c2b9039e0ce40c280a51bb903762ae8519007d036e25684e281b3073c63b40d3835605aa068c0c112c21c4c38a84430aca37942b08441125624fc28d894701a224d46da832318ed03465db86210af214d42838870819f0c1448440c18182031e221893e81831e942508db112ba0f7c49a892b06b211044a38bb706f61884305887100e613fc1ce408b8882251a02dc4ff042a2eea01fcc7b118d00de57b820c8023036c01b80750af6166c2fe808b00b606741ec803f084a3064008813d04320e1a05fcd2308c102f624786bc80d301a43648ab8817712cc2a940b981ea076205bce4d1a29028627e8cb08123015420f8bfd025d023e28784ce811b1724120408786a638a2041c301110901fe4cc8301125901f60a9818f18bd01ee2198a2080f3377471781cc80ef15543138653084d019e0b3816d035a1172032c06500ce227a035c05512fa0dca034c09b0d922cf41328b4a80cf150c032835911290196134854280c71614031811b023e1e8a031c7d9023224f202fccd90ac901767028c8d1c5e0512026c185009a060a024c5130ddd00f668a8390807700ec27a84fb112900ee44b8501115d009627b84ff1161008e23a8cfe80430d7c26040178a3209ea00ac02f003e04a2009c0130236047440d4013909604644a04005800a2ba456c825915c9003e0d4816e801b144c28c83ea801703e41f7400986062412003c2a51b1100160028bc104c22e8a002c26504ba2e62001c1ab1b85000600182df000a2a8c00080070f0e1dba001c0051546003454d8c6713ea002c54f81530002001c06c8013001e005c553827f0506000c5528aa9155a2acc0f683971c4600242bd8ca5153900266c5824d182611b43664005801a2a6c63389f500162a7c0a9800701b20024550803b00020a345548281154e0cc40028013001e0bec16f8c97153a362c6dc8c12801300041408134800700041418aa904fe2a941428ab505022a8c1778bd68003001c00280f70002319c0048aaf153e0054556800d153627d40118aa3000615ec2cd8c3319a6357421184d70e96199a004c00d1536319c1eb83d50011000e54f80231546003454d8c6713ea054c00b8007154e00840008015155a036403a802500062aac5f28d3f09ae108c7108bf90ccd008e010800701961bfc0068a9b18ce27d40a98017154e008400380d90196003c70c85830bc2008c55284590ea62aa2011c5830bc2005c553802100020054556800701b22f5c55a8ab30a660ad412b81168043000416f80211546003454d800718ce27d407b80f9153e19945534021800e319c4fa8021154203dc07c8a9f154e08e463980768043001c0658015155a07940cb8224802b003454d800718ce0f6c1ec80f700132ad40118ab0800b319c4fa8017063a2a9a000c00900022a8c00282ef000e319c4fa8c17154208e43bf400580022a8c004800d1536319c4fa800502a62a7c1778cac800b0174002400b81ee001a002c0011546020c0068a9b000e036463389f500b63064001803b187e2a8416f80488003003454d800718ce27d400a800b0012003454d800701b2319c4fa8017154e008419580010b02160c19985b90bc22a7c159818f06221b2a000c00b000e036463389f500ea017400080048043002c004800d1536001c010803d00090176003800d153600f60c785de800b005c553800b001a2a6c00380d918ce27d402d864318aa306453f857b18c20014211807d043a0dec0f74021801a2a6c00380d918ce27d4047808d017a2a9454e80dd1851005e07c80068017001c633801713e90026003877f0012319c4fa800b047208cc02f8aa103ca2a8a005c00701b2319c4fa805b001a2a6c554819b0016315462286430b6a00f455182e1004100f60048c6713ea00f401d8aa10093079400380cb044500f6004800d15362aa40cd8c6713ea016c00380d90016004c00780491831009663389f5007a0172005c0091552003454d80070196023c000800b154a009455081e700be01742bd8c3300c619bc551406385c2086a02fc0070196319c4fa823304462a8a02ec00701b2319c4fa8013001e01d4024c0f700b90096004800d15362aa463389f50472009455182e10da900961a180099552001c3bf8025011a2a7400482df001a2a6c0038c6713ea004c00780f7153e0cb439a8c74804b0b7c0068a9b0336001c06c8c6713ea016c3218c550b6a3114010c00d1536066c0038c6713ea004c00780f701f22a7c5538c3d065a01ea00bc2330efd00560a985de801b001c07c80a1001a10d4556400d954e003455180a1084600542198ab0802b0a0463389f50466001c1ec80150326177a00ac00701b2)) (q (ReplayFast.packedGroup 6 0x2fb418b8564815b0ca40db84770aba2dd40c38041030602b41e783c1036a1084016819784220bca0c3c1b7065211dc2ae818707f60ffc1e58220830f1ab40db847716ea061c19a8196830f06dc356847703960ca42ae8e29079e061c1b481db17de0834199856303860a8c18e4329863606da18ec07104d90c6e22183e686331ebc180879485e70bcc2b243178de60a9218acdad18260c262458564844308840c342fd97e2159217acdad1c5e304a179c1171b590bb6061820f0ad109b6136887a81d703ac16642e59c9a1ca20e4c1c901ae03b456842e3823e1da20dac4c3036906a626181a88387130c0e141af898606ba0cbc4c3032d001e261800685c3130c6034079898601e215fc4c3196d0af626189a28573130c6a642b5898638c2159c4c31c550ab62618e3c8553130c71342a789860ae2152c4c31bb9073626181cc853f130c6da429d8986357a14dc4c31af10a562618cba8527130c6a241c989860722148c4c31a690a3e2618cb4851b130c15e40d78986035a019c4c300650a262618bd884d3130c5ed42518cb6195208fc11f02361e52116c35f0f9506de0db822c849b24a418788428457121c7038cdf08c106de0db822b049a33dc114844502b712340ad424d845609a40db846d13f20932116c24b04d108a6261846d0e0a157429f83e51bba31ba0dbc1b7045611ac5f7824f04d1089e1788e0082b710042b283231b3e34a40ad83b4836f06dc1f3415b828a056a0dbc22d04d208ac2438467088215946cf8e01036e27344e587cd12d204dc11383051081089e4e781cf07d603b4448891f1b8e140c0fe8b42836f089c1148441036e121c2b283131b3e28b430d85eb04a20b5418082e50f2908b61348289045a09a4115828d090e0bfc4dc89b7137a221c143428d845a09a42b0851b05fe26e44db835f138212bc443864a85130bfc4e1428589862b32116c22d04d308ac13480c704d21ab443d822b1316264c4c4828511fa07f414484f9132a149c3d4844485130d7c43d84c70c8e193c3298623145a26342468d9f12c615846d8851b01b62652142c4871b6211044ca8997131a0fcc61184f910f509a64c5899304562664134898908d623f45f7830d119d09a6134828513220a1e1af8d57043318f43358218850b11044c683f310f6265c2818c22850707f427c869e84fb0954588829d0ac508ae115824f049109b6180886284a30c04478424f86060c0445e4249919e0c3447e422b845601b4124824b860225e2124c06d048f209411cc30f11f908ae115823904a1091621884f28473093c11c83af06da091417c84c304da09244eb84af11261cec1af896b048e275413e84f9042a1b641f883f30c8e37f44e88653176a01e427180cb0a1237b45d6424789861cec123424986be09fc12482f912e10926261874507ea09f44ee8de10a260c0c471424593a6264c4ed83f50746091423e844b0c5a187c12542459b62367c4ec896f09620a0a11cc245049208e2141c2d50aae1984689865d173909261248c82848f37842898246849309b4124827f18fd09f625682d50aae2e3a136c98f04fe265a133cc3104ed093e1158267124609b413e827f049e099a13fc3a306be0fd464086210c36197c3148cc517a2112a13ec267060200fa136c22704cf265c4c9898b131e266413382698a0621ea133c35f074630945e88b9484bf125c1f34253805a321a128c98b049f0c0448f424d86060bfc46d424b924e10443e74245848a2622124c2ff137508e611c898a848f0c0c470424585fe26da11cc2ff137108b617f89be84572624114c3011239089e180892684472f3c5e6844916d508866e48188843f0bbc70a41018202051a10ecc6313ed086e25884e0843312645e88534842711ec2ae420188d23552034c06902a612fa0f7c69516e6291c1178b7882f31a9c0bc857483db145c68c41e5815e005a0f1c805159e23120f0c807061e2322030c54f0aa213c4600806082b30a740ac407b80f638042b241118a2a0d9c23a85e2816b044405a41df8b6e085453241dd842a13fc53241d3896e079426741d1864e38ba03cc0791bba158a0e2c85d115905ce5c28b6b02e62cb20e1c0950d89070618088d0836f0c0449041b597b210820d7c4031bad06b6027820a8353025c344419f8e3a0bda0cec30f061a1ffa0cdc4870ac106660098771023e1e9a0cbc5631b0e1592007c00f030106560c0818908da36b2007cdb9001d064e2a784ee83232ffc304839a80ef01dc31d8498831f13dc2568ac4831b1404417418b96c62b4c0b98ac88227044c13d416f8c3a303a0b6cb131bea2cea0b2c3771812059a0b0c7eb0f9206f43b8415f9b6611720adca25087505662a88dec8293019c231400781ee001a012c4fb00490176080805c821f043c608403981f200e20a1c4eb0ebd04fe24f8690827b095c184413981f2340a09ac47506c104a61608e088247144c6c6411788d2352a089c0ed1a79043e197825e821b0d041a58420821303240658dad049e040c366403d8a9e00f206ec2a1045100fe01f8c76819f0dd45ea409f8a263462045c48d06f2159404f8d6a807f022c01f83e7019e206423c80dc81ff155c17140fd83ce2c4201fc03f0a2624ac07e893f1a321aea07ec08b007e25543d2887100e603f44ac8dcd01fe18f431f861d0b4e042440c81bb0236) (q (ReplayFast.packedGroup 6 0xca2aac77706021dd211ac5550ace2a4411a8a5e8acf08fc1198bba8aab2f1453b8237175d0efe1df892883430a8c70f81a105d60182023c189030a040c0234403838a06fc2018631123207e446e419f9076067c0dd89c6886f167c04080c9003605121f6c3ed037610dc4e4454591ce228c49d454380ae014413c452f8a5e0e4c1cc8a428a7f141c29c42e585ca0e2a082c1051afd0eee1298bf6859b0eec66541a5834a069c2b240d581aa0b3229ac76b0fbd0b3606482cc8a5f2e0c1cb8a40856314f415940f585620eb205cc0b901aa03d222cc01b08b100962978507004a14144f9452f804a00ec45a40f581ea0b32078c04501e2167a294c2970ac5037606e8e030ac5148e24e816d067e1a9c11f8235029e287223fc03905650b6616c8c0882eb05d42b0432f88d62fba0ebc47f03ad06461bd8190843713ec10d426184c22ef201ec03d19c213320dcc1b9109906be26684cf00ae06ba144c22504a6387a0ffc413091107ee197860d03f62302092c125031104360ff877303fa1e0a00ac015021900b6016801b005e21e414484448a432ddc35840cf86b6033c0c7451f87e62baa284c29304ed086e71d8669043507fe0ff8bbe880712f42014179861205e21aac59906a90f5600c83d489f311e40c18dcf016100c601887c4882709c46e3422d860220c20f9c35f082506f62758304814f029c11640099ac200220acc1f302b1044e28b8112833f0cac0de4109863e067a069c10901a50b2e14c82ca89eb06140c481031b5913be187831089db0c044cd44eb861e1cba274c6490e2e00fa273ce4d0561138e21c86b089c314bc2b042ff85fe243a093c54d024e38a21fcc36b06ca0fe226fc30d0f09137628b873c89b70c0446944d991820c0c48140098012230a182c791060a1d82078c0f104f512ee70a807086230c043f9419d833a0c42194c0a5122100ae04b802a8127158c2b2842b034100ae02c8093000a01c46fd4029805200ac25d4325804e00ac20542c7864e0ca20bcc4a1053e0c942b240b3816605e207fc513058d036e07f80db0626146c2b144d39b3609f2128cc9f04f9068e16a867481431c0412880a0829738040a581a30e4d130e5b98b4302a62952260c32302cd0bf619982fc896f10042a94177826e2d520bacde50a5d00060bb81750001128e0a2816c893f343424f40c38186083c2b1449f983e15920b5c16b01bf06ac06f4003800638ba24eca11161a28fc0a88b348937054c57843d580560dcc6ec437198e60f520b6c16d06e2286224cca8117020554594422d8f9a08b43e7448f837a1f1a244cded04e5120e1fa8aea8903112454b416d82da055457d417982f20cfa22dc42d09e11166017837286e337d451442b78a1e12dc269428180ae0dc2095cc711aea0ce202ac055025501d6140807481c70e545dd407581c608cc15b8c9900e908ae233822a88af12bc475445586ba30b4370418d831a2f446a8419189f60d640c843f985720a741fc419787fe065a226c30908ce121c05fc0bf075a08ac017816688971514209443d860225ea21cc5171b950b1e16382951c72035a0accb1102b2158a21bc1b907d910a628b8d1a81df167c022808501dd109e3b3833c824f049c09282b8884b0c3c04e440394ea18c40fd88ba8333066400987da85c7047c171880e87fb052c57c8e051c210fb641f81bf10a50f761ee87e70e9a2712044c08905690d8e25a8362826b0ff409a427984f631e413c421b8aaa086a1eec8390eda06fc427430b86161ccc40943db86160bfc3b243d7979e2f4c1ca8a9887ab2c4427940a786ba0d6c3e84041814e010205ac55b0aa6041405a41c1838222fc181890083830c340e04337866e2614180891887a7026c1db431186221ff4181880a832715443858192879f2b1c36e40bd817a123402f432d865a1fb418687ee87830f041818301116d0f06465830d11dd0eae1d589070606231209ec6b5027a1be445d431186220c1445c43bf860226520afc46702bd0ee61d283e8870b146466d438387060e121d8c4b307110e164648303121502ce07680b2862b0c540b1848700bd07860f083850622206a1d5c301061a235a1b4c4c906d1057e2a6848702bd0d8e1b18e4a82570414095419f833e367a1d4c04f00a606221d2c0ed04ed0e7e0d882f6873b0c9c1a4439b86920e46192838d8a56158a1c4c3671c950e1618681e087070c3446c4381860221fa041c08310e50b2e07c82ca86fb0bac1c44113822613521bcc2251a9e2cca1bac97f122506f641d81b9037a1fa21b4c4170aa50d86287821283d3153c0f4434f98d2012c26a41e983d2133a1a5c3c315fd0d261f180d6868730140824309864e0c2219bc2ff060e241a05ec40101790cd669d8d2d1ca90cbe3068868865b0c141888856857b0fec2a9428985120af2194c32501ad0c764c3803e849713cc6f384ee835b09d40d68276848f156c2a0403787f600da11cc1b301ad02be0578479030906de6d88633021d02b611c824f015a08e40db809f049508e612380ad036e027c12442218a22043a108c48d0ac9083629387a883b7207418788f0815b02b41828238838714bc2b140ad815a092c41241b58ab609ea0c3c1a3029502b635681b708ee0ca45f78443015a049c20c820d030e002c19c8e370d4209b20c3c6ad036e11dc1948bef0396) (ReplayFast.packedGroup 6 0x1cc121405b920a057c482850100b6193c311838512720d74363405b8e1226ca01ec905007a0be4048403d8e0e26444d7899d06b624144b388830a0a07f426380090ca217a44fb87b9023a24e404f83e6806b1ee401e8967042a155c26b82d3134e04dc17385ed0cae24e401a8990807b259c18688d50aae0b4c4c8843f1272016c01e84b11365016e18688d50a2e0d644ce8be30e0d00f636386230e1a152c21c83f5135100d63dc803502c626c44b389a706f6061a01ac9b1007a26bc01a8882807b26c44b3850f087e264401e89a706f6220c2db805a82c726c44da84fb132103f64828091001203f4386415f83fa220a097c50f16fa2d8406c81f70682057c21f812e82bf09bc39e413382660be405f41339322220c3dc807318d207dc4b3812f136216240ee412f92ce1ee449c850f169e0d4c482812b823a0874363411585820ee205fc90501230c1c4c1408783fa192462c4035932213fc4b38215120a0b4c0fe828307e21ee403985cb0482045408e81190b9224e441580871bc5007601a8487033614b40488705053e08ac0af84410aca007405f8d29062a0ba4177872909e102fe01a80910e0a066c296829f003a113417d4091806a121c6d884670aca06ac23082cd15e901f65198393146900d638284870aca379403e83e501ae06ac01a407d890e05d201ac3df04550076099801d004b073c0ce401d890e158400e848708ce009406483e1017d00960128133062e0ce2012c1330a7a0b2a00ec4870aca00743828321090e0c8c0e48133062e0f840af8d9f004a096c15e402592fa0eb200ec133062e1c141908487064607241f080f9012232340af80f3045234a40b88d9f0656119c08b848508ba25f40978d7f0716007401a812b04d21a842688065015a00945aa8b8500fa2a22099c1330e0a06440c7415b97122e141ca8a4682670794382817b02c6056c19081c9054e04cc0e781fe84b739341d641ff88ce110c0ff41e58e0a121c0bd816302b60c846cf81c9054e04cc11481cf1a52119c1fd840105ca104c09784e104e600741b8419188ce2fba0c7c467090e05ec0c7845d075a00bc0b380c90509063e20484c10ac905ee24384671c0e11842038bdd0759056e1538c6e81670c34003407789be001a010c58b02f5001e059800700421e82003c69702b61e9c15a87a30f2a001c27f8774800f056c3d38389000e10fc2878697055a146c01f82b50f4612c43cb879f0f36075c3ce8351022e11f403b879482b714c418d85310f2e063c3d1815b07cd063e0f2835682b7110c22087990f2a06443cd40db8e9200fa059c30500da112a003c799007e0df43cb80210f42001c3ce840f0f29001e34b82ad056a143c1be8dcb0ec204b41ed879305f21dd406e80db058a11141a786a10422001c05940db839a1244142409b8a620f9a010c3570f2a12f404d87a303ca1dd428280db00421e5c23a8bef0f060aac29c84e90cd5026e25e84f7013612f427b80db031e1e0c0ad83850f3e06343cc418f897a13dc06d825b007d056e0108bdd0f2d036e1ce809b8f2e00863d080db03ee043401087990f2a0d6c0ad87a70a26048c0db809b0f460edc30c818e82b71e84010879902b6110c3cf415b8f2a0d6c10c86491b4200fa06dc7a101b600843cc40db8f421e541ad84c70c8e194c2f587910eea112c17c878f01b61e8c0ad87a70a2606da0adc79506b6131c324844304321e7a010c40d004207943d14021895a0ecc01086470f220be4256878f0aae0b542b883f307ea1e6c3ce815b060911560a98b5287db0e5c59543898a1e34821bfcbfb099d043608683ec86cf0e241b3837f024d013608d811911e500360c2804d01da0032023ccf715fe0db2022c045008d0e763d3837d8d2e0df41ce85270f461e543ba84ff0a360e441ef83490f3e0c9c0e885650f3611f403bc37b00ed0e761c8839d0ac50df61be85110d2e043c1f187950f461e3c34b87750b6e0bec633821509fe01e45d88a650f360e3c1bd856688a3158c1f182a486fb1a5c15843038966133469f80d883cb1e54181879903ca1e84228837d0f3511463ba87950a0a0fcc2288797184600fa228c7750a0a11c45f7810d08a907963ba86970ce612cc15a82f90a3611043d3879b08a214541b181e516ad11463ca85070f321e5c0d78bb70a2e18843c1857908a10df6220879506071e7c23787a105f21e44182830316720df43c1446f8f3206343d385271be6112e3c183030f210fde2db8b9081e331a4078437d8a2e06be5a7873d01b2015c6734105820a28620d3cb4f0e7a036402b834106960dba016c4b3040600b40d7837d040905661608513063e367c1c88727034e056428443ed8f161e840fc8780820b132408242e3894a0fa2006c3cb001a356214dc3c307d211bc1b641e583a62e1a07ec2c101fa37ca0ecc1a503b103f60f280fd0cd90a4e3fb886702321dea117cb1d143208bc592416187da05820cfc19f091d06a614d81a90ac506c6262862308950566639839102b2367c13e80c305ee06c40f387270526048a08fc2e3101e047c48f42e385c6210408c87cc830f0b7c09b838f16b2061c7028e0f17122cc40aa8a9086e7105c1b941d787ee075a2b6cb43169a09645a842e185c20a8e0e580d684df12cc5ab866f05460e2c137456b969e1a1c06c45698a8e1912102c2050406)))) (q (q (ReplayFast.packedGroup 6 0x244191832105f2391c1a483131b7e07ec043808d01ca04ec6d840e598b205741ad89e2811b191c2f5808d000e250c47a80e5120505766c18c5913e1021e6df843f010e0d740fd84bd04120db41d78ba9174e14140ae8cab0ef9021e0488dbf0faa1d1c450807900e6032c17c88a1126e02446df8973010e27a46d88527086210ac38584f281b70afc159409181b6253c183809081b7068c1068091060e02441218dbf10d2036c6df86490cd614fa048c1a302ee0634106822503f636fc280835d098e19442e6825b11820244003425b9b7e07ec655850c844b22842aa88691b7e07ec655418d84c605de0d18dbf02ee253c4f5808303fa32ac3f2417782ee22240d188a105f2155443b8dbf031a0d7428081a3097a229c220807b17ba0db45aa8137114905de6df8501034612f41128007126e245417c835d031a23d4004844100f62f744a1836d02ed08964d08dbf03fa32ac0b841a3844a068c0b84225800e068e11284d90886068a121c2af10d108961218dbf044a140425e825b088610fc03d8877114a04dc1f380c1027611d45f782ed0412216c005856c84b7090c17c83071111090e2218dbf044a14040fe84bd1b7e01cc12081a3041109066338a54845714ac11541f59b9a143c0fa8b1104570aec2a04229811a1362112c94f060226b2110c981142d023618684da810f085427f808703fa023210ec25d04ca2e5a10dc46b199d08364d08936823304642aa420b8a260a5413d4203991e09ea0ffcaef041500a6014855283cb13b4498414180120d5c18581bb1019016e02d891680af07940ff814116d2015c0efc48d066a37da02bc1e503be05040ad80f901da080c02b80f703a2023c1a3843f0419015e02b80e71a860fe41b742039c6a1b3c101827d157d08365fe8ddf1a8e0d820a0c1df056a0e440a08225197e0ada0a0c20d028208662b2843305ed059e6d683b502cd050610c8141183d08660ff82190abe0f3a10cc1df055908362a786dc83ff077c15a8be517ea12d436e41e583be07441cd41df83be0be459c86b083bf03141f441c5838e0ce204ec1c5021a06ec04e41dd84621f0a0ebca0f046228320e4c12d1afe01b46a141bd81960fba0d8c3110fdd069e0e6856283470e141f3419b861a1afa026c763009a207c08e8808832307f41af82dd0bca179c32681b0831f07f4655418787660f9a0bdc171000d05be10c811d02dd05c6180802c82c716646bf415f878a0f9a00ac0150715057650a803e82a30a64294414b834a176a074c07102da1552067cb4916f2054c53240bd817a0bd2059c3cd19fd022e59b8a4102a22c3a03bc363006100b6016803500ee11043da4077863201dc3d9802d006a057c003814b0f76147c3df4077805a110c01a402d837a1efc016808b0f7900b60af869b005a1eec03b806d0f0a0574324866b02c608843e04077805a1eec05987b502be1ec421f87b304fe0a1c3db820d0f8100b605987b5092e1a6c21f80771672145c26e802d035d02ce05987bb00ee145c0f6806d169e1ecc3d8835301d102ce05980ce82c7057c29c82ab0aa902ce05987c1095e057c18c8833158a146c32785610c822eca059c69b02e2043a045c17b0f6a02cc04587b702f61ed425881630f82086c18c41638f6a125c34d82ad02c6146c0eb87b082f7022c3db8319087e1ecc20780cf82f61ec2045c4d708da033c04587b4819f11b405986cf00ed02ce3dd80b30f0a01b43d880cf063105ee036807682c70d9c222415f8632057c3de84ff0aa9057e0b187bb0d36057c15a87c081d31efc003830f0eca03a403b83a308721eda0b8c51300ed058e2aa85050631057e2aa85070631057638b855482b707441c880d682970c3427584290f0904ce5ee81328087010c099c3010f09010e02181bc82370c1c21340bf9b9a143c1c480be82330a4c08d811d0fdd029e423835b06ba029c4228119125d04be0ea8677022b14bc0ad4105868a0dca067c4f7019d03f607b82e281c309bc1b180e70a2e37540d740bf814237cc16085170696157436e83c90a9a37bc13b40a1989e045466a872680b70c0401a40098f3e2494435807318ce2494004891700b6255c43580a112a613fc28982f903be23da050c9250012245c02d895710d6144c17c800700e6028421f893901c2069c4a840a1924a002448b805b12ae21ac003807318ce0be447b8513128a052c181813712a21414514405b807e245c17c809b014224e4004832f12920fd402d895110d6145c47b80bf169e13344a984ab0a3a155c27e80fc817f02fc00440fd834600d205fc3c317dd0286004805b12a2145c0508cdb12650286004805b12a2145c3778949074602841a980be8143002402d89510a2e23dc5a78953014221aa05fc0090a2e1bbc4a48a830c2618a432c81ed089e204c0ae803480b714c41f389250a0200241978949070a24942418938807b05b41788498806b02fc01e80350a1e03f402d899105f2259c0978883136213fc10a813307ed00d66b389b51106057c02d8939007a264428b80350e7a2d3c48287b9069e01cc08e8104806b36044c189051362220c01a803c82bf2644283888281fb24140fb803d01fa26c4259888303f238cc46a40fd920a220c01e8307130600d617c803480b71c1c23b803d0d9e002201ec03d120a26bc4c880fd136a1ee402d8d648123) (q (ReplayFast.packedGroup 6 0x129c03f40858266001a03fcbef017e3902023c2eb0b0d0116080814707fe1082011c221008a02441d983e70122015403f843f008e041c29880030046279c056894b06b204ac363830d03ee188447481230c2e0f4a03fc0470212008c03f8107008a111423b83fd00aa14c4001809313f202b4042894b01de01cc4748209026e07e450d4109808a061c0484047812201141d9804701c3000c1f3404780461f82022c07f020e01542398441088601143d580070faa1f74168855907e60c343c487e308ae1b3c3f0404580fe11cc083844107fa110c0e7804500aa011c4b988a113ca01cc09b8a290a0e14144f5800313cd011e048805506b2011c1808881012201541ac8047023a1b1c31283010b52041c039815701c204dc4b240e188822692023c07f08e6041c22083fd0886073c022805511ea21a44a18073026e288c0238a290a0e253a048c07f0212079459c809101c10426084813b023e277a09dccf700fd047e00189e1126201543e9818f11390426084807f00da08a2084c07f1262008c68c89e10a2e2392083c2f9044103fe1b2836b053903f6282805481cf13ec02a40e193560c044a540d98a0e0152067c35d00a902b64ba800312ed024e00188a8810b27b400189ee80ff01fc180881080ff20a4187890280bb0e5c02ac05500ba01fc0738d1b049901fe03f805501ce02b439e844101c1015604280ad00ba0efc02a84b3088a033c22d82ef0125033e17482eb0aca10c46e0405585f6015406c80e7019e346422240d9815a039c18140cf80ba093202ac0cf015a000c0738b4f01b219cc025814300a9033e02e83be80ab02b421f826d01ce06bc5a7856b09662ce402a8565023e03f203fc2f90d59017635680ad000601fc26b80e704da13f402e84431a360be408f812d01ba03fc0ed405d80ba02160738d190d55017635582f901ce372c6df80ad1672135c05680dd0072000c03f826d09fa039c18c8085042a01741a78b7902aa2992042c0ad000601fc478896d02de25a202ec4d701ba085407f808500ba033a07fc215164903f6198833e81cf039c2ad80ad0d9e093a073c55b015a1b3c12440bf8a263482047c5131a4e035a044c5130722056c0e882c3014a099c07f4087810e0c1c21e405788e20f52027cd1b100100e607e83330ac900ce2738bf280570ed46d381df06ee0d3425b40038006015c027802b017e0bec1c48b77006600e422281ed009d015e1c4808f0112086c02b84448113023c044885107122bfc1e1847a811f145c2ae841b10a10226724806d0212015e28b8851017e0dfc6a98bfd19ce0bec015843b020e01ba01cc4b3096a039a019c4b51b9a145c10280330a861352015c0bf071200ac02b82fa8057022457f813f0a2e07d413b82c300560e2424a80c707120fa2015cdcd0a2e0de401c808f005500e609d85170456153c4288389029a015c21f8493069200e20a6c13b0a2e153c1bf80bf07120bec14e8dd5088904ee05f8dcd0712009c06682db00ae138c24a40e797ea208a05ec2b30a8102ce04f86b080bf12442b2404f817e1ac2015c003017e0bea001c13d01660e2422280030a1e07a409d80b3071232843798079019603245f2834906a203b45fe8ddf03be05cc1094003827600ac059850f071213545ae80e7029a000c027815d17ea0f8c1a881df0425013e064807905f5000e0a6850f09aa2d742668d430572013c2a680530056000c0ae80cb02e602f402f8291030105ce6e581cb1a8d057606b81cd0a5215020a6c0b302130e24222402b8a1e04240f4802b011f0c9c1cf8564805704f41c8802b01ae0e2418f82c50692313c19c402b82120e2402b8019004e03145ae8be90056023a084c50f03a604ec1bc402b8a9e0424015413b829a0ad2097c53d01f2158c2b081b3052e08e435b8494821f0e5c1c98a8680a7014c5a340e39772038c53240b38a1e34640ce408d86420e32043c2ff11fd00e65fe8b7b05b500ae6db802a80530d7c0fe81910a8e1524262890d03e500962938db1048a00e2011c023027a024401280cd034a0c8c1588338804b0094048802300520b14046833880530c5c72381a6804b008c0128029004602340438b2e80530244723809108a214ac1a44023812200a40118ac308a214ac1a480a1834a0c8c3934023805201b441b80290276024405980910052008c09d80910a2600a4036812f021e12f405083430c5d0286048802900da04bc05080df034a144c0878dbf067a05746df835d02e5057628284f7115504ee048802900da04bc05080df034a36fc25e813b004620dc0ae800106ba0cf20aec51300da008c158835504f504ee048812f0142032425e829b13f104be25e85248143024401483490a2608aa01cc527049500a60488513005236946d783e9018a03e40768267041500a6048851317ce024425e80390aca028417d8309005103966f6825304a900e601c84431b4900e66df8091097a028417d8513036e10fc1c7809f027615842218c4f07d203b42b2803918ce0b7c12b82f105de03940188599193a0a04135812e81cb00e413d402985d20bbc1c880e500521ca410b402982ba035c192802882bb0f9422240e58a26110462789f907d2364c23d80ed04f616640b1819481430244046856501fa1c9a046c09106460c841988e470692023428982a51a4202840768202811b) (ReplayFast.packedGroup 6 0x16c5294005888611dc00280c119fe3692002c099074e0be40498477088610fc0068d1900ae036c1f3833900da0ef41e584f9041e0c841048185024a1064179870b0abe1a84125808310aa00ec00240579a320e9c17c809308ee145c59c812709a2015c1d48b470832065c0c140998886072c04ac00d07dd024e23b855d088600340af408d8ad214da043c0e106d9019e04a808c804f009c0334031809e00c2033c067006d010606580c5010e0102048cb13162a14cc586408d813200da044cb6f14a2054c5a04087838e0a8a042c02b0ab9020654c8481147101763c6803d0f15004625f805d002101fe221800d07ce057c66d407d87ba00f40b04079801a0f9a039c6e700ba1812018c027006101960738065010501561ca805480d301cc02a406589fe015202dc39300a901661cc805480930dec02a403d8a02015201cc4471825008e22f8022806f118c011403388ca008a015c46d0045009e234802280431004011401f8356059a00ec00d0385004e0068174802302140088ae104b22b9a008c21d04c1003600682f900220e4400086b1027a14840094017822a0152009c09f0112039400682f90026144c0a5800300222d9404f80891c120eec0d6401380060034010800d0586004c292815a8027003416180170022004c14a80df000205640ec80230d6202bc043831d066e09fc3a8401983de05b400c8155029e286c1188a1c8033075c11e849a802f0044009800d072200741448001058605640ec80cd1b562d946358b2f06260062009c013001a05640594013801a0e4417c8a728023004c0088469002d004600983fb001a1adc269801f08d20e4400e80010ac602f430087a90a26143c288803700fe009c07b80ed01e601541c78e1f00e20ba42aa80f50292065402d841f022a100c0df8011097e2162013c00d00261adc00f80c907220a3a010c2f90279007e1c8804880330064013813100b200f4352822f0aa9004e0068391015a07446d48211069200ac17480f4802300441cb8395175100465d283991755003617d8021003a0004006843f00f6007c0198011064612542b080130a763462009c43f0aaa000417e802302d6319c00e843f071e158401c80550026107400b40398836005a008c0010042003421f82fd025e0ce2006c00d1c8e00041f18078801f283411b8b16801b319c03e80030072007406e80210002003423d89f904120db40388065023204b458d809d161d003603e8039011a391c19c832301ae003c289800d014a0942007ce4700fa00e419c83230042000404680d7075e1114001836d003a037410480710aaa0194007855d00d213d2007c0550042008c001801d048e02442af80ed022a003c609849f044600441cb8454801f0d0c202800f087501f67238001058a01e603c844480d3156c0518c0d180a36ec05a4021803a031c02b80a1071e0154049807d0006000405380b70ac2158c37980d3048e0fa4627808101da0374104807b088a1a841fd855508c605946dc8021022a01a442a40d3851a35ea05bc01d016e0fec0638057022e157c053852b0d6e000c234846302ca0b8417d40b7803a031c02b80a1015b000422240a7818e00046d240a18122077a049c0c70125025e5fb81fe81270004289807d07d2364c1d24091816e2fd203ec4d30186144c03e856508a6157203ec0c304fa025c0f382fb00fa0a92047c48d004502165cb8ad704ba2e7a040cdaf18c901fe1ff82d880fb03b4091405f8aba07140bf82a9157d015e27383ac809f0fec0114049858e017c06b40438402008a018c45d0045009607f8368803f10fc00180dd05f6007c2b28de50ac20c8c19886b901ae14ec35080ed04ce082200fc2fb01ba000c000863305621a8410480490142125200ec025182236c429382a105de38dc0c9842b0e5212e200dc35900a90036160808f06460712000c001088604b425084a70952006c081800d1a41006e0968565003a302c27a401382da0454008839902aa0fb2008c0110026112403e4013821e2a3a008ca8507262a32000c4a10ac20044000853b1a35000625084a900020044009804f15a20f2c72040138d8603ec1424011800212842b28561002212a402a84410886089c633817b02da127400d8013065a0cfc11f823b190a2832009c0130a0e046200dc4a10ac2129c00bc53b0ab9004607c83170271000600b8c69094e1b3c22180170952129c1388dc7003a11041dd800106da1164676851900ae05e416d40018942159400b8c8508861104253801f04e2015412b8001108e004428084f7033236c4031401188861a9409684410942159411384a900aa038c0b683d7000e010c0428af5014e036c5448b5517962bb45e1823300210006221812d002e1104250801f00aa000450c8b2d072a2cc2000c0bf00b212842b2801d002e110c25484a704e200040bc801a800309c4642812d00b2015457a80db067e1664041806502d2000200fc561071e34fc1c584e510a200c200bc01701f2005c2538bef09420fac29e8560803700740198d2a802f01fc1398441002e006c2218de5003a039200dc48b0351005e03f80170952006c221807f036a1104139801d09420f942b280d30652044c1b6812d00aa09cc6e2821f044e03a4038808300ca000628080010ff5006e00e8081003e01fc220801b0886102c065848880ff))) (q (ReplayFast.packedGroup 6 0x134633843f05be0bc421d855f09e6000c0e4820904ae01b413580588007004c633804d002e003c000800d00160f9c038855500620044036800280270024218834d085a0ba42b2400f803200b40078009000200341f381bd07de03b472580770a2a07ac2598013003a023c66a828b07a22afc01a4019801e000400684cb0bf20f9a00ac08f0042015a007c00d001e008c0a8803d0a2e373413c400f806a145c6e6827d04e9002600080090889001e0008027025a00340078199108e140c0b68006801f00545898a0b047a2c1a004c0250052012c00d8001082e106c00780670012017423f8070801f00a420d841f082e0094025801b001a003c2b180391a7e068401d8070801f000400682ef05e201c4011803f001e07bc00c802e804b00a405684170836025c0128369019a019c1748038802b00040068041002a1c0c019402d801a054401640298036000400682df088a319c02683e70016030423a80450052010c09a80b1022200e41c5854d05de13c4350820907de095c03680a904d500a60068001037a002c1f3804d088a006c20c80550d421a9c02980771c3a01b41c583b1005208d4024804e80ab387c02a805c8073000401c405d85de06842b1403982fa159201bc0df007100be0b88040805300a401b802f0371007e039801e80b701b401a4059810600c408c809080af1594174855280ab0bac0f84003821a000c201404f8006067a026c003029501060018140807f000c05c403d800603aa01dc00301a900de0018534806b000c09e403380060f72018c0030ced00be001876a805b000c3a1402b80062dc2014c00306e9009e00181d48047000c164401b8006217a00ac00300f9003e03681890aba02ac16740078006046c0034009887e34fa002c2fb0007000c00680228007003c002801b025a00ac0138009065600a400180bf1be6319c160802f088a00ec018833f108e048400a811d019e2ee45e18075151100a6004830f004e006c1168008801f006c013800f00060782011c0050036009c011400f803600ac004800f03fa078a007c00f0412001400d812d005600a400a805918ce2832014c209000a006c096802d0011003e1048005003604b400480290066012c103800f005b066c58e400f805a001400d812d00560be400a800f047e31c458c4033800a006c096802b163600545d4402d800a006c096802b141a005452a402980361094004401b8002006c0368cf7004e0e0a00dc0350012006c08e802d005600a41f3803300060eaa01ac00507ce006c0e08033800600ac0028df318ce0b0401781630b3200c40198333183e148a019c2c10a2637cc02f872680630be4068402f8582319c01582f9097604a2016c00d0012009c4cf402b804e00340414027804e00ac59c802e804f009c00286e3001100ae017802b004e001401687d7006615140368519025a211c018402d805600240fe8301005a00ce01580d900d2090401580d9000a000429882f902c6166463480c1111e128a017c001013500ae013800507020022013c009004e047400d402780120c041878027003600bc015803300da000401a853104bd00ce28b8005025a00c60788036805700ac3f9806d10f900ae0188517005602143f9402b8a2e00245c583f50c42186c31286170bd227dc01581f709aa13741a98a83116500c617c8874805f009c01780090036009c01984110c42193418782f900620b443f8808d104100de06c8069143100ce2a4802f00630024187830109de14dc416402f8a62000403683e6805700244fb8a931579009e000801b000a009c196812d01b201a46338a18804f002418683010a620be41e0885705a214dc1f38b390755008e41e8008803f062c582401b82e2002600480050159002617c8027001210d4217802310da006c018886e803700fc013802310da000c04180090d1a0014433801f086610bc28e84b11c76142c33583a10c3a00cc6078c8100360462011c0090d1a00fc002802710ce033c00f8009086610bc0038a451b420fd432780230c4600ac20a87ee804f007c0048433086a10bc003844108460014034800d05f210dc3468a91153228e41f380c107b20ecc0a28c2b005e042c50c8553004e1164544833b006e135c1c385ff0c1e1c6c6c88a96806f002417c8441000e0034034801f086e03040a283e718562864217810b0aa63014013c2f9086e001425985151c262f8c5328063042a013200fc009086a10bc17c801f01fa0364006802712b600c603080ba803f0be40048435085e0034013808300c202ec0184009801200dc0048441007a03e419c800d07ce010460182cd0206007a01ec4410129006e0028867019e006c4368b3910c900de2208c4f19ee223a004c441006e001c2208009000a04b4633816d0076013c0dd803d002a0462027c7ef01fa036440a8003103500f65058059011500ee2208005010e0f142fc4037801a223a018c03d01b221b2013c06512be0364437400f83ba003a00ac0d901fa06640018846800b01fc6338004802300ec2614005800a11d42218078800b10fc00280150886157400680c107ce223c28a8bef059a005c0618209013a00440be804f008600dc08180268023110c00683e717de002c002888f01820be421f807b002a1ae414280ed1a4600c40088081044601545d540118022017401dc08900b2) (q (ReplayFast.packedGroup 3 0x1164009800b0876023c01b8001078e001a000c009087e000c00c836d08b2023c01b806b03a2000423c802a8017000c004843f003211641b68021020a10bc01b805100b6001e004843f00060064722806b0096004c0008027000e007c0d84003802600240e8843f0002003416f8c67009a0f9c00583ef01da003c00b801110f201bc00a8037003a1544215856505de116c00181c9003500760048001001a004400a8879006e0744037801318ce013400b800f07de03b400582df0aa6017416b8047000634e400dc2090302095c13580308023004c004854d0a9e017410c801300ba003c006800100120fbc076800b07ce) (ReplayFast.packedGroup 0 0x14000800908660bc42b24001801210fc001801906da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21262 : (runProg 6 (evenMask 217) (s21262,get4 s21262 0) p21262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h103 h104 h116 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u108 := (R (R u124 (R (R (R Z3118 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3119 u116 116) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s21262 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4924,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,Z6720,Z887,Z887⟩,(R u121 Z2121 121),Z3645⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5107 u84 84) u93 93),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1135 7),(R Z6854 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2412,Z3868⟩,⟨⟨(R u65 Z415 65),(R (R Z5330 u90 90) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z7060,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2678,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R Z699 u94 94),(R Z5513 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1788,(R Z7459 u116 116),Z1788,Z1788⟩,Z3355,(R (R Z4762 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4960,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,Z6753,Z943,Z943⟩,(R Z2187 u122 122),Z3712⟩,⟨⟨Z270,(R Z5149 u84 84),Z270,Z270⟩,⟨(R u71 Z1172 71),Z6887,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 (R u104 Z2485 104) 108),(R Z4006 u76 76)⟩,⟨⟨Z460,(R (R Z5354 u90 90) u100 100),Z460,Z460⟩,⟨(R u127 Z1588 127),Z7096,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R Z2849 u63 63),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R u71 Z733 71),(R Z5543 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1871,Z7516,Z1871,Z1871⟩,Z3427,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4992 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z994 u28 28),Z6785,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u124 (R u108 Z2274 108) 124),Z3762⟩,⟨⟨(R u7 Z316 7),(R Z5200 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1223,Z6919,Z1223,Z1223⟩,(R (R Z2581 u54 54) u58 58),Z4082⟩,⟨⟨Z535,(R Z5379 u90 90),Z535,Z535⟩,⟨(R u65 Z1689 65),Z7207,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2926 u116 116) u128 128),(R Z4496 u100 100)⟩,⟨⟨Z779,(R (R Z5594 u100 100) u117 117),Z779,Z779⟩,⟨Z1960,(R Z7641 u116 116),Z1960,Z1960⟩,Z3501,(R (R Z4823 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5075 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z6812,Z1082,Z1082⟩,(R Z2345 u125 125),Z3818⟩,⟨⟨(R u7 Z339 7),(R Z5250 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z6975,Z1358,Z1358⟩,Z2634,(R Z4150 u84 84)⟩,⟨⟨Z625,(R (R Z5412 u90 90) u117 117),Z625,Z625⟩,⟨Z1743,Z7300,Z1743,Z1743⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨(R u1 Z817 1),Z5726,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u104 Z2071 104),Z3550,(R Z4877 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4937 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z6732,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u121 Z2128 121),Z3653⟩,⟨⟨Z194,(R Z5119 u84 84),Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z6861 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u127 Z2433 127),Z3899⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z7069,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2735,(R Z4284 u90 90)⟩,⟨⟨(R Z704 u94 94),(R (R Z5521 u93 93) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1805,(R Z7472 u116 116),Z1805,Z1805⟩,Z3375,(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4971 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R Z6762 u116 116),(R Z968 u84 84),(R Z968 u84 84)⟩,(R Z2212 u44 44),Z3733⟩,⟨⟨Z289,(R Z5166 u84 84),Z289,Z289⟩,⟨Z1194,Z6892,Z1194,Z1194⟩,(R u108 (R u104 Z2498 104) 108),(R Z4022 u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5358 u90 90) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1600 u93 93),(R Z7143 u116 116),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2858,(R Z4404 u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z5559 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,(R Z7544 u116 116),Z1897,Z1897⟩,Z3439,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5016,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z6793,Z1046,Z1046⟩,Z2310,Z3776⟩,⟨⟨(R u71 Z320 71),(R Z5205 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1230 u84 84),(R Z6930 u116 116),(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2596,Z4096⟩,⟨⟨(R Z543 u76 76),(R Z5390 u90 90),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1698 65),(R Z7225 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2947 57),Z4570⟩,⟨⟨Z788,Z5635,Z788,Z788⟩,⟨(R u104 Z1965 104),Z7800,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3509,(R Z4835 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5080 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z6818,Z1105,Z1105⟩,(R u126 Z2380 126),Z3826⟩,⟨⟨(R u71 Z362 71),Z5286,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1368 92),(R Z6990 u116 116),(R u92 Z1368 92),(R u92 Z1368 92)⟩,Z2655,(R Z4168 u84 84)⟩,⟨⟨Z647,(R Z5444 u100 100),Z647,Z647⟩,⟨Z1756,Z7370,Z1756,Z1756⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R u65 Z845 65),Z5763,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u104 (R (R Z2078 u100 100) u103 103) 104),Z3570,(R Z4884 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4944 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z6737,Z919,Z919⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3670⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5128 u84 84) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),(R Z6867 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u127 Z2443 127),(R Z3976 u76 76)⟩,⟨⟨(R u65 Z431 65),(R Z5342 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z7075,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u126 Z2812 126),(R Z4296 u90 90)⟩,⟨⟨(R u7 Z713 7),(R (R Z5525 u93 93) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u103 103),(R Z7499 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3385,(R (R (R Z4785 u76 76) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4976 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z974,Z6767,Z974,Z974⟩,(R u108 Z2220 108),Z3752⟩,⟨⟨Z294,(R Z5180 u84 84),Z294,Z294⟩,⟨Z1201,Z6898,Z1201,Z1201⟩,(R u57 Z2518 57),(R Z4038 u76 76)⟩,⟨⟨(R Z491 u90 90),(R Z5365 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u92 Z1637 92),(R Z7156 u116 116),(R u92 Z1637 92),(R u92 Z1637 92)⟩,Z2878,Z4446⟩,⟨⟨(R u71 Z749 71),(R Z5567 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z7586 u116 116),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,Z3446,(R (R Z4815 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5037,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z6798,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,(R (R Z2320 u46 46) u61 61),Z3783⟩,⟨⟨(R u71 Z327 71),(R Z5225 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),Z6940,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2610 u116 116) u122 122),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z548,(R Z5397 u90 90),Z548,Z548⟩,⟨(R u65 Z1704 65),(R Z7246 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2963 121),Z4650⟩,⟨⟨(R Z805 u76 76),(R Z5672 u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1975,(R Z7817 u116 116),Z1975,Z1975⟩,Z3521,(R Z4849 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5084 u84 84) u90 90) u117 117),Z159,Z159⟩,⟨Z1121,Z6826,Z1121,Z1121⟩,(R u126 Z2388 126),Z3830⟩,⟨⟨(R u71 Z366 71),(R (R Z5315 u90 90) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 Z1373 92),Z7039,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R (R Z2663 u116 116) u123 123),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z652,(R (R Z5450 u100 100) u117 117),Z652,Z652⟩,⟨(R Z1761 u100 100),Z7404,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3321,(R Z4748 u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z5828 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2083,Z3609,(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4948 u90 90) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z6746 u116 116),Z935,Z935⟩,(R u108 Z2166 108),Z3677⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z6881 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z3990 u76 76)⟩,⟨⟨Z452,(R Z5346 u90 90),Z452,Z452⟩,⟨(R Z1578 u63 63),Z7084,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u126 Z2818 126),(R Z4322 u100 100)⟩,⟨⟨(R u7 Z720 7),(R (R Z5529 u93 93) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1834,(R Z7510 u116 116),Z1834,Z1834⟩,Z3413,(R (R Z4789 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4985,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R Z6777 u116 116),Z982,Z982⟩,Z2233,Z3757⟩,⟨⟨(R u7 Z305 7),(R (R Z5194 u90 90) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1210,Z6905,Z1210,Z1210⟩,(R u121 Z2547 121),(R Z4068 u93 93)⟩,⟨⟨Z514,(R Z5375 u90 90),Z514,Z514⟩,⟨(R (R Z1656 u94 94) u128 128),Z7195,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z4478 u100 100)⟩,⟨⟨Z770,(R Z5588 u100 100),Z770,Z770⟩,⟨(R u104 Z1951 104),(R Z7610 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3472,(R (R Z4819 u76 76) u93 93)⟩⟩,⟨⟨⟨Z88,(R Z5060 u84 84),Z88,Z88⟩,⟨Z1077,Z6807,Z1077,Z1077⟩,Z2334,Z3801⟩,⟨⟨Z334,(R Z5232 u93 93),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z6957 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2619,(R Z4138 u84 84)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5404 u90 90) u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1723,(R Z7276 u116 116),Z1723,Z1723⟩,(R u57 Z3034 57),(R Z4696 u117 117)⟩,⟨⟨(R Z809 u76 76),(R Z5693 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u7 Z1995 7),Z3545,(R Z4863 u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z5102 u84 84) u93 93),Z164,Z164⟩,⟨(R Z1127 u94 94),Z6833,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u126 Z2394 126),Z3840⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5323 u90 90) u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u124 (R u92 Z1427 92) 124),Z7050,(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩,Z2670,(R Z4208 u100 100)⟩,⟨⟨Z663,(R (R Z5509 u93 93) u100 100),Z663,Z663⟩,⟨Z1770,(R Z7421 u116 116),Z1770,Z1770⟩,Z3335,(R (R Z4755 u76 76) u84 84)⟩,⟨⟨Z875,Z6716,Z875,Z875⟩,(R u121 Z2112 121),Z3619,(R Z4914 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4927,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z6724,Z897,Z897⟩,(R u121 Z2123 121),Z3647⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5108 u84 84) u93 93),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1137 7),Z6856,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2427 u63 63),Z3875⟩,⟨⟨(R u65 Z418 65),(R (R Z5332 u90 90) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z7061,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2679,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R Z701 u94 94),(R Z5514 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1789,Z7461,Z1789,Z1789⟩,Z3357,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4966 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),Z6756,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2189,Z3713⟩,⟨⟨Z284,(R Z5151 u84 84),Z284,Z284⟩,⟨(R u71 Z1174 71),Z6888,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u108 Z2487 108),(R Z4010 u76 76)⟩,⟨⟨Z462,(R (R Z5355 u90 90) u100 100),Z462,Z462⟩,⟨(R u127 Z1589 127),Z7098,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2850 u63 63),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u71 Z736 71),(R Z5544 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1879,(R Z7520 u116 116),Z1879,Z1879⟩,Z3428,(R (R Z4794 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4997 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z996 u28 28),Z6786,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u124 (R u108 Z2280 108) 124),Z3763⟩,⟨⟨(R u7 Z317 7),(R Z5201 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1224,Z6920,Z1224,Z1224⟩,(R (R Z2582 u54 54) u58 58),Z4084⟩,⟨⟨Z538,(R Z5382 u90 90),Z538,Z538⟩,⟨(R u65 Z1692 65),(R Z7213 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2939 57),(R (R Z4498 u100 100) u117 117)⟩,⟨⟨Z780,(R Z5595 u100 100),Z780,Z780⟩,⟨(R u104 Z1961 104),(R Z7710 u116 116),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z3503,(R Z4829 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1087 30),Z6815,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R Z2346 u125 125),Z3823⟩,⟨⟨(R u7 Z340 7),(R (R Z5254 u100 100) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z6976,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2635,(R Z4154 u84 84)⟩,⟨⟨Z629,(R (R Z5419 u93 93) u100 100),Z629,Z629⟩,⟨Z1744,(R Z7305 u116 116),Z1744,Z1744⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z4736 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5727,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u104 Z2072 104),Z3564,(R (R Z4879 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4938 u90 90) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z6733,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2131,Z3656⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5120 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z6862,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u127 Z2437 127),(R Z3903 u84 84)⟩,⟨⟨(R u65 Z427 65),(R (R Z5337 u90 90) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z7070,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2740 u54 54) u61 61),(R Z4292 u90 90)⟩,⟨⟨Z705,(R (R Z5522 u93 93) u100 100),Z705,Z705⟩,⟨(R (R Z1813 u100 100) u103 103),Z7489,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3376,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4972 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z6763,Z969,Z969⟩,(R u108 Z2216 108),Z3735⟩,⟨⟨Z290,(R Z5167 u84 84),Z290,Z290⟩,⟨Z1195,Z6893,Z1195,Z1195⟩,Z2507,(R Z4026 u76 76)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5359 u90 90) u100 100) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1606,Z7145,Z1606,Z1606⟩,(R u127 Z2860 127),(R Z4412 u93 93)⟩,⟨⟨(R u71 Z745 71),(R Z5560 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1919 u103 103),(R Z7550 u116 116),(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z3441,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5018,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,Z6794,Z1049,Z1049⟩,(R (R Z2316 u46 46) u61 61),Z3778⟩,⟨⟨(R u71 Z321 71),(R Z5208 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),Z6934,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2605,Z4104⟩,⟨⟨(R Z544 u76 76),(R Z5391 u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1700 65),Z7227,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4600⟩,⟨⟨Z798,(R Z5663 u100 100),Z798,Z798⟩,⟨(R u104 Z1966 104),(R Z7801 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3512,(R (R Z4838 u76 76) u100 100)⟩⟩,⟨⟨⟨Z155,(R (R Z5081 u84 84) u90 90),Z155,Z155⟩,⟨Z1108,Z6821,Z1108,Z1108⟩,(R u126 Z2382 126),Z3827⟩,⟨⟨(R u71 Z363 71),Z5289,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 Z1369 92),Z7009,(R u92 Z1369 92),(R u92 Z1369 92)⟩,Z2658,(R Z4170 u84 84)⟩,⟨⟨(R Z649 u93 93),(R Z5446 u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1758,(R Z7375 u116 116),Z1758,Z1758⟩,Z3317,(R Z4742 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5765,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u104 (R (R Z2079 u100 100) u103 103) 104),Z3572,(R Z4886 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4945 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,Z6740,Z921,Z921⟩,(R (R Z2161 u46 46) u58 58),Z3671⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5130 u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),Z6868,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u127 Z2446 127),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z436,(R Z5343 u90 90),Z436,Z436⟩,⟨Z1553,(R Z7080 u116 116),Z1553,Z1553⟩,(R u126 Z2813 126),(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R u7 Z714 7),(R (R Z5526 u93 93) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1821,Z7501,Z1821,Z1821⟩,Z3386,(R (R Z4786 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4981,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,Z6771,Z976,Z976⟩,(R u108 Z2222 108),Z3753⟩,⟨⟨Z295,(R (R Z5183 u84 84) u117 117),Z295,Z295⟩,⟨Z1203,(R Z6899 u116 116),Z1203,Z1203⟩,(R u121 Z2535 121),(R Z4052 u84 84)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5366 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u92 Z1638 92),(R Z7170 u116 116),(R u92 Z1638 92),(R u92 Z1638 92)⟩,Z2885,Z4450⟩,⟨⟨(R u71 Z751 71),(R (R Z5568 u93 93) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1924,Z7605,Z1924,Z1924⟩,Z3447,(R (R Z4816 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5039,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6799,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,Z2322,Z3784⟩,⟨⟨(R u71 Z328 71),(R Z5227 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),(R Z6944 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2611 u122 122),(R Z4130 u84 84)⟩,⟨⟨Z551,(R Z5398 u90 90),Z551,Z551⟩,⟨Z1712,Z7265,Z1712,Z1712⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4654⟩,⟨⟨(R Z806 u76 76),(R Z5681 u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1990 7),(R Z7830 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3522,(R Z4851 u76 76)⟩⟩,⟨⟨⟨Z161,(R (R Z5085 u84 84) u90 90),Z161,Z161⟩,⟨(R Z1123 u94 94),Z6830,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u126 Z2390 126),Z3833⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5317 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u92 Z1375 92),Z7040,(R u92 Z1375 92),(R u92 Z1375 92)⟩,(R (R Z2664 u116 116) u123 123),(R Z4192 u90 90)⟩,⟨⟨Z653,Z5465,Z653,Z653⟩,⟨(R Z1762 u100 100),(R Z7409 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z3322,(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u65 Z854 65),Z5854,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2086 57),Z3610,(R (R Z4907 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4949 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,Z6750,Z938,Z938⟩,(R u108 Z2173 108),Z3707⟩,⟨⟨Z247,(R Z5138 u84 84),Z247,Z247⟩,⟨(R u71 Z1167 71),Z6884,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R Z3996 u76 76) u93 93)⟩,⟨⟨Z453,(R (R Z5348 u90 90) u117 117),Z453,Z453⟩,⟨(R Z1579 u63 63),Z7087,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2825,Z4350⟩,⟨⟨(R u7 Z722 7),(R Z5534 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1839 u40 40) u44 44),Z7513,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,Z3422,(R (R Z4790 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4986,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,Z6779,Z983,Z983⟩,(R Z2241 u123 123),Z3758⟩,⟨⟨(R u7 Z306 7),(R Z5195 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1212,Z6906,Z1212,Z1212⟩,(R Z2556 u117 117),Z4070⟩,⟨⟨Z515,(R Z5376 u90 90),Z515,Z515⟩,⟨(R u1 Z1663 1),(R Z7200 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u104 Z2907 104),(R Z4484 u100 100)⟩,⟨⟨Z771,(R Z5590 u100 100),Z771,Z771⟩,⟨(R u104 Z1952 104),(R Z7616 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3489,(R (R Z4820 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5065 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1078 30),Z6809,(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2336,Z3803⟩,⟨⟨(R u7 Z335 7),(R Z5235 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6960,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2620,(R Z4140 u84 84)⟩,⟨⟨Z599,(R Z5405 u90 90),Z599,Z599⟩,⟨Z1724,Z7294,Z1724,Z1724⟩,(R u126 Z3207 126),(R Z4712 u117 117)⟩,⟨⟨(R Z810 u76 76),(R (R Z5694 u100 100) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u7 Z1996 7),Z3546,(R Z4865 u76 76)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5103 u84 84) u93 93) u100 100),Z165,Z165⟩,⟨(R Z1128 u94 94),Z6836,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2396,Z3854⟩,⟨⟨Z387,(R (R Z5327 u90 90) u93 93),Z387,Z387⟩,⟨(R u92 (R (R (R Z1441 u76 76) u84 84) u90 90) 92),(R Z7051 u116 116),(R u92 (R (R (R Z1441 u76 76) u84 84) u90 90) 92),(R u92 (R (R (R Z1441 u76 76) u84 84) u90 90) 92)⟩,Z2672,Z4232⟩,⟨⟨Z683,(R Z5510 u93 93),Z683,Z683⟩,⟨Z1773,Z7427,Z1773,Z1773⟩,Z3351,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨Z877,Z6717,Z877,Z877⟩,(R u121 Z2115 121),Z3620,(R Z4915 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,Z6725,Z909,Z909⟩,(R u121 Z2125 121),Z3649⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z5112 u84 84) u93 93),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1139 7),Z6857,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2428,Z3881⟩,⟨⟨(R u65 Z421 65),(R (R Z5333 u90 90) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z7066 u116 116),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,Z2682,(R Z4272 u90 90)⟩,⟨⟨(R Z702 u94 94),(R Z5515 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1790,(R Z7466 u116 116),Z1790,Z1790⟩,Z3372,(R (R Z4770 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4967 u93 93) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z6757,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2207,Z3715⟩,⟨⟨Z287,(R Z5157 u84 84),Z287,Z287⟩,⟨(R u71 Z1175 71),Z6889,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u104 Z2489 104),(R Z4012 u76 76)⟩,⟨⟨Z473,(R (R Z5356 u90 90) u100 100),Z473,Z473⟩,⟨(R u127 Z1597 127),(R Z7105 u116 116),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R Z2851 u63 63),(R Z4400 u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z5551 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1885,Z7539,Z1885,Z1885⟩,Z3430,(R (R (R Z4795 u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5002,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,Z6787,Z1032,Z1032⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3764⟩,⟨⟨(R u71 Z318 71),(R Z5202 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1228,Z6924,Z1228,Z1228⟩,(R (R Z2585 u54 54) u58 58),Z4090⟩,⟨⟨(R Z540 u76 76),(R Z5383 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1694 65),Z7216,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2945 57),(R (R Z4500 u100 100) u117 117)⟩,⟨⟨Z783,Z5632,Z783,Z783⟩,⟨(R u104 Z1962 104),(R Z7716 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3505,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5077 u84 84) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z6816 u116 116),Z1088,Z1088⟩,(R Z2347 u125 125),Z3824⟩,⟨⟨(R u7 Z342 7),Z5260,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R Z6980 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2651,(R Z4162 u84 84)⟩,⟨⟨Z632,(R Z5423 u93 93),Z632,Z632⟩,⟨Z1746,Z7308,Z1746,Z1746⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R u65 Z840 65),Z5753,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u104 Z2076 104),Z3568,(R Z4880 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4939 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z915 u90 90),Z6734,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2136,Z3658⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5121 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z6863,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u127 Z2439 127),Z3931⟩,⟨⟨(R u65 Z428 65),(R (R Z5340 u90 90) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z7071,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R (R Z2741 u54 54) u61 61),(R Z4294 u90 90)⟩,⟨⟨(R u7 Z707 7),(R (R Z5523 u93 93) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7490,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3382,(R Z4781 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4973 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z6764,Z971,Z971⟩,(R u108 Z2217 108),Z3737⟩,⟨⟨Z291,(R Z5172 u84 84),Z291,Z291⟩,⟨Z1198,Z6894,Z1198,Z1198⟩,(R u57 Z2509 57),(R Z4030 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5360 u90 90) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1614,(R Z7150 u116 116),Z1614,Z1614⟩,(R u127 Z2869 127),(R Z4422 u100 100)⟩,⟨⟨(R u71 Z746 71),(R Z5563 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1920 u103 103) u117 117),Z7570,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,Z3443,(R (R Z4813 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5022,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u93 93),Z6795,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R (R Z2318 u46 46) u61 61),Z3780⟩,⟨⟨(R u71 Z324 71),(R Z5222 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1233 u84 84),Z6938,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R (R Z2607 u116 116) u122 122),(R Z4124 u84 84)⟩,⟨⟨Z545,(R (R Z5393 u90 90) u117 117),Z545,Z545⟩,⟨(R u65 Z1701 65),(R Z7236 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2961 121),Z4602⟩,⟨⟨Z799,(R Z5666 u100 100),Z799,Z799⟩,⟨Z1968,(R Z7806 u116 116),Z1968,Z1968⟩,Z3515,(R (R Z4839 u76 76) u100 100)⟩⟩,⟨⟨⟨Z156,(R (R Z5082 u84 84) u90 90),Z156,Z156⟩,⟨Z1115,Z6822,Z1115,Z1115⟩,(R u126 Z2384 126),Z3828⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5292,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u92 Z1370 92),(R Z7014 u116 116),(R u92 Z1370 92),(R u92 Z1370 92)⟩,(R (R Z2660 u116 116) u123 123),(R Z4172 u84 84)⟩,⟨⟨(R Z650 u93 93),(R Z5447 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1759 u100 100),Z7398,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z3318,(R Z4745 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5790,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u104 (R Z2080 u103 103) 104),Z3574,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4946 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z6741,Z926,Z926⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3672⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5132 u84 84) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),Z6871,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2449 u103 103),(R Z3984 u76 76)⟩,⟨⟨Z440,(R Z5344 u90 90),Z440,Z440⟩,⟨Z1554,Z7081,Z1554,Z1554⟩,(R u126 Z2815 126),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u7 Z716 7),(R (R Z5527 u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,Z7503,Z1822,Z1822⟩,Z3388,(R (R (R Z4787 u76 76) u90 90) u100 100)⟩⟩,⟨⟨⟨Z35,Z4982,Z35,Z35⟩,⟨Z977,Z6772,Z977,Z977⟩,(R u108 Z2224 108),Z3754⟩,⟨⟨Z296,(R Z5184 u84 84),Z296,Z296⟩,⟨Z1205,Z6900,Z1205,Z1205⟩,(R u121 Z2541 121),Z4056⟩,⟨⟨Z493,(R (R Z5369 u90 90) u117 117),Z493,Z493⟩,⟨Z1640,Z7191,Z1640,Z1640⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),Z4452⟩,⟨⟨Z754,(R Z5569 u93 93),Z754,Z754⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7606,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3469,(R (R Z4817 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5057 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z6804 u116 116),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,Z2323,Z3786⟩,⟨⟨(R u71 Z330 71),(R Z5228 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z6948,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2612 u116 116) u122 122),(R Z4131 u84 84)⟩,⟨⟨Z557,(R (R Z5399 u90 90) u117 117),Z557,Z557⟩,⟨Z1713,(R Z7270 u116 116),Z1713,Z1713⟩,(R u57 Z3032 57),Z4676⟩,⟨⟨(R Z807 u76 76),(R Z5682 u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,(R u7 Z1992 7),Z3524,(R Z4860 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R Z5088 u84 84) u93 93),Z162,Z162⟩,⟨(R Z1124 u94 94),Z6831,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u126 Z2391 126),Z3835⟩,⟨⟨(R u71 Z368 71),(R Z5319 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,Z7042,Z1384,Z1384⟩,Z2667,(R Z4200 u93 93)⟩,⟨⟨Z654,Z5482,Z654,Z654⟩,⟨(R Z1764 u100 100),Z7412,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z3326,(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),Z6713,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u57 Z2089 57),Z3611,(R Z4908 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4954 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z6751,Z940,Z940⟩,(R u108 Z2175 108),Z3708⟩,⟨⟨Z268,(R Z5140 u84 84),Z268,Z268⟩,⟨(R u71 Z1169 71),Z6885,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z3998 u76 76)⟩,⟨⟨Z456,(R (R Z5352 u90 90) u100 100),Z456,Z456⟩,⟨Z1584,(R Z7093 u116 116),Z1584,Z1584⟩,Z2826,Z4352⟩,⟨⟨(R u7 Z723 7),(R Z5535 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1842 u44 44),Z7514,(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z3424,(R (R Z4791 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4987 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z6780,Z986,Z986⟩,(R u108 Z2269 108),Z3759⟩,⟨⟨(R u7 Z308 7),(R (R Z5196 u90 90) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1217,Z6910,Z1217,Z1217⟩,Z2560,Z4072⟩,⟨⟨Z518,(R Z5377 u90 90),Z518,Z518⟩,⟨(R u1 Z1666 1),Z7203,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u104 Z2914 104),(R Z4486 u100 100)⟩,⟨⟨Z774,(R Z5591 u100 100),Z774,Z774⟩,⟨(R u104 Z1953 104),Z7636,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3498,(R (R Z4821 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5066 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z6810,Z1079,Z1079⟩,(R Z2342 u125 125),Z3805⟩,⟨⟨(R u7 Z336 7),Z5241,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6964,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2623,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z609,(R (R Z5408 u90 90) u117 117),Z609,Z609⟩,⟨Z1726,Z7295,Z1726,Z1726⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨Z811,(R (R Z5698 u100 100) u117 117),Z811,Z811⟩,(R u7 Z1997 7),Z3547,(R Z4868 u76 76)⟩⟩,⟨⟨⟨Z166,(R (R Z5104 u84 84) u93 93),Z166,Z166⟩,⟨Z1129,(R Z6837 u116 116),Z1129,Z1129⟩,Z2401,Z3861⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1461,Z7055,Z1461,Z1461⟩,Z2673,Z4244⟩,⟨⟨Z691,(R Z5511 u93 93),Z691,Z691⟩,⟨Z1779,Z7437,Z1779,Z1779⟩,Z3352,(R (R Z4760 u76 76) u84 84)⟩,⟨⟨Z879,Z6718,Z879,Z879⟩,(R u121 Z2117 121),Z3642,(R Z4921 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4934,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z6729 u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 Z2126 121),Z3651⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z5115 u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1141 7),Z6860,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u127 Z2430 127),(R Z3895 u76 76)⟩,⟨⟨(R u65 Z422 65),(R (R Z5334 u90 90) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z7068,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2685,(R Z4276 u90 90)⟩,⟨⟨(R Z703 u94 94),(R (R Z5517 u93 93) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1791,Z7468,Z1791,Z1791⟩,Z3373,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4969 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z6758,(R Z967 u84 84),(R Z967 u84 84)⟩,(R Z2210 u44 44),Z3716⟩,⟨⟨Z288,(R Z5165 u84 84),Z288,Z288⟩,⟨Z1193,Z6890,Z1193,Z1193⟩,(R u108 (R u104 Z2491 104) 108),(R Z4014 u76 76)⟩,⟨⟨Z484,(R (R Z5357 u90 90) u100 100),Z484,Z484⟩,⟨(R u127 Z1598 127),(R Z7126 u116 116),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u127 Z2856 127),(R Z4403 u93 93)⟩,⟨⟨(R u71 Z740 71),(R Z5552 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1893,Z7540,Z1893,Z1893⟩,Z3434,(R (R Z4796 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5015,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R Z6791 u116 116),Z1044,Z1044⟩,Z2295,Z3775⟩,⟨⟨(R u71 Z319 71),(R (R Z5204 u90 90) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),Z6925,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2586 u54 54) u58 58),Z4094⟩,⟨⟨(R Z541 u76 76),(R (R Z5386 u90 90) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1695 65),Z7220,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2946 57),Z4560⟩,⟨⟨Z787,Z5633,Z787,Z787⟩,⟨(R u104 Z1963 104),Z7769,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3506,(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5078 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z6817,Z1103,Z1103⟩,(R u126 Z2377 126),Z3825⟩,⟨⟨(R u71 Z361 71),Z5271,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),Z6985,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2652,(R Z4166 u84 84)⟩,⟨⟨(R Z646 u93 93),(R Z5424 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1755,Z7309,Z1755,Z1755⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4738 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5762,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u104 (R (R Z2077 u100 100) u103 103) 104),Z3569,(R Z4883 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4940 u90 90) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z6735,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3663⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5127 u84 84) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z6866,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2440,(R Z3974 u76 76)⟩,⟨⟨(R u65 Z430 65),(R Z5341 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z7074,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u126 Z2809 126),(R Z4295 u90 90)⟩,⟨⟨(R u7 Z710 7),(R (R Z5524 u93 93) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1816 u100 100) u103 103),Z7492,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,Z3384,(R (R Z4784 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4975 u93 93) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z6766,Z973,Z973⟩,(R u108 Z2219 108),Z3738⟩,⟨⟨Z293,(R Z5178 u84 84),Z293,Z293⟩,⟨Z1200,Z6895,Z1200,Z1200⟩,(R u57 Z2512 57),(R Z4032 u76 76)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5363 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7155,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R Z2874 u103 103) u117 117),Z4442⟩,⟨⟨(R u71 Z748 71),(R Z5566 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1921 u103 103) u117 117),Z7581,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,Z3445,(R (R (R Z4814 u76 76) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5036,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u117 117),Z6797,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R (R Z2319 u46 46) u61 61),Z3782⟩,⟨⟨(R u71 Z325 71),(R (R Z5223 u93 93) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1234 u84 84),Z6939,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R (R Z2608 u116 116) u122 122),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨Z547,(R Z5394 u90 90),Z547,Z547⟩,⟨(R u65 Z1703 65),Z7241,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2962 121),Z4604⟩,⟨⟨Z800,(R Z5669 u100 100),Z800,Z800⟩,⟨Z1969,(R Z7815 u116 116),Z1969,Z1969⟩,Z3519,(R (R Z4843 u76 76) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R Z5083 u84 84) u90 90),Z158,Z158⟩,⟨Z1118,Z6823,Z1118,Z1118⟩,(R u126 Z2386 126),Z3829⟩,⟨⟨(R u71 Z365 71),(R (R Z5313 u90 90) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u92 Z1372 92),(R Z7020 u116 116),(R u92 Z1372 92),(R u92 Z1372 92)⟩,(R (R Z2661 u116 116) u123 123),(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R Z651 u93 93),(R Z5448 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1760 u100 100),Z7403,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3319,(R Z4746 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5793,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u104 (R (R Z2081 u100 100) u103 103) 104),Z3608,(R (R Z4905 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4947 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z6745,Z932,Z932⟩,(R u108 Z2164 108),Z3675⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5133 u84 84) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),(R Z6872 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2454,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z443,(R Z5345 u90 90),Z443,Z443⟩,⟨Z1574,Z7082,Z1574,Z1574⟩,(R u126 Z2816 126),(R Z4316 u93 93)⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,Z7505,Z1828,Z1828⟩,Z3390,(R (R Z4788 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4983,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,Z6773,Z980,Z980⟩,Z2226,Z3756⟩,⟨⟨(R u7 Z304 7),(R Z5193 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1207,Z6903,Z1207,Z1207⟩,(R u121 Z2542 121),(R Z4060 u90 90)⟩,⟨⟨Z503,(R Z5374 u90 90),Z503,Z503⟩,⟨(R u92 Z1649 92),Z7194,(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R (R Z2900 u54 54) u64 64),(R Z4474 u100 100)⟩,⟨⟨Z758,(R Z5587 u100 100),Z758,Z758⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z7609,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3471,(R (R Z4818 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5059 u84 84) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z6806,Z1076,Z1076⟩,Z2332,Z3791⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5229 u93 93),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u121 Z1276 121),Z6952,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2613,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5400 u90 90),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1714,Z7275,Z1714,Z1714⟩,(R u57 Z3033 57),(R Z4680 u117 117)⟩,⟨⟨Z808,(R (R Z5683 u100 100) u117 117),Z808,Z808⟩,(R u7 Z1993 7),Z3525,(R Z4862 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z5094 u84 84),Z163,Z163⟩,⟨(R Z1126 u94 94),Z6832,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u126 Z2393 126),Z3837⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5320 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1393 u123 123),Z7046,(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2669,Z4204⟩,⟨⟨Z657,Z5485,Z657,Z657⟩,⟨Z1768,Z7416,Z1768,Z1768⟩,Z3328,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨Z864,Z6715,Z864,Z864⟩,(R u57 Z2095 57),Z3613,(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4956,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,Z6752,Z942,Z942⟩,(R u108 Z2177 108),Z3710⟩,⟨⟨Z269,(R Z5142 u84 84),Z269,Z269⟩,⟨(R u71 Z1171 71),Z6886,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u104 Z2482 104),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨Z459,(R (R Z5353 u90 90) u100 100),Z459,Z459⟩,⟨(R u127 Z1586 127),Z7095,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2848,(R Z4372 u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z5539 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1844 u40 40) u44 44),Z7515,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z3425,(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4988,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z6782,Z989,Z989⟩,(R u124 (R u108 Z2271 108) 124),Z3760⟩,⟨⟨(R u7 Z315 7),(R Z5198 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,Z6918,Z1222,Z1222⟩,Z2576,(R Z4076 u100 100)⟩,⟨⟨Z519,(R (R Z5378 u90 90) u117 117),Z519,Z519⟩,⟨(R u1 Z1672 1),Z7204,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u104 Z2920 104),(R Z4494 u100 100)⟩,⟨⟨Z777,(R Z5592 u100 100),Z777,Z777⟩,⟨(R u104 Z1954 104),Z7637,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3500,(R (R (R Z4822 u76 76) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1081 30),Z6811,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R Z2344 u125 125),Z3806⟩,⟨⟨(R u7 Z337 7),(R Z5243 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z6969 u116 116),Z1341,Z1341⟩,Z2632,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨Z620,(R Z5409 u90 90),Z620,Z620⟩,⟨Z1729,Z7299,Z1729,Z1729⟩,(R u127 Z3257 127),(R Z4734 u76 76)⟩,⟨⟨(R u1 Z814 1),Z5709,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u104 Z2070 104),Z3548,(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5105 u84 84) u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),Z6849,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2402,Z3866⟩,⟨⟨(R u1 Z398 1),(R (R Z5329 u90 90) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z7056,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2676,(R Z4256 u90 90)⟩,⟨⟨Z693,(R Z5512 u93 93),Z693,Z693⟩,⟨Z1787,(R Z7442 u116 116),Z1787,Z1787⟩,Z3353,(R (R Z4761 u76 76) u84 84)⟩,⟨⟨Z882,Z6719,Z882,Z882⟩,(R u121 Z2119 121),Z3644,(R Z4923 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21262 ok21262)
