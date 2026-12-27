import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s39025 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 1433647) (lf 8265042170506912530496) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 666607517010395144) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444022773874507946) (lf 1071975470918910040) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 647199) (lf 123158724870216) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 125358016593996) (lf 1499191) (lf 1499191)) (node (lf 121510599237843) (lf 7231790286609372577804) (lf 121510599237843) (lf 121510599237843)) (lf 1728691)) (node (node (lf 117659959279767) (lf 7379562406379015110684) (lf 117659959279767) (lf 117659959279767)) (node (lf 11732417495893667069982) (lf 792710508083281932) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709622493385) (lf 972858889278717972) (lf 123709622493385) (lf 123709622493385)) (lf 3195149)) (node (node (lf 1368227) (lf 8412670155297269645356) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 1130514568285077542) (lf 117111747289221) (lf 117111747289221)) (node (lf 140752589652184) (lf 999917870841004064) (lf 140752589652184) (lf 140752589652184)) (lf 3211591))) (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (node (lf 12819226795) (lf 8265105220901695832128) (lf 12819226795) (lf 12819226795)) (node (lf 1062970472097415308) (lf 972852292208558088) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177957) (lf 909835981749305414) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957257) (lf 125358553464916) (lf 5435957257) (lf 5435957257)) (node (lf 105015642841239) (lf 128657088397396) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775721031) (lf 7305604284502109274124) (lf 52232775721031) (lf 52232775721031)) (lf 1693419988264583256)) (node (node (lf 1286173) (lf 8633995046589074866204) (lf 1286173) (lf 1286173)) (node (lf 35738356260897) (lf 1130512368053829652) (lf 35738356260897) (lf 35738356260897)) (node (lf 1810525) (lf 7969876227838769135638) (lf 1810525) (lf 1810525)) (lf 3211543)) (node (node (lf 125355869618308) (lf 7527109351664846848054) (lf 125355869618308) (lf 125355869618308)) (node (lf 14430052551) (lf 1130514568956166192) (lf 14430052551) (lf 14430052551)) (node (lf 1603345246266892386) (lf 7969876236634862157862) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3293521))) (node (node (node (lf 4899020805) (lf 112161729380396) (lf 4899020805) (lf 4899020805)) (node (lf 7583834161) (lf 112163608428616) (lf 7583834161) (lf 7583834161)) (node (lf 16040714439) (lf 882806691161735176) (lf 16040714439) (lf 16040714439)) (lf 132507192090799)) (node (node (lf 10403111059) (lf 128658162139236) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (node (lf 122609976631495) (lf 101164465651724) (lf 122609976631495) (lf 122609976631495)) (lf 2105595)) (node (node (lf 121506572230805) (lf 136349911810076) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033730115) (lf 1130525562327777302) (lf 5033730115) (lf 5033730115)) (node (lf 14832738461) (lf 972878684917268506) (lf 14832738461) (lf 14832738461)) (lf 3211559)) (node (node (lf 10994736874783114616866) (lf 117659958689846) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 13490512069) (lf 1130522266477199422) (lf 13490512069) (lf 13490512069)) (node (lf 1630375) (lf 101166881570864) (lf 1630375) (lf 1630375)) (lf 3162463))) (node (node (node (lf 86321394720901) (lf 123157785346106) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 891787498379329544) (lf 5839167571) (lf 5839167571)) (lf 17248952497)) (node (node (lf 14295474325) (lf 8855211860285916020764) (lf 14295474325) (lf 14295474325)) (node (lf 1126002723126591642) (lf 138001058430984) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332287348809) (lf 891794094777696276) (lf 53332287348809) (lf 53332287348809)) (lf 3195139)) (node (node (lf 6375596055) (lf 8633941012189639344172) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 96764875374624) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 108863999754272) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 33538393350187) (lf 109963645616186) (lf 33538393350187) (lf 33538393350187)) (node (lf 12175328513094859710530) (lf 138003205521488) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 136355549839560) (lf 999903583229689918) (lf 136355549839560) (lf 136355549839560)) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 7449485359) (lf 7896125303430559924288) (lf 7449485359) (lf 7449485359)) (node (lf 100344827939109294114897932) (lf 7231799291609604079624) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742797) (lf 7969876249829001691198) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 136352864600136) (lf 1695889) (lf 1695889)) (node (lf 65425170161703) (lf 131955086458956) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330785941) (lf 7969660049559096819724) (lf 121510330785941) (lf 121510330785941)) (lf 958549)) (node (node (lf 3959660571) (lf 8265006121918684200988) (lf 3959660571) (lf 3959660571)) (node (lf 106115691405471) (lf 1130512367516958732) (lf 106115691405471) (lf 106115691405471)) (node (lf 9150593986187843240136) (lf 101165136347158) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3326221)) (node (node (lf 11476983971) (lf 8634085127377715462188) (lf 11476983971) (lf 11476983971)) (node (lf 8412634141899923931268) (lf 1130500274902138922) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876195) (lf 828759099599880230) (lf 1876195) (lf 1876195)) (lf 3342663))) (node (node (node (lf 4630683653) (lf 112160655638556) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 123158187999296) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 7305658325498614562824) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 999907975236288582) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 1736788) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 123159664394326) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 855760899175350284) (lf 65427317907527) (lf 65427317907527)) (lf 16712130777)) (node (node (lf 51129505521691) (lf 8265096193911231774748) (lf 51129505521691) (lf 51129505521691)) (node (lf 1441187618913386528) (lf 1130534358286712852) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 761885) (lf 972859988790345750) (lf 761885) (lf 761885)) (lf 3326231)) (node (node (lf 1324087980348203042) (lf 7822284278442500816950) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1646665) (lf 138001461477438) (lf 1646665) (lf 1646665)) (node (lf 1876195) (lf 828759099868315690) (lf 1876195) (lf 1876195)) (lf 3424597))) (node (node (node (lf 9664798852) (lf 125355869110316) (lf 9664798852) (lf 9664798852)) (node (lf 132503030849709) (lf 9150539933640156676168) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 972878683709308936) (lf 53331750395977) (lf 53331750395977)) (lf 16040943791)) (node (node (lf 14161240211) (lf 131957099724906) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 16845283360) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976533143) (lf 972854491232206860) (lf 122609976533143) (lf 122609976533143)) (lf 2105565)) (node (node (lf 120956816408716) (lf 100067101294636) (lf 120956816408716) (lf 120956816408716)) (node (lf 13356277955) (lf 1130496975293464602) (lf 13356277955) (lf 13356277955)) (node (lf 6510338127) (lf 101166210138144) (lf 6510338127) (lf 6510338127)) (lf 3326247)) (node (node (lf 129204361732267) (lf 128655075131446) (lf 129204361732267) (lf 129204361732267)) (node (lf 13490512009) (lf 138001863278660) (lf 13490512009) (lf 13490512009)) (node (lf 16040648871) (lf 8191210149419573297200) (lf 16040648871) (lf 16040648871)) (lf 3375457))) (node (node (node (lf 95118293049477) (lf 136351925076026) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466531) (lf 8412670172889455689804) (lf 1466531) (lf 1466531)) (node (lf 14295916739) (lf 972852292208951304) (lf 14295916739) (lf 14295916739)) (lf 811091)) (node (node (lf 1252030385236402194) (lf 7084369465202851627036) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4362575917) (lf 1130514566271811592) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769429) (lf 7969741118750436147220) (lf 66526963769429) (lf 66526963769429)) (lf 3260675)) (node (node (lf 14966579355) (lf 8265042159511796252716) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 138001997414432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332555735073) (lf 122058139484192) (lf 53332555735073) (lf 53332555735073)) (lf 3277119)) (node (node (lf 11068532859376786292748) (lf 112162668904506) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 113263389532354) (lf 5460866824533992112136) (lf 113263389532354) (lf 113263389532354)) (node (lf 61030076801067) (lf 972885284000301124) (lf 61030076801067) (lf 61030076801067)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 4228243495) (lf 112163071557696) (lf 4228243495) (lf 4228243495)) (node (lf 130305886871693) (lf 693629111553441800) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584194605) (lf 999903577189777470) (lf 7584194605) (lf 7584194605))) (node (node (lf 113261375897744) (lf 123158993305676) (lf 113261375897744) (lf 113261375897744)) (node (lf 101717107957911) (lf 9150548947436481200212) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311307415701) (lf 7231799293808627335180) (lf 119311307415701) (lf 119311307415701)) (lf 7986667575)) (node (node (lf 102815008792731) (lf 7527172387765978988572) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 1130534357749841932) (lf 105015911309471) (lf 105015911309471)) (node (lf 1117015867454570696) (lf 828753600967917590) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3260687)) (node (node (lf 15235113123) (lf 8855464070661142249516) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 1130512369530224682) (lf 1630279) (lf 1630279)) (node (lf 1925347) (lf 891813892429758502) (lf 1925347) (lf 1925347)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 125354795368476) (lf 13221568645) (lf 13221568645)) (node (lf 4362477615) (lf 8855491103254022799424) (lf 4362477615) (lf 4362477615)) (node (lf 7449731147) (lf 828755799051681800) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929871) (lf 999917870841004112) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 125359358771296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 972854491231813644) (lf 119311441748167) (lf 119311441748167)) (lf 16711884985)) (node (node (lf 33537319477269) (lf 117658213859356) (lf 33537319477269) (lf 33537319477269)) (node (lf 141300197695665) (lf 1130496975025029142) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820749) (lf 891797393312579610) (lf 6241820749) (lf 6241820749)) (lf 3277083)) (node (node (lf 3288653833) (lf 8265042165009354391606) (lf 3288653833) (lf 3288653833)) (node (lf 48933703852103) (lf 16845832272) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958115) (lf 1071957877793341482) (lf 1958115) (lf 1958115)) (lf 3178841))) (node (node (node (lf 109960827576452) (lf 109963377180726) (lf 109960827576452) (lf 109960827576452)) (node (lf 132503030833297) (lf 117661166649416) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843385361) (lf 7305766411889671651336) (lf 62127843385361) (lf 62127843385361)) (lf 62129856716849)) (node (node (lf 10182981046450943836164) (lf 6862963500321660567580) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11584825526706189451290) (lf 1130480481410842632) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9076798002144061571222) (lf 7010456383720266088468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249018081)) (node (node (lf 2214846491) (lf 8412553061706957799468) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1130511268944838682) (lf 13624729795) (lf 13624729795)) (node (lf 123710025162959) (lf 1071947978161569824) (lf 123710025162959) (lf 123710025162959)) (lf 3260715)) (node (node (lf 129205167055019) (lf 7822284280641524072506) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564270217) (lf 1130514570432561222) (lf 14564270217) (lf 14564270217)) (node (lf 1876169) (lf 891809488611885104) (lf 1876169) (lf 1876169)) (lf 3490145))) (node (node (node (lf 774704907479523460) (lf 123158187999296) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282388627) (lf 116561923440716) (lf 12282388627) (lf 12282388627)) (node (lf 963886882651390098) (lf 5534689831825006821388) (lf 963886882651390098) (lf 963886882651390098)) (lf 2023651)) (node (node (lf 10256777044239291965458) (lf 7084387479601361141788) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1564735) (lf 1130534357481406472) (lf 1564735) (lf 1564735)) (node (lf 12691900407449987498056) (lf 999900282278887444) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3482023)) (node (node (lf 999903581552459926) (lf 9150485875051465343020) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289283) (lf 138004682096672) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944727638820388896) (lf 891820483057057824) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3440961)) (node (node (lf 97318390292621) (lf 8265105217603160948794) (lf 97318390292621) (lf 97318390292621)) (node (lf 128656686538946) (lf 7305541231908302716936) (lf 128656686538946) (lf 128656686538946)) (node (lf 13355938164705535475754) (lf 972886383511928902) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 8634031095177303195712) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 882780298318970888) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175177963) (lf 8191246189211708604484) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473613) (lf 136353133035596) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 8634103163766457532500) (lf 101717107859607) (lf 101717107859607)) (node (lf 972894631594852500) (lf 8191029985643268849676) (lf 972894631594852500) (lf 972894631594852500)) (lf 2023639)) (node (node (lf 86871888846994) (lf 109961632350236) (lf 86871888846994) (lf 86871888846994)) (node (lf 864796144299262110) (lf 1130494775867523092) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6375956507) (lf 972878684648833046) (lf 6375956507) (lf 6375956507)) (lf 3195157)) (node (node (lf 1417349) (lf 128654404042796) (lf 1417349) (lf 1417349)) (node (lf 1468220762757857351) (lf 1130534359763107882) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15772442787) (lf 999900283486847014) (lf 15772442787) (lf 15772442787)) (lf 3178833))) (node (node (node (lf 1220741) (lf 1277980) (lf 1220741) (lf 1220741)) (node (lf 3288702993) (lf 136352327729216) (lf 3288702993) (lf 3288702993)) (node (lf 13893198023) (lf 7305703361494888349704) (lf 13893198023) (lf 13893198023)) (lf 1648379043718479918)) (node (node (lf 10134659219) (lf 128657893703776) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 8855491123045232099428) (lf 16711622839) (lf 16711622839)) (node (lf 122610110881943) (lf 792710505600253964) (lf 122610110881943) (lf 122610110881943)) (lf 893021)) (node (node (lf 85837127663781805736280084) (lf 125354795368476) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750441922736) (lf 1130511268676403222) (lf 140750441922736) (lf 140750441922736)) (node (lf 15101305037) (lf 828753601236353050) (lf 15101305037) (lf 15101305037)) (lf 3211553)) (node (node (lf 58827026571307) (lf 8412670160794827784246) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535120437257) (lf 1130511271360757822) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958087) (lf 855785096081817648) (lf 1958087) (lf 1958087)) (lf 3359067))) (node (node (node (lf 9887652997286160605188) (lf 105565599039546) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1080961229026328720) (lf 125357748158536) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461298487312) (lf 7453367386077380771848) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16175194349)) (node (node (lf 117108525670547) (lf 7822194192156302082076) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816351084699) (lf 137997836353544) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 7969687075554907602964) (lf 1777753) (lf 1777753)) (lf 17248821441)) (node (node (lf 2080595991) (lf 7527136367765052981292) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1130525562596212762) (lf 15235375299) (lf 15235375299)) (node (lf 123160269340830) (lf 891809487940616224) (lf 123160269340830) (lf 123160269340830)) (lf 3457325)) (node (node (lf 1053944579064430763) (lf 8633941019886220738618) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 58829040083011) (lf 1130534361642156102) (lf 58829040083011) (lf 58829040083011)) (node (lf 16712081637) (lf 882809992917844030) (lf 16712081637) (lf 16712081637)) (lf 3424613))) (node (node (node (lf 918828892453707908) (lf 1572928) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416606357) (lf 123158993305676) (lf 12416606357) (lf 12416606357)) (node (lf 102762974726248130400632900) (lf 6272559594774731063308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056403)) (node (node (lf 118209782210711) (lf 8412553052910864777244) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356211759) (lf 1130488178260787212) (lf 35738356211759) (lf 35738356211759)) (node (lf 136903762043093) (lf 891794095449096212) (lf 136903762043093) (lf 136903762043093)) (lf 3227913)) (node (node (lf 87046201075363972919820304) (lf 8412634126500250615852) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112713432342661) (lf 138001058676774) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709958095064) (lf 972886377069330464) (lf 123709958095064) (lf 123709958095064)) (lf 3195205)) (node (node (lf 15906250925) (lf 128655343566906) (lf 15906250925) (lf 15906250925)) (node (lf 42336231399437) (lf 5682263782215928414216) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 118759604551760) (lf 131407411765419) (lf 131407411765419)) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 3288719403) (lf 9150485886046581620800) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939109294114947140) (lf 7969660047360073564168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1071978769453793374) (lf 1941613) (lf 1941613))) (node (node (lf 1216014783430770704) (lf 125357748158536) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 34638307680295) (lf 8855491109851092566092) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530437) (lf 7305577262904345001996) (lf 119311307530437) (lf 119311307530437)) (lf 1126035161941164210)) (node (node (lf 963870386419851410) (lf 7527136358968959959068) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11732412989545260630046) (lf 1130500272888872972) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904298930389) (lf 8191327227616722354196) (lf 136904298930389) (lf 136904298930389)) (lf 3244301)) (node (node (lf 1400995) (lf 8855392013067104190508) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 137999850012710) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 1071975465952673824) (lf 1859683) (lf 1859683)) (lf 3227975))) (node (node (node (lf 4630585349) (lf 102265050841116) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 117660629778496) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 1071931485487104008) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 8191264204709729747014) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 128657088397396) (lf 3288604689) (lf 3288604689)) (node (lf 100617327796375) (lf 131955623329876) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775720983) (lf 693631313797922828) (lf 52232775720983) (lf 52232775720983)) (lf 206716307161204)) (node (node (lf 18143888236565) (lf 8855355975473992138780) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 1130514567077117972) (lf 35738356162593) (lf 35738356162593)) (node (lf 794717) (lf 891795194960723990) (lf 794717) (lf 794717)) (lf 3227927)) (node (node (lf 1368103) (lf 8633913996089433210934) (lf 1368103) (lf 1368103)) (node (lf 14430036163) (lf 138000521101360) (lf 14430036163) (lf 14430036163)) (node (lf 1603345245797105732) (lf 891803991053746214) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3342673))) (node (node (node (lf 4899086345) (lf 116559775957036) (lf 4899086345) (lf 4899086345)) (node (lf 7583703057) (lf 7896161336625625464904) (lf 7583703057) (lf 7583703057)) (node (lf 16040845519) (lf 891813890416492552) (lf 16040845519) (lf 16040845519)) (lf 16175194319)) (node (node (lf 12013723795) (lf 131956697071716) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399003) (lf 131957099724906) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976631447) (lf 999900281742016524) (lf 122609976631447) (lf 122609976631447)) (lf 2056429)) (node (node (lf 121506572181645) (lf 6863008545114027376684) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033746499) (lf 1130534358420930582) (lf 5033746499) (lf 5033746499)) (node (lf 1008927826794610844) (lf 999900282681540634) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3227943)) (node (node (lf 10994736881380318609451) (lf 8412724203990356328502) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 110514274869385) (lf 1130525565012131902) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040878279) (lf 972878686393663536) (lf 16040878279) (lf 16040878279)) (lf 3277151))) (node (node (node (lf 95118293082253) (lf 125356808634426) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959873587) (lf 136352864600136) (lf 3959873587) (lf 3959873587)) (node (lf 696403) (lf 7969885227341442498568) (lf 696403) (lf 696403)) (lf 1153054011731837104)) (node (node (lf 14295408773) (lf 9150359765465805717532) (lf 14295408773) (lf 14295408773)) (node (lf 4362575931) (lf 1130507969201946632) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769431) (lf 81369229426708) (lf 66526963769431) (lf 66526963769431)) (lf 3219847)) (node (node (lf 6375858207) (lf 8855301941074556616748) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 138000520839200) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018385) (lf 111063023042592) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 26941055131661) (lf 7822338323837052616762) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813212455107) (lf 138003608223824) (lf 113813212455107) (lf 113813212455107)) (node (lf 1925227) (lf 891820490707484740) (lf 1925227) (lf 1925227)) (lf 3457387)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 3154468903) (lf 8265060184905422045248) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849541) (lf 7305586267904576503816) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315742765) (lf 891817185193279550) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433759) (lf 1638472) (lf 1433759) (lf 1433759)) (node (lf 65425170161687) (lf 136353133035596) (lf 65425170161687) (lf 65425170161687)) (node (lf 117112149942421) (lf 8191020978444014092300) (lf 117112149942421) (lf 117112149942421)) (lf 2023543)) (node (node (lf 3959676955) (lf 8412580074508629049372) (lf 3959676955) (lf 3959676955)) (node (lf 106115691372719) (lf 1130514566540247052) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008925627905638600) (lf 891795194289324054) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3162383)) (node (node (lf 12013854883) (lf 8855446056262632734764) (lf 12013854883) (lf 12013854883)) (node (lf 8412670170696942895236) (lf 138001058709546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772459235) (lf 8781442903887011250214) (lf 15772459235) (lf 15772459235)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 116558702215196) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651750) (lf 8634103152771341254720) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449747535) (lf 747672310303211528) (lf 7449747535) (lf 7449747535)) (node (lf 15906480301) (lf 8191327255104513048646) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 123159664394326) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 125358687682646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 882782497342226444) (lf 52232641372183) (lf 52232641372183)) (lf 16712130745)) (node (node (lf 15944730714125) (lf 8634031075386093895708) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1130488178931875862) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321749) (lf 101165404782618) (lf 6510321749) (lf 6510321749)) (lf 3162395)) (node (node (lf 12282290339) (lf 8412580088802280210486) (lf 12282290339) (lf 12282290339)) (node (lf 44535120453701) (lf 138001998348358) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789637) (lf 891813892698193962) (lf 15369789637) (lf 15369789637)) (lf 3473749))) (node (node (node (lf 109960827576452) (lf 131952938975276) (lf 109960827576452) (lf 109960827576452)) (node (lf 132504104607919) (lf 116561655005256) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418185) (lf 999900281473581064) (lf 62127843418185) (lf 62127843418185)) (lf 1080995317913600174)) (node (node (lf 7748434236364146507923) (lf 1917034) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 138000118751274) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804653068439) (lf 8781623033578455236620) (lf 135804653068439) (lf 135804653068439)) (lf 1941725)) (node (node (lf 990878240020267148) (lf 7084387488397454164012) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 1130500273828397082) (lf 13624713411) (lf 13624713411)) (node (lf 6510338079) (lf 891803990382395424) (lf 6510338079) (lf 6510338079)) (lf 3457321)) (node (node (lf 102815948431523) (lf 131953610063926) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270277) (lf 1130522266879852612) (lf 14564270277) (lf 14564270277)) (node (lf 1108016365385072806) (lf 7305793455477668479024) (lf 1108016365385072806) (lf 1108016365385072806)) (lf 3408225))) (node (node (node (lf 112710479093893) (lf 1523770) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466515) (lf 8634031101774372962380) (lf 1466515) (lf 1466515)) (node (lf 14295916691) (lf 999873890375827464) (lf 14295916691) (lf 14295916691)) (lf 811059)) (node (node (lf 1252047977422446610) (lf 7527091322972686172188) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 4362575901) (lf 137997836746760) (lf 4362575901) (lf 4362575901)) (node (lf 66526426865737) (lf 828759098391920660) (lf 66526426865737) (lf 66526426865737)) (lf 3318163)) (node (node (lf 12819095703) (lf 8412616112101741101100) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 138002265882656) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332287299617) (lf 104458973855776) (lf 53332287299617) (lf 53332287299617)) (lf 3309887)) (node (node (lf 90673421238059478307651596) (lf 8412670162993851039802) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053955576194228418) (lf 5682227753418909384712) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030076604459) (lf 999906881764573252) (lf 61030076604459) (lf 61030076604459)) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 7449468967) (lf 7896161332227578953792) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 765686706262507528) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 8191327250706466537534) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 125358016593996) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 117661971955796) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 7453160222693544607756) (lf 121510330671253) (lf 121510330671253)) (lf 2040055)) (node (node (lf 102814874558611) (lf 7822320292945868685340) (lf 102814874558611) (lf 102814874558611)) (node (lf 7084410014100092207262) (lf 1130485979774369812) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1117015867454554312) (lf 7453250300183650320406) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3293455)) (node (node (lf 1417379) (lf 125355869110316) (lf 1417379) (lf 1417379)) (node (lf 47834058006599) (lf 1130514568553513002) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859779) (lf 909828290939273254) (lf 1859779) (lf 1859779)) (lf 3440973))) (node (node (node (lf 10000375941) (lf 128653330300956) (lf 10000375941) (lf 10000375941)) (node (lf 7583703087) (lf 9150639008433912496192) (lf 7583703087) (lf 7583703087)) (node (lf 6375989319) (lf 7969759126551875895304) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929839) (lf 8781650096957661364312) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1543675923) (lf 136353804124246) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 128657893703776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 828753600296828940) (lf 119311441748119) (lf 119311441748119)) (lf 1153058410315055288)) (node (node (lf 51129505521685) (lf 123155772080156) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115624272048) (lf 1130500273559961622) (lf 106115624272048) (lf 106115624272048)) (node (lf 6241820701) (lf 84667764310042) (lf 6241820701) (lf 6241820701)) (lf 3293467)) (node (node (lf 19864616998) (lf 109963377180726) (lf 19864616998) (lf 19864616998)) (node (lf 44535120453641) (lf 138003206307928) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859783) (lf 7453340383171314171946) (lf 1859783) (lf 1859783)) (lf 3227993))) (node (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 9150593976835685220424) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298487368) (lf 855758701360300040) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 1657386792662171728)) (node (node (lf 1243039678052057092) (lf 7084324429206577840156) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015911276715) (lf 1130484879457419272) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076770979996205891734) (lf 7231817312605183361044) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249018049)) (node (node (lf 2214846487) (lf 8633913990591875072044) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 1130512368456482842) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162911) (lf 93463857414176) (lf 123710025162911) (lf 123710025162911)) (lf 3309867)) (node (node (lf 129205167022243) (lf 7896071256936496496698) (lf 129205167022243) (lf 129205167022243)) (node (lf 972888033719779464) (lf 138001997496390) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2040049) (lf 7969903263730184568880) (lf 2040049) (lf 2040049)) (lf 3514795))) (node (node (node (lf 918820095555379332) (lf 125357211287616) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550824099) (lf 8265105227498765598796) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 5682263784414951669772) (lf 1744981) (lf 1744981)) (lf 2023635)) (node (node (lf 100615985488019) (lf 7527109337371195686940) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244535) (lf 666609718516678668) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900407449987481672) (lf 7969849205141493235732) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3514795)) (node (node (lf 53330676293661) (lf 109962706092076) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 1130496976098770982) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212121) (lf 107757508788256) (lf 123710025212121) (lf 123710025212121)) (lf 3522881)) (node (node (lf 11611234445) (lf 117660227125306) (lf 11611234445) (lf 11611234445)) (node (lf 1679437) (lf 7453115184498247565320) (lf 1679437) (lf 1679437)) (node (lf 13355929156955920744490) (lf 111063023091786) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3457393)))) (node (node (node (node (lf 106663500726404) (lf 3539325) (lf 106663500726404) (lf 106663500726404)) (node (lf 12819243183) (lf 8855392024062220468288) (lf 12819243183) (lf 12819243183)) (node (lf 1062962225558880396) (lf 891787497707929608) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726117) (lf 972885277557784644) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957261) (lf 1671244) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 125358553464916) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 828747003226963980) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023607)) (node (node (lf 102265185861787) (lf 7822338307344378200092) (lf 102265185861787) (lf 102265185861787)) (node (lf 864796144030826654) (lf 1130496974890811412) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1558297154291384394) (lf 7305793441184017317910) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3227925)) (node (node (lf 1876141) (lf 131952938975276) (lf 1876141) (lf 1876141)) (node (lf 1468220762757849154) (lf 138001058758704) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1876069) (lf 1071957877524906022) (lf 1876069) (lf 1876069)) (lf 3211601))) (node (node (node (lf 13221666949) (lf 102266124582956) (lf 13221666949) (lf 13221666949)) (node (lf 7583703085) (lf 7822338331533634011208) (lf 7583703085) (lf 7583703085)) (node (lf 14966972619) (lf 792708306576998408) (lf 14966972619) (lf 14966972619)) (lf 1648378493627121710)) (node (node (lf 10403094675) (lf 131956428636256) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 9150639028225121796196) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804250415303) (lf 7969786150348663422988) (lf 135804250415303) (lf 135804250415303)) (lf 892989)) (node (node (lf 85837127663781805736280076) (lf 9150638988642703196188) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 140750441873584) (lf 1130512368188047382) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101304989) (lf 828759098794573850) (lf 15101304989) (lf 15101304989)) (lf 3244321)) (node (node (lf 58827831877675) (lf 116560447045686) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166948361) (lf 1130512370872401982) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958055) (lf 882806693846089776) (lf 1958055) (lf 1958055)) (lf 3391835))) (node (node (node (lf 9887797112474236461060) (lf 109963645616186) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8855301943827497320592) (lf 8855491107652069310536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901350691461298454544) (lf 882780299124572168) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 17248952559)) (node (node (lf 14295408787) (lf 8264916049926136627228) (lf 14295408787) (lf 14295408787)) (node (lf 1126004372998078634) (lf 1130494775062216712) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332287348821) (lf 101165002129428) (lf 53332287348821) (lf 53332287348821)) (lf 1157561459784024256)) (node (node (lf 4228112411) (lf 7822284272944942678060) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1130534358689366042) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269275294) (lf 972874282441244704) (lf 123160269275294) (lf 123160269275294)) (lf 3522861)) (node (node (lf 1053944578930204834) (lf 8855301948771138011194) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7181279307) (lf 138002265931850) (lf 7181279307) (lf 7181279307)) (node (lf 16175112393) (lf 891817192172601406) (lf 16175112393) (lf 16175112393)) (lf 3457381))) (node (node (node (lf 253969) (lf 112163608428616) (lf 253969) (lf 253969)) (node (lf 1466517) (lf 8634103159368411021388) (lf 1466517) (lf 1466517)) (node (lf 102762974726248130400632852) (lf 6493920523659648335884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056371)) (node (node (lf 100066162565266) (lf 8633913981795782049820) (lf 100066162565266) (lf 100066162565266)) (node (lf 35738356211743) (lf 137998104789004) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709622509769) (lf 8191246162823429537812) (lf 123709622509769) (lf 123709622509769)) (lf 3260681)) (node (node (lf 10625756967207516225552) (lf 8633995055385167888428) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377215173) (lf 1130507971215212582) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942040) (lf 111056043720736) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227973)) (node (node (lf 130304007577741) (lf 131953878499386) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140421) (lf 666607513789169672) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224444023324234498250) (lf 122058139484240) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 3288719399) (lf 109964048269376) (lf 3288719399) (lf 3288719399)) (node (lf 100344827939109294114947084) (lf 5682272789415183171592) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194667) (lf 7305793463174249873470) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302673) (lf 128656283091016) (lf 1302673) (lf 1302673)) (node (lf 34638307680279) (lf 9150639015030982262860) (lf 34638307680279) (lf 34638307680279)) (node (lf 119311307530389) (lf 7453151215494289850380) (lf 119311307530389) (lf 119311307530389)) (lf 991349)) (node (node (lf 1269787) (lf 7822284264148849655836) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 138001058463756) (lf 106115691405495) (lf 106115691405495)) (node (lf 136903762026697) (lf 8781623037976501747732) (lf 136903762026697) (lf 136903762026697)) (lf 3260685)) (node (node (lf 1466531) (lf 116559775957036) (lf 1466531) (lf 1466531)) (node (lf 8412670172896167502018) (lf 1130525563401519142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181475939) (lf 828755801064947750) (lf 7181475939) (lf 7181475939)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 105563585773596) (lf 1409392645) (lf 1409392645)) (node (lf 12819226791) (lf 8412724209487914467392) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 828753600028393480) (lf 5436465227) (lf 5436465227)) (node (lf 16175177901) (lf 8781560015069509140550) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 131955623329876) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 136353669906516) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 7969687071156861091852) (lf 48934106488855) (lf 48934106488855)) (lf 1693419988264583256)) (node (node (lf 18143888236557) (lf 112160655638556) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187619047702576) (lf 137998642053140) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 761941) (lf 7969885235038023893014) (lf 761941) (lf 761941)) (lf 3277079)) (node (node (lf 3691307043) (lf 102266795671606) (lf 3691307043) (lf 3691307043)) (node (lf 14430101703) (lf 1130525564072607792) (lf 14430101703) (lf 14430101703)) (node (lf 1603345246266892356) (lf 972868784883367974) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3375445))) (node (node (node (lf 1188989885118226436) (lf 117659287601196) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 91882494649641645491191824) (lf 8265096218100487585864) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1071978770998051014) (lf 909828288926007304) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16175194287)) (node (node (lf 14161207443) (lf 136354743648356) (lf 14161207443) (lf 14161207443)) (node (lf 33539064422427) (lf 136355146301546) (lf 33539064422427) (lf 33539064422427)) (node (lf 118211661586583) (lf 8191210129628363997196) (lf 118211661586583) (lf 118211661586583)) (lf 2056413)) (node (node (lf 86321998758028) (lf 7084369473998944649260) (lf 86321998758028) (lf 86321998758028)) (node (lf 5570617411) (lf 137999044313114) (lf 5570617411) (lf 5570617411)) (node (lf 1826911) (lf 8191327230915257237530) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 10994736881380318601250) (lf 123157516910646) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14564270279) (lf 1130534361105285182) (lf 14564270279) (lf 14564270279)) (node (lf 15235342503) (lf 999900284157935664) (lf 15235342503) (lf 15235342503)) (lf 3318163))) (node (node (node (lf 112710479126669) (lf 128655343566906) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499315) (lf 7896161338824648720460) (lf 1499315) (lf 1499315)) (node (lf 712787) (lf 8191246156226359771144) (lf 712787) (lf 712787)) (lf 974947)) (node (node (lf 954848892909928580) (lf 94568469331996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124077) (lf 1130511267736879112) (lf 4094124077) (lf 4094124077)) (node (lf 66526426882121) (lf 972858889278324756) (lf 66526426882121) (lf 66526426882121)) (lf 3227907)) (node (node (lf 10671579287) (lf 105564659515436) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 16845832224) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 12348686368) (lf 53332690018337) (lf 53332690018337)) (lf 3309885)) (node (node (lf 33538124898317) (lf 8412634134196832010298) (lf 33538124898317) (lf 33538124898317)) (node (lf 129206509478091) (lf 138004682096720) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030211084331) (lf 909834889216999492) (lf 61030211084331) (lf 61030211084331)) (lf 3162479)))) (node (node (node (node (lf 1161964990027153412) (lf 3219847) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 4228243499) (lf 8412634137495366893632) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 675614716265152520) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 7969885257028256448574) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695903) (lf 116561923440716) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 8265105231896812109908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510599237829) (lf 8781316788803793485836) (lf 121510599237829) (lf 121510599237829)) (lf 8121147479)) (node (node (lf 3959644179) (lf 8633941003393546321948) (lf 3959644179) (lf 3959644179)) (node (lf 106115691372703) (lf 137998105182220) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117015867454570708) (lf 972859988789952534) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211535)) (node (node (lf 15235080355) (lf 123156845821996) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 1130507971483648042) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 855785095410728998) (lf 15369789635) (lf 15369789635)) (lf 3293515))) (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 8855464081656258527296) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 7969741112153366380552) (lf 5302214727) (lf 5302214727)) (node (lf 8855504637150434525356) (lf 999910174259544138) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11879456905) (lf 125358687682646) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 131955757547606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 891789696731185164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018073)) (node (node (lf 33537051025421) (lf 8855392004271011168284) (lf 33537051025421) (lf 33537051025421)) (node (lf 141300197744825) (lf 137998775877654) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321741) (lf 855768595756744730) (lf 6510321741) (lf 6510321741)) (lf 3195163)) (node (node (lf 12282355879) (lf 105565330604086) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964805) (lf 138002266783818) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 101166478917674) (lf 1941733) (lf 1941733)) (lf 3490133))) (node (node (node (lf 109960827576452) (lf 136350985551916) (lf 109960827576452) (lf 109960827576452)) (node (lf 106114751766673) (lf 8265105225299742343240) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192781) (lf 1071957875511640072) (lf 62128917192781) (lf 62128917192781)) (lf 1974385)) (node (node (lf 1220629) (lf 1966192) (lf 1220629) (lf 1220629)) (node (lf 11584834534455804051498) (lf 138002266234954) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9076798002144061571270) (lf 8191029990041315360788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140754267504860)) (node (node (lf 120956816359564) (lf 7527109346167288709164) (lf 120956816359564) (lf 120956816359564)) (node (lf 14161584323) (lf 138001058578458) (lf 14161584323) (lf 14161584323)) (node (lf 53332690001951) (lf 909818389160312864) (lf 53332690001951) (lf 53332690001951)) (lf 3162411)) (node (node (lf 129204227498147) (lf 136351656640566) (lf 129204227498147) (lf 129204227498147)) (node (lf 119310502109321) (lf 1130525565414785092) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974501) (lf 882802289357127728) (lf 1974501) (lf 1974501)) (lf 3440993))) (node (node (node (lf 112711552835717) (lf 109964048269376) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 8855392030659290234956) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 8191327221019652587528) (lf 14430134467) (lf 14430134467)) (lf 13651122103079349665842)) (node (node (lf 1252047979033059346) (lf 8412535038512355262492) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4094009373) (lf 1130522262853320712) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769417) (lf 7969786154746709934100) (lf 66526963769417) (lf 66526963769417)) (lf 3350935)) (node (node (lf 14966579351) (lf 8633977040986658373676) (lf 14966579351) (lf 14966579351)) (node (lf 112713432342723) (lf 16844980256) (lf 112713432342723) (lf 112713432342723)) (node (lf 12986944728738600517712) (lf 972881979022753824) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3350935)) (node (node (lf 11068532865974057410572) (lf 8634031091878768312378) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 128656686547147) (lf 630578716770140168) (lf 128656686547147) (lf 128656686547147)) (node (lf 58830516477995) (lf 909835988728627270) (lf 58830516477995) (lf 58830516477995)) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 8265096213702441074752) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 792708304429383688) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 891820483728162884) (lf 7315693613) (lf 7315693613))) (node (node (lf 1140957193) (lf 128656551526476) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 9150593983432754987092) (lf 105015777091735) (lf 105015777091735)) (node (lf 990910679573217476) (lf 675616915288408076) (lf 990910679573217476) (lf 990910679573217476)) (lf 16712130775)) (node (node (lf 102815008776339) (lf 8633977032190565351452) (lf 102815008776339) (lf 102815008776339)) (node (lf 864796144299327662) (lf 1130488178797658132) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6376103963) (lf 828759098526138390) (lf 6376103963) (lf 6376103963)) (lf 3326223)) (node (node (lf 15369347235) (lf 8855491092258906521644) (lf 15369347235) (lf 15369347235)) (node (lf 12027664488512367419458) (lf 138000118448170) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1859747) (lf 101166210482214) (lf 1859747) (lf 1859747)) (lf 3457357))) (node (node (node (lf 1155205) (lf 131951865233436) (lf 1155205) (lf 1155205)) (node (lf 62126769446959) (lf 128655746220096) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 828759097586614280) (lf 7449731143) (lf 7449731143)) (lf 13503521126143666798638)) (node (node (lf 1812111379) (lf 1753174) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 131956428636256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 7969741114352389636108) (lf 122610110881991) (lf 122610110881991)) (lf 2056427)) (node (node (lf 33537319477261) (lf 8634103132980131954716) (lf 33537319477261) (lf 33537319477261)) (node (lf 1153027620231119024) (lf 138001058545686) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241755165) (lf 972862187813208090) (lf 6241755165) (lf 6241755165)) (lf 3391773)) (node (node (lf 19864616968) (lf 7822338321638029361206) (lf 19864616968) (lf 19864616968)) (node (lf 48933166964745) (lf 138003608961118) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859751) (lf 8191210146121038413866) (lf 1859751) (lf 1859751)) (lf 3277145))) (node (node (node (lf 24740152582149) (lf 125356540198966) (lf 24740152582149) (lf 24740152582149)) (node (lf 864788446912544912) (lf 123158724870216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553310987325458780586000) (lf 7969849198544423469064) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1657386792662171696)) (node (node (lf 1243039678521843716) (lf 7379472334386467536924) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 105015911276699) (lf 1130485978969063432) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002144061472918) (lf 7305604288900155785236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248952545)) (node (node (lf 4228128799) (lf 102266124582956) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1130514567479771162) (lf 15235342531) (lf 15235342531)) (node (lf 123160269340878) (lf 101166881308704) (lf 123160269340878) (lf 123160269340878)) (lf 3326251)) (node (node (lf 837765199746654370) (lf 8265006138411358617658) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1663051) (lf 1130522267014070342) (lf 1663051) (lf 1663051)) (node (lf 1974473) (lf 972874282441506864) (lf 1974473) (lf 1974473)) (lf 3375461))) (node (node (node (lf 918828891648401540) (lf 128655746220096) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550824083) (lf 117661435084876) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 666609712812425228) (lf 51133264076869) (lf 51133264076869)) (lf 2023603)) (node (node (lf 118208171532435) (lf 7822257242551085383708) (lf 118208171532435) (lf 118208171532435)) (node (lf 35738356244527) (lf 1130484879725854732) (lf 35738356244527) (lf 35738356244527)) (node (lf 123709622509781) (lf 7305793440084505690132) (lf 123709622509781) (lf 123709622509781)) (lf 3178761)) (node (node (lf 10625612834976808796176) (lf 7822338316140471222316) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747322053) (lf 1130500274633703462) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490649) (lf 972885277557686304) (lf 141302345490649) (lf 141302345490649)) (lf 3547567)) (node (node (lf 15906218155) (lf 123157785346106) (lf 15906218155) (lf 15906218155)) (node (lf 44535388921925) (lf 630578719991365640) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962059) (lf 999910180299456586) (lf 131407411962059) (lf 131407411962059)) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 16040468655) (lf 9150539929242110165056) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097464460) (lf 909801896485847048) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726093) (lf 999906875724660804) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731785) (lf 117661971955796) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669463) (lf 8855491114249139077204) (lf 135802102669463) (lf 135802102669463)) (node (lf 990910679573102740) (lf 7010456379322219577356) (lf 990910679573102740) (lf 990910679573102740)) (lf 16577650871)) (node (node (lf 102265051635858) (lf 8265060165114212745244) (lf 102265051635858) (lf 102265051635858)) (node (lf 860289795624386718) (lf 1130500273425743892) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1558297154291384346) (lf 7453367393773962166294) (lf 1558297154291384346) (lf 1558297154291384346)) (lf 3277077)) (node (node (lf 15369347205) (lf 136350985551916) (lf 15369347205) (lf 15369347205)) (node (lf 118210990497987) (lf 1130507971886301232) (lf 118210990497987) (lf 118210990497987)) (node (lf 59930162520133) (lf 7305793449980110340134) (lf 59930162520133) (lf 59930162520133)) (lf 3244369))) (node (node (node (lf 1613957) (lf 105564659515436) (lf 1613957) (lf 1613957)) (node (lf 62126769446957) (lf 8265060189303468556360) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 7969786148149640167432) (lf 16040714443) (lf 16040714443)) (lf 16175194347)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 128658162139236) (lf 16711688377) (lf 16711688377)) (node (lf 119311441649815) (lf 882806691430170636) (lf 119311441649815) (lf 119311441649815)) (lf 761917)) (node (node (lf 85837127663780156267462668) (lf 128653330300956) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 1130514567211335702) (lf 1597507) (lf 1597507)) (node (lf 14832804045) (lf 7969786158045244817434) (lf 14832804045) (lf 14832804045)) (lf 3277089)) (node (node (lf 58827831894059) (lf 8265105215404137693238) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933703852041) (lf 1130514569895690302) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023623) (lf 891813893100847152) (lf 2023623) (lf 2023623)) (lf 3440987))) (node (node (node (lf 9887797121270329483268) (lf 112162668904506) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080969475564880016) (lf 9150639012831959007304) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 101553901350691461164236816) (lf 7969876220142187741192) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16175194289)) (node (node (lf 10537312389) (lf 8412490002516081475612) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078618) (lf 1130496974085505032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 48934106603593) (lf 855765297221861396) (lf 48934106603593) (lf 48934106603593)) (lf 3162371)) (node (node (lf 6375596059) (lf 8265006130714777223212) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 137999849668640) (lf 1613893) (lf 1613893)) (node (lf 1008928926440472734) (lf 104465953177632) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3309873)) (node (node (lf 1053944579064422562) (lf 105565599039546) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7181295691) (lf 1130525565817438282) (lf 7181295691) (lf 7181295691)) (node (lf 16711983305) (lf 104465953325118) (lf 16711983305) (lf 16711983305)) (lf 3506533))) (node (node (node (lf 385041) (lf 116561655005256) (lf 385041) (lf 385041)) (node (lf 1515669) (lf 8855464088253328293964) (lf 1515669) (lf 1515669)) (node (lf 102762974726246480931749908) (lf 828743704692031500) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1859795)) (node (node (lf 117658348609682) (lf 9150422815860589019164) (lf 117658348609682) (lf 117658348609682)) (node (lf 96111964126363120197550110) (lf 1130494775330652172) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136904298930391) (lf 909808493958610964) (lf 136904298930391) (lf 136904298930391)) (lf 3326217)) (node (node (lf 1335331) (lf 8855355984270085161004) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 1130511269750145062) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589668572) (lf 118753162035232) (lf 140752589668572) (lf 140752589668572)) (lf 3342661)) (node (node (lf 15906218125) (lf 136351925076026) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162629) (lf 7231790284410349322248) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234498218) (lf 130854232637520) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3375481))))) (node (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 4228259887) (lf 7822338327135587500096) (lf 4228259887) (lf 4228259887)) (node (lf 100344827939107644646129676) (lf 675614713043927048) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742821) (lf 882809985938522174) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433745) (lf 131954818023496) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 128656551526476) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330785989) (lf 666609716033650700) (lf 121510330785989) (lf 121510330785989)) (lf 958565)) (node (node (lf 1946378259) (lf 7896071240443822080028) (lf 1946378259) (lf 1946378259)) (node (lf 106115691405487) (lf 1130507969470382092) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930377) (lf 8191048005539336503318) (lf 136904298930377) (lf 136904298930377)) (lf 3293453)) (node (node (lf 1859747) (lf 117659287601196) (lf 1859747) (lf 1859747)) (node (lf 7822338331541218279556) (lf 1130534359494672422) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778806339) (lf 7453250308979743342630) (lf 6778806339) (lf 6778806339)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 109961632350236) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 9150593972437638709312) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 7231871349203642138632) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 972886377069412422) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 136353669906516) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 9150593984532266614870) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 101164465258508) (lf 47834326425623) (lf 47834326425623)) (lf 206716307144792)) (node (node (lf 33537319477275) (lf 7896161312436369653788) (lf 33537319477275) (lf 33537319477275)) (node (lf 1441187619047702560) (lf 1130525562193559572) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 761933) (lf 909809593470238742) (lf 761933) (lf 761933)) (lf 3293463)) (node (node (lf 3691372583) (lf 7527136373262611120182) (lf 3691372583) (lf 3691372583)) (node (lf 963883583378350274) (lf 1130534360165761072) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 15369789637) (lf 8191327237512327004198) (lf 15369789637) (lf 15369789637)) (lf 3391829))) (node (node (node (lf 110510650499205) (lf 123156845821996) (lf 110510650499205) (lf 110510650499205)) (node (lf 106114751783085) (lf 8412670170690432434248) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192783) (lf 101164197216264) (lf 62128917192783) (lf 62128917192783)) (lf 16040943823)) (node (node (lf 12013756563) (lf 1867876) (lf 12013756563) (lf 12013756563)) (node (lf 34638576115739) (lf 136355548954736) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804653068487) (lf 8191264172823892541452) (lf 135804653068487) (lf 135804653068487)) (lf 2105581)) (node (node (lf 120956816408724) (lf 8264961094718503436332) (lf 120956816408724) (lf 120956816408724)) (node (lf 6644359235) (lf 1130494776270176282) (lf 6644359235) (lf 6644359235)) (node (lf 6510338135) (lf 765703198936973344) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (node (lf 119310502125705) (lf 1130512371275055172) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847495) (lf 1071957878195994672) (lf 16577847495) (lf 16577847495)) (lf 3342687))) (node (node (node (lf 112711552868493) (lf 131953878499386) (lf 112711552868493) (lf 112711552868493)) (node (lf 1532083) (lf 8265096220299510841420) (lf 1532083) (lf 1532083)) (node (lf 14430150867) (lf 909801896888844296) (lf 14430150867) (lf 14430150867)) (lf 974931)) (node (node (lf 1237015) (lf 6863008536317934354460) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 1130512367248523272) (lf 4094124061) (lf 4094124061)) (node (lf 53332287332425) (lf 828753600833699860) (lf 53332287332425) (lf 53332287332425)) (lf 3252619)) (node (node (lf 12819095707) (lf 7527172396562072010796) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 138001460477984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332689952801) (lf 118759604551712) (lf 53332689952801) (lf 53332689952801)) (lf 3244351)) (node (node (lf 11068532865974057410602) (lf 8855355991966666555450) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 129206375243971) (lf 1130534363252768862) (lf 129206375243971) (lf 129206375243971)) (node (lf 59930564976683) (lf 107764488208452) (lf 59930564976683) (lf 59930564976683)) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 7449468971) (lf 8633995066380284166208) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849485) (lf 7969669054559328321544) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194637) (lf 972881979022901310) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695919) (lf 117661435084876) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 8634040113371674230868) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510599237781) (lf 828744804203675660) (lf 121510599237781) (lf 121510599237781)) (lf 8121147447)) (node (node (lf 10404224882845128286226) (lf 105563585773596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015911309487) (lf 1130525561656688652) (lf 105015911309487) (lf 105015911309487)) (node (lf 1117012018962530504) (lf 999881586956828694) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3244303)) (node (node (lf 12013887651) (lf 8634103141776224976940) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167501956) (lf 1130511270018580522) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369789603) (lf 882806693175001126) (lf 15369789603) (lf 15369789603)) (lf 3375437))) (node (node (node (lf 1122437) (lf 123155772080156) (lf 1122437) (lf 1122437)) (node (lf 35737416622125) (lf 125357211287616) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989323) (lf 6494019600652427411464) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 8191327257303536304202) (lf 1957999) (lf 1957999))) (node (node (lf 96766755176584) (lf 128657222615126) (lf 96766755176584) (lf 96766755176584)) (node (lf 9076653869361651925142) (lf 136353804124246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110882003) (lf 76971182915596) (lf 122610110882003) (lf 122610110882003)) (lf 17249018041)) (node (node (lf 18143888187405) (lf 116558702215196) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744817) (lf 1130494776001740822) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321693) (lf 882790193923620890) (lf 6510321693) (lf 6510321693)) (lf 3244315)) (node (node (lf 100067236438178) (lf 7896107283534492270646) (lf 100067236438178) (lf 100067236438178)) (node (lf 40136939708425) (lf 12348989520) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876165) (lf 999900283755282474) (lf 1876165) (lf 1876165)) (lf 3359063))) (node (node (node (lf 13422895236) (lf 1409068) (lf 13422895236) (lf 13422895236)) (node (lf 132504104607917) (lf 9150548940839411433544) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 7231979435594699227144) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946257)) (node (node (lf 1243008891726479364) (lf 2031736) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11584834534455804051482) (lf 138004682154094) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8191327264458147414166) (lf 828747003763834900) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249018097)) (node (node (lf 1302559) (lf 7822257251347178405932) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 1130507970409906202) (lf 15235326147) (lf 15235326147)) (node (lf 12913153249393488019486) (lf 91264834125856) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195179)) (node (node (lf 129205167038635) (lf 7527136375461634375738) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490495625) (lf 1130534361507938372) (lf 13490495625) (lf 13490495625)) (node (lf 2040037) (lf 7969876242132420296752) (lf 2040037) (lf 2040037)) (lf 3473761))) (node (node (node (lf 112711552966797) (lf 116561118134336) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 9150539935839179931724) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 8781623031379431981064) (lf 14430134419) (lf 14430134419)) (lf 2056439)) (node (node (lf 1252047979033116695) (lf 100066027552796) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11658630518499585654812) (lf 1130525561388253192) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 12691792317210438565960) (lf 101165002522644) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3449251)) (node (node (lf 14966841503) (lf 8855337969871575646252) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 138003608223776) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944728738600517664) (lf 999903577189629984) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3408193)) (node (node (lf 11879686315) (lf 116560715481146) (lf 11879686315) (lf 11879686315)) (node (lf 128656552321218) (lf 7231754255613330292744) (lf 128656552321218) (lf 128656552321218)) (node (lf 13355938164705535475786) (lf 108863999836230) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 11879702699) (lf 8412670166292385923136) (lf 11879702699) (lf 11879702699)) (node (lf 1062970472097464516) (lf 101164196823048) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315497005) (lf 7969885260326791331908) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 131955086458956) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 123159530176596) (lf 135802505339063) (lf 135802505339063)) (node (lf 990910679573217428) (lf 7969669056758351577100) (lf 990910679573217428) (lf 990910679573217428)) (lf 16712130743)) (node (node (lf 837756402579759250) (lf 9150485866255372320796) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864796144299327646) (lf 137998641659924) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6376022043) (lf 101165136740374) (lf 6376022043) (lf 6376022043)) (lf 3178773)) (node (node (lf 1876131) (lf 9150638997438796218412) (lf 1876131) (lf 1876131)) (node (lf 1468216364308684866) (lf 1130525563669954602) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 15772442819) (lf 972878685722574886) (lf 15772442819) (lf 15772442819)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (node (lf 4362477613) (lf 131954281152576) (lf 4362477613) (lf 4362477613)) (node (lf 7449862223) (lf 7231916385199915925512) (lf 7449862223) (lf 7449862223)) (lf 13503521126143666798638)) (node (node (lf 1812127763) (lf 125359358771296) (lf 1812127763) (lf 1812127763)) (node (lf 12953526455) (lf 136354475212896) (lf 12953526455) (lf 12953526455)) (node (lf 135804653084887) (lf 828759097855049740) (lf 135804653084887) (lf 135804653084887)) (lf 2056379)) (node (node (lf 51129505521677) (lf 9150611967044938924060) (lf 51129505521677) (lf 51129505521677)) (node (lf 140750441922744) (lf 1130507970141470742) (lf 140750441922744) (lf 140750441922744)) (node (lf 15101305045) (lf 999883785980084250) (lf 15101305045) (lf 15101305045)) (lf 3178785)) (node (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 48933703852101) (lf 138004682702958) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023663) (lf 8191327239711350259754) (lf 2023663) (lf 2023663)) (lf 3342681))) (node (node (node (lf 42334217805837) (lf 1490998) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564880044) (lf 8634103157169387765832) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 101553901283135817486237712) (lf 7305793433487435923464) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1657386792527724592)) (node (node (lf 10537312403) (lf 7527046286976412385308) (lf 10537312403) (lf 10537312403)) (node (lf 105015911211163) (lf 1130488177992351752) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798001593970114710) (lf 693635711844433940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248952513)) (node (node (lf 6375612447) (lf 7379562415175108132908) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 137999044706330) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926440472734) (lf 882802288551657504) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391789)) (node (node (lf 1053937981860438178) (lf 8412580091001303466042) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 5167996995) (lf 1130525565549002822) (lf 5167996995) (lf 5167996995)) (node (lf 2040009) (lf 8191327243009885143088) (lf 2040009) (lf 2040009)) (lf 3391845))) (node (node (node (lf 918828892453732493) (lf 136352327729216) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1515699) (lf 8634085144969901506636) (lf 1515699) (lf 1515699)) (node (lf 48933972254741) (lf 6124985642184786214924) (lf 48933972254741) (lf 48933972254741)) (lf 2056419)) (node (node (lf 118209782145171) (lf 7896044218846057807900) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738356244511) (lf 1130485979237498892) (lf 35738356244511) (lf 35738356244511)) (node (lf 119311441764553) (lf 882786896194338836) (lf 119311441764553) (lf 119311441764553)) (lf 3211529)) (node (node (lf 10625756950164884652048) (lf 8265060173910305767468) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840344261) (lf 101166210785318) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942040) (lf 108857020432416) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178821)) (node (node (lf 11879686285) (lf 125356808634426) (lf 11879686285) (lf 11879686285)) (node (lf 44535388921869) (lf 7969624018563054534664) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 1071967774337515594) (lf 131407411962027) (lf 131407411962027)) (lf 3359091)))) (node (node (node (node (lf 872488965) (lf 94568469331996) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 116561118134336) (lf 11745452199) (lf 11745452199)) (node (lf 8707854107422429315212) (lf 74772159660040) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 8191327254005001420868) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 9150639019429028773972) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 7231817308207136849932) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 102265185853586) (lf 8412634117704157593628) (lf 102265185853586) (lf 102265185853586)) (node (lf 1581121) (lf 1130507970007253012) (lf 1581121) (lf 1581121)) (node (lf 1558296054108602394) (lf 882787995705966614) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3162391)) (node (node (lf 1876101) (lf 7084387493895012302902) (lf 1876101) (lf 1876101)) (node (lf 13490512067) (lf 1130512369932877872) (lf 13490512067) (lf 13490512067)) (node (lf 13134604257418382426180) (lf 882796791798988838) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260753))) (node (node (node (lf 1122313) (lf 109962706092076) (lf 1122313) (lf 1122313)) (node (lf 4362477585) (lf 9150503904843137646664) (lf 4362477585) (lf 4362477585)) (node (lf 14966972615) (lf 855785093397463048) (lf 14966972615) (lf 14966972615)) (lf 132507192090831)) (node (node (lf 14161191059) (lf 1835104) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 131956697071716) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804250415255) (lf 909828289194442764) (lf 135804250415255) (lf 135804250415255)) (lf 1711431637323710524)) (node (node (lf 86322065875085) (lf 131951865233436) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 137998776270870) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 101165405175834) (lf 14832803997) (lf 14832803997)) (lf 3326241)) (node (node (lf 10994520702001000833058) (lf 8412679167994082541622) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 119310502125765) (lf 138001460625470) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023591) (lf 909828291610361904) (lf 2023591) (lf 2023591)) (lf 3490139))) (node (node (node (lf 9887797121271134814221) (lf 116560715481146) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 1080969475564863632) (lf 128656283091016) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1728595) (lf 8191237149027105013768) (lf 1728595) (lf 1728595)) (lf 16175177905)) (node (node (lf 117108525670533) (lf 8633850931400998748188) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998013082) (lf 1130500272620437512) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526426882133) (lf 882786895388737556) (lf 66526426882133) (lf 66526426882133)) (lf 3187075)) (node (node (lf 4228112407) (lf 8412580083304722071596) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 138000118136864) (lf 46734412161093) (lf 46734412161093)) (node (lf 122609909481630) (lf 107764488110112) (lf 122609909481630) (lf 122609909481630)) (lf 3359031)) (node (node (lf 1417261) (lf 8633977048683239768122) (lf 1417261) (lf 1417261)) (node (lf 7181262915) (lf 1130534361910591562) (lf 7181262915) (lf 7181262915)) (node (lf 16712081609) (lf 972881985465417790) (lf 16712081609) (lf 16712081609)) (lf 3539301))) (node (node (node (lf 647185) (lf 117661166649416) (lf 647185) (lf 647185)) (node (lf 12349489300) (lf 9150611993433217990732) (lf 12349489300) (lf 12349489300)) (node (lf 102762974726248130400518164) (lf 7010429357724455305228) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1859763)) (node (node (lf 117659959222418) (lf 102265050841116) (lf 117659959222418) (lf 117659959222418)) (node (lf 11732417495893935505438) (lf 1130496974353940492) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136903762043081) (lf 8191264177221939052564) (lf 136903762043081) (lf 136903762043081)) (lf 3178765)) (node (node (lf 2886000675) (lf 112161729380396) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1130512369261789222) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589668568) (lf 130849266335776) (lf 140752589668568) (lf 140752589668568)) (lf 3162439)) (node (node (lf 1062946280693907596) (lf 7822320312737077985344) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388872717) (lf 7305577260705321746440) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224435015574619766954) (lf 999917876880851032) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p39025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8840ee4f7396c605440a98b4b1e0a2cca7b8c4c90abd3dbe35a8431086a3db65d08ea3173d3b7e7518bd697373b7c7a08f031e962e6c5c54f6b8e4603a27b4c0b1016e3c745a44f65816e3d6a5cdcb9b062e3b7c7a58f411eca2c12375c0a708561baa122c24501051d763ae8f6788562baa7b2c1e31ec71b0c3608663176219444cd4b9b9e962e6a7a6c02d00913d2e11282931dc53b7e11281811e96089418b86c10d6e3d2476f814f02de05ac0b3833b062a0a047a64f619eba020a7adcf5b01053d7e3fd87229e9b2e6c7848f4c9ebb1c8c3fd870e9e9b2cd45708209013e2d347a680b71eb71c4474980e89dbf089436086b71dbd1d761048f5515d61bae0418651048b1c4c12286eb0eb93d667ac8b5902c22caa7acc15902ba2d027abc5eb16793d56053809f15d53d4e405871e9ea3020c77ccef90de93d3e25580f09e9b2ed421b80829e970a4c0d747318fd21cc27a4c6c10d6e021476f4f47863e05d278fc6b706563c5e14983149dfb133407e4eef863e0a0418a43179dfa3bbc0fb8ba7006a3c7c18b8f17170d0c5e1128181062e06ba7a1c15901d13c360d88ba69dfb2c447778f4116e2025c10d86c51e862e647a38f0d02de05ac0b38be716862d6c0a48125016e3bcc77e86b51e4a020c1058b87035e0a0407487210dc61cb408781bd12793c367778f4104361adc7864f479dde3d0410d86b71e8e3c3678683189e8f005478e8b5b00321ad4046816f07e22f9c28c8bde9e8b20343964f439dde07bc7a0c6c30d6e1ad40ff82211e7d3c7e77786c30d6e1ad404280870632093478f81ff1e7f060c0ee4f1f9dde1adc0428087063209345d38eeb0d8202a419d8f1f15e13cf6405877e9e77109c0ae80830e161c3c36f86e70f321e0c22a854707293ce63968f37901a1c32777ceef176d3cd639b81769e4b02dc7924f3181463cc2770c6c10d6e3b82799c6b70632024418f84231e6305d40418f2f9df21cda796c6b702353cae36086b7062a0c7410d833a9e53021412a4f27816e020c792c70b0e1e1b7c37387370e463c8e0bb8f218a8e03aa78fc29303622e1a78ec1671db53c6605c80fa9e2b1c943f487449ddf3c6478a82b71dde3c0c5cc86c50d6e0c64042816704aa2e9c0f18b1104fa00d478dc14700e13c6678a8293170e3bbc7818b99010e086c5d381e3162200d478bc04903622bc278aceef1e062e6436286b7062a3bac18f832b16e22e9c77e80a303c62c4413e803500e22ca40248121028e2bc40b38edb004202c4789c175019e3c4639c8f0b901a1c62777c6b71e163c445db82b71dde0c72788cf0b0d6e0c64777c087044a086c5c38eef174d3c3e40e87f69e171ad433c866f02de05ac0b38be716862d6c28c8bdf1d463c2c5ec4f0d86562eda785c4d70956261a781c6b70d6a3c0a3a3c6eb0e8d3c2601580489e0f0a5407d4f058d6e3bea781c22103b13c06007801503413bfe1e6804e9dfb053c35b815102a62d6c5a18efb8182047a77cc80b0e153bde0908123024a2ca45888ef5806601c2779c6b5086610bc778cbd91d462f7a777c1b115e23bb601780489dd71adc774c0851dcf021c18e4ee5844a3b8e0c081ae8fe71954378c6f10fe53b8604380ad1dbf0cec18c4edd8d8a19e41bd84949db71adc08f431785262eda18ac31701160c5276cc08d06313b5e1ba8ed58a7a12520c6c4f90d65062e0c5818d0d051bce37988069da701942104139821204e2760cec10ec11bbe40086ef0ee20c92768c26504fd3b3e34b82b90d650aee34b86d305761aca766ce8d00353b2e0c1803503413b2623384f91d893b1e233853f1d8b038424b475f903a1d7a761c56d0f4e204c3e547a990061ea23d2c7a50f7320743dc4ec1903a1ff23d7c81d0f5d0b7e35b82dd05be09cc0eb4ebf84a6092c0484ebd8cb21b3275cc5411d713aee0c8822303ad3ae603281489d6f08840ea4eb58d7e205437787d90b413ace10f81d69d631a842b687cd9002200c3e64eaf830a060c1704ead85ba0b84755c1831d5308840eb4ea7815a0122752c3d1009d13561a884d49d4710e41a883f09d431b4436a85e085c31adc1704e9f810a02242ad4e9d887e05b474dc4c90aad3a6634c83a69d2f00140008427076212941ca80eb1d2b1e14749c7e90e493a462d985bd0d053a3e35f87d910062052746c1851d17061c3414e8988720e9a743c6b515de3a1621d83f09d071a542aa4e818886024273fc0bf08e133ee29c841c999b340c66684a519f539f621284588f8310a422c854f0f32202c3e04e7b8172039273cc539084139de31586cc9ceb1ad435b89f89ce7178434986b30d821a0a738c0ad009939be1e7804c9cdb1154735c77f1cd3202c3cc44d588720fa2267c4d50ce6133a733c6c10d8a16022accae90a322bba2aac559011a1552732c46d08de3982731c6bf064a2044409876e9cc3067c0cb801a9cbf15043664e5d8a4e0f6c3048e5b8a361afc3dc8e59903a203a72bc22303b139560c481d49ca71a1435185a11ca31ffc3ebc8130fad393e0f387598d7e1d643fa88169c9b18ac725c5390d99392629383db0a3d391e291851c9c8b032408c4e438d0a13b435346a58d0a1a3c3524e4188d211ac00d4e3f8c2208f432b4e3d84c60bcc17182cc9c77148c2a38e3988ca146a71bc60f0a5a100a71ac23d0c22079a350c6850d41) (ReplayFast.packedGroup 6 0x2c405d83f1001a2c4c59e83d9025e016a7a3cf0502d22d0483e8167166e0844596809d029e020c385880b0e6e3f847a38f9ca0fb1ad42178433167a3a8c59d507b8242047283cc42f01053ffe5ce828716653d1e0908f05029e2cb47a38ffea0ef082c0bf9070a0eb03a4839c7250fd241c63a281a8a0df1adc836c21b1fc941ae087903520d33d7c39750679f462762832c0b904fd1d4e3e28752a0c71ad435b8f3f1711418614a9000a0bb41745ad50238306408a82fc16d097203f282ec2c91731416e1f88ba08ef71fec3bd47898eda1e2282cc65d04b9415e35a86b703e2076282ac27d16f1414e35a84231f6e2e1c828c21d209f1974325504d87fe24927cccf990105412e38680829e730b240418f39021d4126041845b1cd21c2a823c021013a048c02290458e32033a821c09d16b9410605a80b3168e3c14597503f97120b245ce4f178d6e3c5a81ec121024a2c167ce8b04a0471ad435b9022a0770b240875039812a016402290379f7a1c0a81ac0b701d140ce16481bea063148c23285470a3940be2a38ab0a05b1adc0b3821b063140ae0d9874b100940268048082a0531b1435b821904aa0214055811b204f3b6c05d814ca04b0ba411b8328946308dc11d8a30a047085c0ee50218d6a1adc80b476390261d8a80fc09d02a605d4074901d9ebe1cea80dc7a30eda1c22383c7530f8a1c1a80cc0ab03ee09527cec0ab03ee3e723b8c8010ee11bb637687a2a02f062410f81dca02b08640d750138d46404635f87ff102620423a5c7f50e95403e1d98ef981063be4022500d801e00ac805c14d023940263f48710a00f02147a64ff18d8a19e47f846f38de61eb2802c2191dc5400e3e6856e9fff1b1404580851ffe0952800c6b706560c527efc67b1fbd3ffe0fb814c8f77204c3dd4ffd84820c927fdc6b51195200640188009ff31c4c0414ff7969e3c1459b4ff59e0a2d323d3c8130f4d3fce0ee8b8c9f470c7c7d18e749fdf1ad435b8fee9fe313d424b4fef9f4627627f6c32b16993e8e35a8fa305e628d27f5c6c10d86198a7f4cfa917793f9e5de843117893f8e35a86b71fc53f960b3831c9fc7076c0ec801501163b6a782c1651e093f8635b8fe0963f1adc00f8021160e2c7c7f0c0bb027e047238cc719101a1bda7efcfd704fd3d8e5a485eb16a939667ef83171cb23d8a770c0851dc13d8e1168f629fbf396411485bb16f206c47e98ae08ab3156456b4fdd889a0f6c5ed4fdb816e3ed27d6c203040a2dca7b4c4430ab53d3e5cb8b911ed205847a74e59845a396436f8fad04fa3f6a7dcc433085e3ee27edc2290d8a051c7ed82931dd606bc0088071162a23927edc6c5028e2d745a38b190246207a7ecc6b702d60a5418e4fad845a1b7c11486b702ce3eb27ebc0bb1e393f260428ef4962b3f2458a8af502462be258ac12f024a2c527e4cb17168a04ac57d4e599f9239641148fd3805e1ad4024804f011217543254f0782d63c1a7e4cfc91e3a06c47e98ad69fab09f45694fd38d8a1adc41d8109103e3f4613e81469f9319ec33c8fc902d6059c13e80ca9f93396411486b71f5939663718e591f92053c76d80bb001e1adc08d86c51f7605327e6cb6b02a62cf27e4c14f1f92003c7838fa49f933e9414a8eeb0091396635a89990dc6053c18b8f030d6e3f3c72c8fcd011e3eb67e4831c9f4b3e94595815116593966371814f1e0a3eb40a88e589f9f053c5af815102a62d247828b309f9b17ac0d8814f0d6a2b54574815907e22b5c00b8eda8dc708b43714f378382020c79b874e8e9b202c3a646e38dc600bc37186b7009202140438eeb1f930adc18c4ea5805e3a927b3c0891dd91bae7518bda8dc70c5c36f81b11ece0c5c36f86eb0362028c1048b9b1f922b74041870d0dc61d3c10486c30d823f3411d8fcf15d217ac33186b511913f3e35a86770cde3f2a7e6c17f0d6a19dc33781c10bd62ba47e5cea30b953f2635b86b5044207640f98f409f8f1ad45c98ea317211bae36f83170dd639627e2c17f03513f0e3fd87429f8303a459846eb84121adc0178049010a021c05483191e822bec5b6831f1e061bac0f18b5e9f7f1cec7dec7fb0df13eb60d88ad69cb306c456c46e78d6a2ba47518ae68dbf0c5c1048b9b0d6e3964373816b052a0c5418e831f011e03ec7828b4716ba05447db86b5002e02e41f88b191702048c04185190e162e1436f855b0e6e15840bc46e79736396459786e702a62d72373cb9b165e0c5c7db820901061c2c38786df0dce1cdc3918b5d1f5a1adc07480eb0502127c18a831f02f615842aa854717093eee05480489f732e047518b7e9f6f10ac5c14fb581063d740784fad816202dc7d64fb3893e12ac2af8b849f63029c0414761903a1d827d7c34b08413eb678e8b469f57023418e4fa98d6a3e9e7518bd29f4b054c0ac8b449f471ad44e44fa1901a1c0272cc0a717051fde33686bf1cb21fda7cfcb091ee22c3a787c66d1e1e1f527cec03500e11d063a08f9b901a1d3a7b8c43f1ee13e66385880b0dfd3e5e01b80749f2b00ac0384f9380963e46362802b005a052a7c7c431086a2f427c6c7890ddb020c37687149f171b9c7c4c70f01053e1e04183970e1e3e163fd87829f0707cc0ec4f81973e3dfe1a1839a9efb1b0435b867b0cde0ac419d83149ef70d0c7bcc4ab07353dde00a81dc9eeb)) (q (ReplayFast.packedGroup 6 0xc7c35b870105020c545bd904185e621aa380c31f013a0f640a787011f5e2d1c81a871f0e4a202c3f486ff0e22410404183d9168e0c7c04e8085011608c45ba8f9d04aa2bf40ef9053803e41fa820cfb9170a05bc5bd832320a62dd27d7c3d9011a021404586c50d861ad482081b120e22d2c7fd902304ba19745ad8faf1ec541c60a781b1206a1c943f4874520d6053c81a87250fd21c7c40586ff208241dc04e80850116095412e81df211641c4109865d20f5422e04586b50d6e05f400181dd15fe41fe0928058a0f7408c5cc5077829e40d439287e920ed41060a7808b208240d439287e90e8a06c480c906b8116418c5bec17f041606a2380c31f0e021b141ec8149029e410481a81b10e461fec39780b70242022c5be810f0a32410c8318ba5036e05bc81f504381164062820c3d9011606c48204b7d8d8a0f640a4812101ce053c04581b120822df405b906aa08340645a54b7d8d8a0f640a48147011606c45be901917412df6046808b0d6a1adc1f6806f2032076413e8f7d207d1c0636283d90292048404e80e7029e023435a8b47016e40d438f87250e46202c3f487fb0dea1c44397810f0e022e0475183ed081a2dfc5c18b7d07662c5e01180448e03053c33d866f0a322e140b782b516f63e8c17a83dd01050f660a7808b0d6a1adc0b3816907b241fc853870120862dec5c28b5d2142427c5b98fe303ba077c00a811d02422c5c1918b752116415c3f48afd0e0a016258bd0a1208605d480f873d20821fa458c87051fc2016457e4701a15642748559021214e41fc0b481671e0a053c3808b8d16be027483d80830e1e2c5c3fd80011ed541ee8108b5f0d8a19bc3608679042a2e642e4857d172a135c5c8856709562aa258bd07f20422d7c04e8167171a42ac853814f010a022c35b870b0e1e202c3fd86ff0e6e1c8c074907b01620c7c191811d1712048412a8b1703be0162380d087214e41fc0b3814f0e02000458f80e9041a3d82380d0872156429c83f8167029e023435a86b70e02047400b80b107e203a439287e90e221e14041820d041e2ef45e285c91ef62eea380c03f215e42440b390af2162048485590a71ff6053c0418711162e1fa4380876903c606ec1818b9ca16308341018b9ca15f42ac83f8ffb02d2059c782814f0d8a19bc36086b70cf242bc8438b170106083410781bd16ce2f142e4857d177e135c5dd89f18ace12ac4f84b17a14e41fc0a7870f0e221fec3f4872301d202cc8458afb1fc22c5a857c12102ce1b143608053029a1c040ef902904fa0cda380c0952156429c83f8167029e016438187010ff62034391870d01de020c25590ad841a083c5dd85c9178942ae81090a720fe05a40b3814f010a022c35b8bc316de2e5c04e820d2156020c385870f10161fec37f87370e4641ec074831f064602c400080b3174a0474593825502423f840ef8059161d42ae0b486b521522f747518bd7084e2f8a853c3d902d20a048539095170942a6216843117ae17245f350a787b2022c35a86b7212e427c852cf3f16e5427e1ec8fb920fe059c5bd90431ff6053c10680830e1e1fec3c1909f170217ac5c38f7b214716e45bf50a1803e008457e8fe11631427e1ec8fb920fe023435a8ea307e22dfc19e834b09560e541d78b7c9f731ad47dc509d886e10a42198ef30b922f4a84dc2151731426625589f2a12f0a0484ac08b1dc541fe1ec8ffb02d2059c782814f165e2cb459b8b412042027483e8b31041a020c38787fb0f06425459e85eb20fd425604686b51d460fc459d833d06962ce4841c3af072d41fe2dd8b429ef3159c22d4f47863e09721eccffb02d2059c782814f0cf619bc35b81a3056a3de483f8b2d166e2d0404e821120fa420c7a3808315ee1c2c386801f1016203437f86e120462cc40bf83d9023a048402c81bb1349420e782907f03622cca83fc03f20fe420c848c09d1eaa2d8a841d07f1ef205a404581b1174a2d8c831908320ed421621b8ef2a1071fa4845507f9ff6059c83f90830116021483f825d210e3de478281670cf619bc0d182b502d2421483b87e9212a4064848509582d2424c845865d17cd424e32e8b70a123421c7fd808d02d23de478281670cf619bc0d182b5210a05fc36286c30d6a17ac8488faf17b942461088f79029e10dc847c0830e1e1fec3a181a8a11b2dac7518b68a1171cf4392814f0d6e03a407780b10a8e04740908176a10b1b14360908b211141fe7bc8f0502ce19ec33781a3056a0c7c83f9085211205a436286c12117408c5cb8b950afa159c4e25089a0462d7a843c09d01422db2842c2111ef2053c83b87e90ed20c0283dc14f0d6e41ea83fcf7902ce053c35b8b67013a408c5c690770fd21c9439e907b81d205d4058907a9ef33fec0b48167029e023404586b520fe0a1c5b38bc30362069c04e8b9d20462e34841831f210a192c5e284370bd6020c5de870f1d460fc43fd8bbb067a1e0c7bc50858cba2f145df84370ace3cbe0418f2f02f5420e8118b8d011a021404586c50d861ad412e90190cba2f142f58bbd1f5f0fb47d783f0a0ff059c782907f210306c47ff507f9e0a3d1c57b801f02d22d0483e8167166e0844596809d029e022c041870d101a1b84385880b0e6e1bfc7fd80850d6e06941ec811d024205d402c831f1627077c12a43d99e0a2cb404686b5002e) (q (ReplayFast.packedGroup 6 0x1c7c0d2816b0e02192c3268bcf1dee2d1c5ae8b7b170a3ee404e906306722dd4191824503be07645b9857d17060b242b389d4a0c73c943804ef79dee1c0438f81b11e4a2e92829c5b9173d3bde04686b501161c04325862f0362414c792809d1dee10a45d14ef78e0218bc04686b50116192c8298bcf029e1bb477b5053a1262d8a77bc08d0d6a022c380864b0c9a3c942dc8b9f1746159c779c3b308b52f3e38081a502d62f3c10882051e4a2e725e7c1a502d62dec106820716e6408c5ba4701834a05ac3808b05960a084c10a8b7a960b2e1c1088bc48e03421c0d2816b0e3e022c35a86b70e022e1c5b88bc517ce2c1479f8b98960b0f645ad814f1de6020c386880d0e9e1cb404680850d6a0b240bf81bf03be3bdc08780090a322f7c75183ed07e22f641f9834b179e0ebc79d8be48e03421c0d2816b0e3e0f6435a8b05170a2f0c5ac8701172e0b248298431086a3b7e76f8bdca0a71c045cb817f029e023435a80830e1a1c3c40687fb0e9e1e0c0e285eb17ba3a8c1f88bd7067a0d2c8418bcc960b421c0a7843720a62c1484680830e1e1fec3c1906b20c614645c05063811606c4831508d87b24222582d05307b22c14844cb4703622d2a829c437210e0f640a7808d0d6a414c7fd90231ec6020c75183f10e1e2d4c19e834b0ff62d443c19082a0a72c148448437210e053c041870f0ff61e0c582906b0e16202c37f808b0d6a1adc28c8b9303b2415c0ef9053161541f628c8b92a0d7023404586b50d6e0f541f88019067a0d2c0ee8b8f21063f1a582c437210e053c04187110fd21da40d2816b0cee19bc35a8fcb029e2c1414483218a322ef2144c6b50d6e0b2417f830313f20c8428c85170a2a17a42f28b81159a0a0e14482830fed2c1628c8b6a834b069404586b50d6e2c1479f8b30960b0694597820b0e3e2d0483e83d916562c1482dc51916792c160a7808d0d6a3a8c1f88b3b067a0d2c59c83af072e1e0c3fd870f01060274596471f834a05b459781b116663c941ec8b2b02de2cdc8118b3105921c7c1088b2d013a053c5828b430cee19bc35a81c50e9e172c4068ea30e1a2cf421880829f5f1ad48274b058cee19bc35a8b430b9617ac7518b3c8e3f022c35a86b702fa05fc0ee8b30834b19ec33780e7034a1c7c58282f1056a3eba81ec6b5086210d48464ff38e861fec3b383009f5f0f645a281b1050e1adc5b190891efb0b244d24b05834a2c145b34f25811a1ad4045904e960b069458c8b6f0e3e0f645a2814f010a022c0d88b6516c64224800832b16092c660b78b66960b0a0412e90870416424c21b8f648ff3038424d466d90261fe433647458ff61c8c81a471f834a2d72380c08b0dbf1ad41c9c6b71e7d06963808393034a1b7c38f828120022de238fc701072606940b78b8507b22d1c04e814f206a1c7c405873702f6159c5c146df872605bc38081a501ce023404586b516ea3df436f864b170a039c362866f0d8219e42dc85d5170615f45bf84d70ace12ac1d98a4c834b05bc04e83d9029e023435a8745160a2c6439d873d0ff61fa437287230e223c940d881a7034a2d2c5d280b701060034217833d20b53c9604e814f000203ac0d881a7174a020c2558429085e3ea45d04b19960a02740a7817b02de06c45d2856717452c163a2828102de40045da83d9169a02740a79023207a2e2c792820b010610a421784331f522eb23a2c3d903621d145a58b4d06563eba3a2c14f036202dc81a901f0e4a048409287e91f5e1d14835832b16090e4e38083d907262c640d88ff3169e2e7405b901f024241560928f9d160d3fce0a78393163206c4380809d01161b0435a86b704223fcc0ec9055016e40d480f8723024204943fd8faf0ece0ce417e82c921033e7457f505587b21ad404586b703b2053c0428b4b169209640bf865d16ae2d6c215908e9fe72c641c981b10cde1c041ec808d011619dc35a8ff31ff62d2c8118faf049e192c5ad8fcb1ec53fce0a78211016e40d480f87230ff61d9c08482fc96330e4c07383d902e21c040a78b4716f602dc81a8ff3203e1c8c57e812102461fec58c87671f9207cc5b9820d20870b2417e439381ce0f640b8870107262d1c5bd90430246415458c5071811a022c35a85d30c95410e1ec8b47013a053c04586b50d6e1be416490a49fe70f645a38701013a053c04586b50d6e04940ba86f90e7a0b243f48b730e0a07640ef801f00b11be605b9091021d0e4e07383d902e202740a7808d01161b143608287169e3fcc05b90710242051c0a4904302ea00cc19c873b0e7a415c3fd87e9171a1b9437c87230e221e7c10580eb0106127c2aa85612102011400683a907260cf41d38bbaa10302140458023177207dc03a825907e610343268bbf1cfa2ef2838c2871fe6039c5e090808e03039c35b831f0e020a0418a9071050e410c5e08ff32103429c00f8b071f3a4202853c3d9169e02dc0738171013a053c04686c50d821ad402286f510161b7438f800d01d60cf424f83f10aaa2ef42c0834106862ee45dd909f877e0e9a7f9c08b0d6a1adc0be817f1fe52f0607383d902e22efc1d983bd213e2eec25a8bc0a13f0ea404683b307722eec5dc909d86920e9a821c6c507b2052435b8281062a039c0d890431ffd4246397872d0ff620343918739211703ac0bb907f893e41de2b08554a0e3) (ReplayFast.packedGroup 6 0x179e7e384311731070e0b8816f034a408458481c3050b424c84541c382e205bc584810902421fdc145814f010a1ad4041870b0e1a1c3c405880d0ff61bd439b874f0f161c8c59387451d460a145b88b1916d62edc2f583e103860fcc02b81df00ee2bea142c1070a520424090816d02de1fdc145814f024e049477780eb206a127c23282810aaa15840bd85e70bda17942f485eb177a2b3414245ed838a3e8c0018bc10089179e1408acf178a2ce47d185ed0bce0a12777cf9d15ed1d160908744964f0694810814f01061c3c3fd87230e16202c39b87f705162e347e38f9d21352c2609087f7051606942e4874596d204947ce8b0882e31fdc1ec81a52042053c35b8b350e8a3bc40b88ef7062e083c041870b0e1e202c3fd87370e462c9c7938b411dde2dba793cb27034a40843fb8b3507b23bc40b88ef7062e083c3a2814f0d6a146482a8ea316d63c9c59e50558fee053c5b48f2716752c9e1ec81a520421fdc3a2814f166a3bc40b88ef7062e083c041870d101a1d3c35a8121021241545938bd6a0ab04841ec81a520420a2c3fb8745029e2cd477881711dee0c5c10780830e1e1fec39186b50a3241547518b6b024a42067ce8b0aa0ab041c084814f0d8a1b0435b8b3b01d6151c2be89f49def0a2c0d283d902e23c7c3fb85c917551d1635a8ef7210a2f5c85487449def17245eb842917a53bc60d290210fee2cd40b58ef0964f2dbc7518123024a2f745938b0f0bd63f240ef81c29de30c845dcc2c90d6e21aa59cc6b51de10c8635a8bbb17863a8c1904b359f8e2c9628c8b968fef0f640d29021029e3bdc84687f716b62d24592820f01051fde8408bb90fee053c59a8b3902de2c6437c8b3696732ee48468ef707b20694810814f02e20c5c59c8083041e420c05b8b3096732ce459acbb9211a3bdc083905502de420c59a508182122ee43fb908d1dee0694810814f021a4204041908302de422e5c6820f1789420e0d2902107b2053c04686b502e20c5c1078b31172e12ac28c80eb17261c941f887e9067a0d2c3c28395075e2e3a840c7f7029e1c2c387880b0ff61cdc3918b390a8a05bc831cb192116418a59cc70f0ff61c8c385880b0e6e2ee414581a507b2053c35b81711e3e2d9459c8eef82ea3bbc81a4b399772423404686b51682146459e83f121060d2c59c4bb98fee039c0b5906306420694810908d029e1fdc77b8bc5171a083c041808d0d6a0fc4841834b17712cd682a816b0516069478f908d029e020c38787fb0e462cd407584ab1769415609087f7051641545b347f7a11a3bdc0d29021029e424c04187f7164b423477b83d9011a1ad485383f121060d2c5a847f7a1021fdc0d29021211a053c77b909301061c34406874f0e5a0a2c042808b0d8a1b0416490b3021e002400380b7037e077c85b83a9076a0ecc5f08b3f179209640b685d30afa42fc05a8b24a17f124428950818fee0694810908d029e3bdc84980830e1e1fec391870b10161e6439b808d0d6a2e545af83b3212e2e5c28c8567172611541f983ec8fef0694810908d029e3bdc84980830e221fa43b4870f0ff61e0c145908105921fda840c121034a40841458b5f024a420285ec3b3008942ee1f98454a173159c4fa47f782420694810909305e20f640a7808501161b1433d866f0d8206047ce81af162a0a0401c82fd063e09742ea85d304fa0abc0b680f901e615f4288801b067a0e5c1da83b317c112a625487f6a16f0694810908d029e3bdc8498f86a16b1fec3c18396a167020c38787fb0f060ebc857c33f072d42ae33c85450cde0e4426b86b713e614642558b3ca14f069481083d9214b3fec7b18b5aa12f0f640d290211692053c84b509b834a40845af83d91692053c57f81250a322e5c84bc16d166240d437c82f302e9424e106909aa1071c3c3fd8783067a420a847c281035d423677b906b886a109c5f250498ace412282ecf1f17691d9e7de879c851706941458767173a3fa62dd8b9a8ecf069414587671ede16ec5d34f658bd627e25dbc20d0592002c1ef81c48ecf0694810828b171208340a780830e221fa43b4870f0ff61c8c1ec828b169606940a7808d01161d9c5d2816d166602dc84b80e88ecf40845c4820d05921ad4181851905022e841f88019035d0a2e0d285bb05150c0616489dc85170c045b883d9034a0c045cd90210e022d9c5af903d168a0b240d2814f01061c443f48769212e0c0a142c28b050a1fda3a2cea317b91c7e2558fb486030694810808d01161ad4835864b17361c041808323178a2ea40c081a507b22d3c0a7808b035e1704140829917762cdc21a8f64860341ac0d2808d0d6a022c3258b9b0d820ce47f490210e021c7c1808181034a40841ec905d16b6053c04581af176e0a0414c82fd16861d143b34f6b8ff63daa180c1a5212a053c84680830e221fa43b4828106011c7e1ec81a5029e2d3c5e2871f211b1ad43188a349fd30694810808d0d6a022c835864b17361c043608339146e0c8c5e2908d085610c421a8fe8a11b0c8c1ec8b4f034a053c38fc0830e1e1c7c3fd9095166e1c8c1409034a0d71b043618ef70cc53e3e7c78bd9085a2f7a831cbc302da2cda7dcc1250646243a77bc5bb03492f3e385808293ab0c8c164894a8e3f2ea414c90948e0342c41038b8c834b0f640a7808d01161b1436086b50d6e)))) (q (q (ReplayFast.packedGroup 6 0xa0c35a808f07da0fc41f9833d05fd17a639181710d6e0c741408f4f16623f645c542c385061ad4161808f04020fb41f883f3067a40d481085e893c3027c0508ba28bd32cd417fcbc117290b0e14183d9215240d48108b352042424c28a85170d6a2e54161808921050b0e8108b95076642140ae909301061c443f4876917321b0436186b705860b1c33185e917110b1e810909305fe0c7c35b89e10baa0972161d021172a42140ae909301061c4c3e287eb0e1e1fec3c18b9915960b1c16184a98c7618e430284a8a153027c04a80a1172a2e8c82b8b0ca14f007c02e503587b219bc35a82831d462f3633b85ca89530ecc84d8399068e12a2144c6770cde172a141c3d90a3242140ae8bdb01420a0c10080830e221fa43b4903517260a245de822504362452144c51917b62f7c36086c30d6e0b24144821917990a2628c828917bd40d6810821712290a0e28c8bdb01420f645ef85150a2e42140ae81710d6e1b7c5c9820f01061c343878711101a1fec3f4874f0e461da41419099177a0c741409034a1330b241814bcd8cc62e842f4c65113f50c0e5ed86c50d821adc2be90b916d50a0e0b886b717020a0c5de8bcd06310a0e5c0817f041e2b340ae82c9037e071417f83030c160ba42f48282979b06c45d6832b17410a260ae820f0a320a245b543d98d6a0f6484c8ea3087a0fb41f88bd707e60cf41a58bcd075e2f8c853842701421ad4325864d08ae39ac84d509987b24264853c21d044e2e940d88b84a1330f645f186df172e42640a88b6ea1330f645ee81710d6e42a45e1831d2132429c855c4250686426a854c42501420834041870d0e1e20343fd874f0f062edc84d90a78b722f5a84dc3b3072d2ed61958bb4a1330a045ee842501421e0c3c287fb0fd21c3c392808304162e1481ac2a5206a0a2a84bc20d1f0d420e1f683f107e60cf45e043d987b2089c10e8201011e146435a89151d460fb41f883f3067a420a848c79908ad420e841908d9706422e0d88ba2a1072f04831cb7f1de306c45cf49159e762e821ecc1710d8a1b0c35a83d90c9624541f68ef107e141561d98bc9875e2f2248ac6b507b2192c48a851902e21adc5de83191d7e3e8e5d085bb1e7706c45c043d987b2245428c8441087a2f4479d90aa922b05c436286c30d6a418c48a4ef18032004c1a58fa30121245648a820d20aa14640ae83d90d6a0a2c5ed80b7014210a4041870b0e1a1c3c405880d0ff61e64396874f0f061d0c0878ef10c96193482d8bd10b922e041438fc49de32f6c214808908822f441d98f491de206fa840cb0b03fe27560f189d4a0ab0f640b886c50d861ad448a820d20aa418e21e83ed07e20244325801900260d2c7d1cfa30841415628c815d0d6a2f6c050842901061c2c387880b0ff61e643c190550c96193482d85b917a1416e21480a10766116c2a38398a0ab14645ed80a102ba10a4041870f0ff61e0c386880d0e9e1cb40b8808908822f441d98f49037e3bc408780b1001240ee1ca849f01f93d2600583969de3048436286c303be3bc40388077006e105a778c6c50d861adc20e8b0b00ae27a2593c1210112048c0928b231dea2c2a48ac519122a3c9c5938fc6922b1ad435b8f3f17250f66084810d122a3bc47a4822907b22f0a7a4cb4102e21adc1ec8bc3063a0c64140831f203e2dba778cef10d6a3d2421e83ed07e20fcc19e903b040208a45df8bc1064140ee36186b51e9210f41f686c507e20d2c2108013003205c432580911f47019c7abc5cd03413d267788519122a043408481710d6e0a2c5de8229063a0c64140831f203e2daa48ac91507b22f0c1148fd917690f6635a86b705920f645cb49158d6e3bc448a8321045205c418c8fd90a321ad479d843d0122192c1298f48922b14647788f570d6a3cec21e83ed07e20fcc19e8915040208a45e08bbe922b1b0c35a85191e7610f41f686c507e20d2c210833d07e605c43258091015601942ea8915177e3f647a4491582120ecc5e081bd12293cee5de82291e753d5e0b886c50d861ad47ab843d07da3c9c1f88b8d069608a47ec8421012202ac7a44f5797262ef41108f3b9fb22eb2778c6b50d6e0b2477883d916693c9e35b86b51def088c0ee8019087a0fc2778c2c9164f14640b886c50d861ad435b87f7087a0fb41f883f300320cf41a58421164e2f045ca8eef844607725e0c0a107663cea593c6b50d6e0804103809103ba02ac5c447f78d6a1adc5c983d984463cfa0d2c6b7213105c684381a507b21ad43fb817116a63a8c2e490a6963310ac7d44acf9e3e2e2a3a2c71501051be616485e78d6a1adc7b2428ba0b62d020e1cbe70a322ce20b8c7f7034a053c35a817102de05b40e18b09159e179c1458ea30b923f9c1648b190df21d1258ccb4308622cf2145c16d02de1fdc0d29021029e2da459d828b016e42422f3d021172217242f34b09a15a40845c68b910b92424a567c1c302e205b40b787f7034a40840a786b501061c34406872d0e9e0a2c75185c9159e2c240878007016e07147ab8b42961305c40e18acf0e1e1fec391870b10161cdc0b78545029e04341649062959f1c3c3fd87230e16202c39b816f034a40845c6909716bd0a2e59d8b91177602dc81d41c383862c241458745a07a2dc2145c7f702420a2c0928745085610c47d490808e8b2ce42f6c42517c9) (q (ReplayFast.packedGroup 6 0x2ce258cc6b5020e10ec7518b7f16320b0c7784b1987aa2c625e3c2c7020e0d1421a842717ca16ec21d82c3211914561da83af17950b1e0838171068a10ec2ad85610abe127c35a83f106960cf41f683f31d460b1c106815b01061c2c387880b0ff61e643c18515178e3ea45e4c3b908a92ed635a83f106960fb43618219012202ac73c4515976a2f241ca4345858e0b240838171068a145473a8bd11ee240d42e48bdf08562f6a81acb3d05e219ec33786b717020ad47d7c287134939d6163834505920f7473a4bb786462762593cfbf02f50d16163820d02b6041c0b880830e1e1fec3918345164e1be45e88f71087e415c59e4b27868a0b1c106815b01061c3c3fd8723020e2edc2dd8b26976f05c4566855f093e2edc7c5c0b701d52c9e0838171159a157c24f82c7041a056c041870f0ff61c8c82d8283176e2c9c7a4c1b120a52c9e10e8b26976f2f647b88b428507056c1414b27959a05c47d78f4f17b12b3621f844317b10d16163820d02b6020c38787fb0f061c3440682c9020e15140b88bb70df22b34593855f093e17941a283948bcb0ecc5ed43458e9e1cb4004800b068a043c0e281bf0a520bb42f28e5a964f0b1c106815b01061c34406874f176e1be438787fb0f060b245ed83b31e9206fc0ef815b01061c3c3fd87830e1a2034396909b0012043c5938b6a9e4f19bc779c39117992ede5db8f270b762f7a5dbcef3122a0b1c106815b01061c3c3fd87830e1a20343a7870b10161e641648107176e3e2c8464ef3858e08340ad80830e16202c3cc810702e21ad481a82191e4e2f7c221864b0ab619345ed85611de53c9e163820d02b6020c38787fb0f061c34406874f020e2edc8558f26a06b041c35a903517be110c8285035858e08340ad80830e1e1fec3c1870d101a1d3c385880b0f320b240838bb71e4e3e2e0b883b3176a0e541ed849f038a157c0bf8443170d3c9e0b88bb90abe127c1cd4bb988862f925dac3b3072a41fc22a42c782b6041c16383d5176a2ee4793906b16332c6459c4bb987aa3f1c2138b94976b05c421d855f093e1ad41f8833d00323a8c17886b7176a408479381dd160a085c041870f0ff61e0c1cd9062976b05c421d855b0ac21ad41f8834b067a0fb41f983d51f8e2e3c7c583af0efe202c3cc845517290b1e1638bb5085610c45ed4bb5858e08540ad810702e2020c38787fb0f061c8c5da902117262ee45c88f71087e415c5984f8b82e2157c24f839507662e525dcd02117712ed61638107176a408c7c5810702b60854041870f0ff61c8c81a905b82e22dfc7b8843f165e415e2af80b7093e03aa81ac21501061c3c3fd872305e205c436f808f0abe127c7788f7103623ffc0778b329f1708540ad891501061c3c3fd878302e20d0c7c186df011e157c24f839507662e0a7c1c0830e1e1fec3c190ab21153d3e36286c1087e3c362af855b17af12d42c04bb5842a056c041870f0ff61e0c0b88b9316e62ee45c88f71087e2ed45984bb9a1562e52163c107058e2e648108b8720f63c325dac55f016e0a1c24f8fb48fef023c7c142c78b760b1425482c70b721fda564cb7303622e223fbc51517a210945e94515885a109c5ed44a9840e08445ba42c7858a056c041870f0ff61e0c16383d98b72418a163c1710886157c24f8f7f0fed0b1622182c38d6a4142141c0b7050e3ed2083c3d90506041c16182c717860b1425442c78a2a056c1648be7058e2e945f185178d821b0c35b86510cc627ea163c6b51d46145c5f38bd7086a083c041870f0ff61e0c3a18ac90e221fa43b48be32136086435a833d07e202241634ac997ce083c5eb843502e22e140bf81a907320a04143849f02022d02161c283172e40845c290230585145e35a8ea317ae0ecc5f141078506041c28ac09d16dd0f5e10b9056820f0f641418bdd020e2f0c1eb84a9970a41745cd43d785060b1616181710d6e086c5da8318820f0f641418be7020e408437c8b96820f0f641418be70862056c10a80830e1a20343a78b85020e2e5c2f582c902fe0712083c283170a0f645f3843102b608540418107058706c45d241078e1a2034370870b10161bfc14186b50d6e085c82b81d903ba2c3c0ef817d003e429c02c83d7020e0032141d08705860f641419035177217a4107908502ba020c385870f10161fec3cc8783058a2e6c19082cb177d0b161ec908502ba0b0c1419035177217a410780830e1e1fec3c1870b10161e6416287130d6a3a8c36286c10d6e3e2c165c3b30d6a42a2162c15d041e145428b810905960b142548713977e3c7c5d844a98432020c385880b0e6e1ad475181711e9e08641d980830e16202c39b870f0ff61e0c38987c50fd6416c2548399063e151c0bc8ac8a153426c1cc833d0a8e42ec1f7505b81061c3c3fd87830e16202c3cc86b52136416c19e864d07e2420e044825c9f172da42be90b897572eec18c832b17553d3e7a7856716d13d3e35b8bbb06320c7c0bc8b6895970d2c055842085ff02845f242c38d6a0a0c75181710cde1adc33c82c305fe408459a8b8d044a0c7418c8281054a0c7c59884d716be02dc255901f021227ca17fc2c305fe2b2c1108217178b2dec5e0c1b117392b2e36f82fe8bd30c5c5e242ff85861ad41418ea307b242140ae8b9916e62e3410982ff21523e2c2f442ff87b22e645b98213166a) (ReplayFast.packedGroup 6 0x10ec5ab8bdb023e17ac00a81dd17293bce337810d1de51116211810d020e05c435a86b7014241ec82d9051216640848498f631e0a047c00a80b1088a3a8c59d8083202a1c3c1408f6a888b170422250b3820e41ec82d9051021a2c14859505b811e3fec0b88acd1e9e10ec82d85eb17a142ce0508423011e05c435a86b71ec63c1408f8015016207747ae8ea316fe2cec856c2871eb53d762118ffb1eba020c38787fb0e4642a42f58b8120fe2cf2854cb4320fe2e1a7aec42316e62cc414380831eba3f027b1c1071ff61ad45a98b5b1d46408c7b1507b811e04347fd81710d6a1adc83d8f05023e005405d81dd212642a421d90a70766028421190351646008477c50a9821a41ec79386b702e2047c00a901505020e44222810720a21adc04786b502e241ec08f801503ba424c0588f050142108c041870b0e1e202c3fd87990f061c8c16580e91681429e0af8b43167a422e2f58b30a0ff0a1c074507b820e2d6c7fd90231ec610ec0838b5b07220854050842320a211145ac80830e161c3c40587fb0f321e0c1654b2184222dca086d087043a041c0b886c50d6e04345a78bbf1e5a047c05d8b21020e3fdc5a78b1f1ff6108c21e844308822ef45e1907b17754176796811f01762c8683f8090821b421c161810708864144220843d0846043410681710d6e020c38787fb0e462c84853908b16ae2f5c782811f20ba2cfa853c10702e21adc5a98f05023e2cec00a80b101d20a0480a508b820e05c435b903516aa2f74782811f167a41760589057895603aa590c10d041a041c22190510846020c386880d0dc2110421e8b2120a641745ed4b21820e3fec0b886b716a62dfc5e8811f02fe0f7c05880bb001a00845905053820e110c828843d084605c435b903516aa2f745c08f05023e2cf40588345850e1c7a086c21d020e05c436286b7068a415c8108b9516920434796811f0176414c1eb907f81560532829c10716923c1459886b702e2047c05d8b1b00423fec21e84430882414c5cb905b20f70f7c1d984ab20d701141ca90639e7a1bd27bbc10702e21ad435b8b4f1eee2e3282bc2c3068a0874083843d0886110482b905b20a64144108905c868b02540508344a0bb108c08380830e1e1fec3c1903516ae2f5c7828f7b167d416e08381710d6a1adc5a98f771721415e08381710d6a1adc5a38f7716e5414e08381710d6a1adc5aa8b931eef3ddc08f505182be058c5a08f0516b13b7e35a8ede8dd71bac5e94f6f9ede2e9a80ec49f0abd3db635a8f6c9fb72e942558b329de32c147788316976b3eb41058b74821b108c213842b084a043459c855b0b922ed45e84f1f97ca11045e94bd788862f8a5e2d01d02f52e2e5cb843f17212c260ad815d1785145e2f58b8a858f20343c54251842e0242086c6b50852109476f410b84a20242083d087058e042c0838171021a156c2af86c50d822f5c5e942c7858e145c2dd85e908562c245cd8b9d04122f12584c2c7021a041c0b8855f0ab6042c28b85bb0bd210ac810849f0d8a1b0435b821916120c7414082a51e3e160425a8b911676083c7ed4b09858e042c28b85bb0bd210ac5848bc48a2f042c0838171021a156c2af82c70d8a1b0428b85e90856414c8288bd720c5414e5828bc4a0a3156c2af86c50cf619bc36086b704360c6418e8581065612e41584bc58216041c0b8810d0abe127c1638bbb1ee22cdc5d6c0b702b21c4e0418f5d01d5145e08682c307b2042e16387130216145c2dd8b9b177d1c56041870b0e1e202c3fd86f50f06179e02280050729145e08587132119042e389810702e204342ad85610abe127c163842707662eb481085e70bd22e6c5c68b9d041e194422d87a30eda1c54041810b0a2d179e11385e6975b1c4c0838171021a156c2b0855f093e0b1c79389df8766179c1148bc48e270b1c5d689df0e253c7e08286b702a23e945b382a50639277e5d6821902e2041c086855b176a40842b0855f093e0b1c35b84270766179c2f489df177a2e4c18e820f16d60a0415281511fb62cf24efc2c7021a041c0b8855f093e156c2b08bad04320ecc2f385e9084e1b1436086b50d6e0d0c1ca877f0f06202c3fd87990e1e11541fb83db1e3e020c08589df1f5313ec2c04f1fa042083c57f8e7581560f5a2f3c4270d6a192c32685e69cd71ad41f84bad821a0e4416182888bcf0e64735845a821b0b1c083843f088604345dd85e7173e2e6c5d5c1b116fd179e0b8808f0d6e0b1c083843f175604361638107088604345df85e717462e6c567c1b11705179e0b8808f0d6e0b1c0868bbf06320cac5d8410d858e041c22185e908761b0436186b5159e043433185e717362ef45ce85eb0ca22b0a2f3c1070886043416385e9159e083c21d84230d6a1adc48a85eb1f52020c08589f8821b0b1c083843b1cea04345de8f1f1759043608682c7020e110c2f485e7159d043673a81070876023c16381710d6e04240869051177a0c7418c8281054a0c7c5b5901f1679414621182c7020e110c2f48acf041e042c81ac0831f531c3c3fd878321552b3e0838443058e2b3c73a902117362e32778c20904262dd2567c2c71cea40845678b8c9ceb041c221843f05112f1e8118b9296330a1c586c5eb13450b1e84382c687af08640484345961a0f5c5ca42c7868a0f541638bc716323ea45efc42b0b76))) (q (ReplayFast.packedGroup 6 0x1adc086817104020c640838b47040a3fb45a54445821a05c435a86b7050a047c00a8f75088a06940868ffb0bca0c5c48a81b11f6d179622281a507b210b47d144459ff606940868285059608841148915062e2b242f58f3a85971adc0b8811f01623cb40908f05021a0c6418e831f0502020c385870f10161fec39b872302ea03a45964285888a0696086810702e219ec33786b704360c6418e832b1fea0ac2086c10702e21ad435b810d034a2d3c5ce8ff71e0a047c4f08015002e02c41658bbd1d460fc41f78bbb011e108c21e843b07e6077414285e91786058458e42cb834a3fec1658b7b20422e342f585bb0bd1145604182ff8e1e1fec391908f01d10b2e0868bc1034b043408381710d6a0bfc75185e520421c042dd81a500f60204828843b0abe39ac1f68b7f093e0cf41a583f31e0a12e45a58b5316b614541ca8b570efe39a458d41a58d6a3a8c1ea810702e219bc36086c30d6e19e40d28b391eda2d4c04f8f05023e005c1f883ef084610ec1f9808317a6198c76f84d70e1619444058aad0f32151c22c41a58d6a3a8c0b8866f0d6e19e437082cb1e5a047c4f08017016202ec1f883ef084610ec1f984d7034a2b2c58ec0830e161c3c40587fb0f321c8c58d8b3f20ae2f8a58dc3b3160b194422b4acb96522f94010900e834b04847fd8ba516663f6c58e8b891746069401083b3037640e44c3806f16050b2e083817116962cac5ad809f086a020c385870f10161fec3cc8783059639ac19e834b16a20ebc1ca849f0956157c5ac46e1820e05c47828b4b16b6027c21a80830e161c3c40587fb0f321e0c1658e6b002e0cf41a58b51075e40ea165c10716b610d45a5809f08762d5c1658b588bcb043435a82ff1d460f542f28bab1ed9179608682ff0bca3c9a2f6c4ab138117960838171087a39ac00b8edb21110bfe7fd82ff0dc240843758f05214e0bfc37090210dd61adc0b8811f017602c400b8015021a278478290930bca17b45e88b3d16460084565808317be2f6a565c70b0e1e202c3fd86f50e46011407580e90752127c1408b048bdb0bfc37090210dd61adc0b8811f017602c400b8015021a278478290930bca2b2c2f6808295973fec8108b1f0e161c3c40587fb0dea1c8c56585eb17222c6c7e080210502011407583a9093e2c160d7808f074d2b2e2e08bd88dc304342228f0516fe04342f286e11e763db2370c2ff160a043422286e1159617b621885ec95973f8c0ef86b702e2047c0588f2d0242278478280830e161c3c40587fb0dfe1c8c56581b1214201640f98afc95972ccc83f8b748dc31adc0b8811f01623c1478f8f628bcb0bfc0868ffb0dc240843758f0513c2245485386eb0d6e05c408f80bb21260e447c78acb16460084041870b10161bd42f280449597424c041870b10161cdc37a8ffb0d6e05c408f80bb1e5a048456585eb16e22cbe1918174963f422c5a1491597422e242f58ba68dc304342228f0516fe043417f8b05088a1adc0b8811f016200543378f0513c20e447c786790dc224542af855b09a613ec44583b30bca3e0c5c1491585fe2c1408684451e0a278435b8171023e005405886e107223e3c041870f0ff61c8c59782ff021a2c142228f050d6e05c408f80b113c20e447c781b11ffe2ccc7ed8fb48dc31ad435b808f03ba3d7217fc5bb05fe428c17f810d1e910bfe2dd82ff163e3c145bf810d13c22cec11186e112292dfe0af815516591b861a1842d09521adc0b8811f01623c14041870d0e1e20343fd86e10e462b245bf8b2f965e3ecc0754b7f8d6e05c408f80bb016205fc006802103622c7259dc6b702e2047c05d8017001e1ad432580910baa17340498b3b0abe156c7f8838b20aa222a59dc4a9020e414448a842d206a423258fc5bb021a1116083908885ff043408381710d6a1adc047842308861104843905105fe3c1408f8015016207743808445173e2cec041870f0ff61c8c0d880e9211e2dfa222c5bb08891c06858870117112b2e8438b1b172a008485e4445821a423408684a9210e414a17fc10708864144843844108462d2c5aa8b5716a6081c81a410d820e3fec0b886b50d6e043417f8b4f1fee17a408f8b1f002e111410785eb177a3a8c1f88bbb084610ec8438bbf17860ecc0b08ef8888b0bfc7bb821717190bfe08681710d8a1b0c35a844505fe408410c871f0dd60fb41f88acb07ad0bfe222810702e21ad435b8ef305fe3a8c1f88b53002e047a17fcef3021a2c142228ffb02e21adc5dc8f05023e1c7c058821705fe157c24f8f631ed617ac5c08b3d02fe0a1c83980ec9ed73c145c98b3102be3c7a7b1cb4317322e1c0af828702fe41cc85442ff842e1adc0b8811f01623c14083905105fe3c7c7e38b81167a05fc14390749e3f1adc0b8811f01623c147fd84310bd62dcc598828701d21c943f48711010602745af42ff820e414435b8171023e02c47828be72152421439287e90e220bfc0414bb9a0461baa38fc6c50d6e4172375c1072149111608681071ff61ad42228bb920a23d8c81090930e3e3c7c5ca85eb0dd51c7e7b58f050d6e05c408f801501622ee421190150502421c5f1871f167d3e9e598901f16bd3dae0838b569ec7041c2228bb920a2023c08681710d6a1adc5828ef316ae3c1408f8015016207747d390871eb92ee604781071ff605c435a86b71772) (q (ReplayFast.packedGroup 6 0x1b0402a8339034a06e436186b703fe2c94145851916de2754587428b8a322e92086c28b00aa043436286c1060602a401585190e3e2e12392c4251f61012e1d4804a8517015408684a90d8a1b0418180a900560a2c38fc4430bdb156c2af858109f6012a145c0a902b62c94164817f0e3e1c34406872d0e9e06fc0ef8f950bda048408780b705151c7e3758ba316da2f8c05190788dd7109404180a7014a2d8a2f6c02b01521b1433786c30cf23e5403a81471f26105c05c83cd07863bf2181c6c100aa0ce4362867b0cde1b0c20e81490606110c2f2c55b0abe160425c8445856a1112181c5e50d821b142be8b8915fe2d7c5cb8b9507ee0c8c2b38a0a821b12a40ad807b15b62bac56e8adf014e109404187110fd21da40ad807b0d8a1b0456c81a50646110c2ad855f2086160414384b915a9015602a807b05122b5a02ac055021a0c0a1efcbbf177a1b1436186b5160e10740a483f7024a2482181c07b15c60b160428eec851300bc753410d8cf619bc1448b810bda0a2403d8ae900aa022c35a86b702da0b14164810d17250b161818bdc8513408c02a867b0cde0a2415a86eb07be0b1404284450056070a375cf2500a917b615a8b3d178e0a1c35b8f7c8ab3021403d8f0915b9111636286c30d6e10740a485ed05921114375828717062d742ac8afc8dd71adc5968b3f0ab22bda2f6cb9516be2dcc57f8b3107ee049414388ea8bcb0b2428c86b7161e2dbc5f18559824a0fdc47944458d6a1adc4d183db13410f7e3378055011a0b0c5e6432185922c32162c07b15ba0b242f6428980aa0234161808b0d6a1adc0b681a50dd6043483e8b9683870f24026410d83ba02b408641a580f6156202ad02300a904360088048820f3e6402e40558cee19bc02a8107214a056c0ac8b09088a2cda083c107169e0b148284107858a2c2202ac6c50d82041c08690a503860a2402a81a51e1a0e4419041a5887e179202ac67b0cde0ad435b82c900aa2e047d78b3c80ab19ec33782b5034a0e4416485ed015a015438e82870df22d0a02ac2c90d6a1adc4d183dd0a322c7c2f583df016e2e1c5f38acd02fe157c24f828301e21c9439187e90ff61ba43a8872f001a06fc087801d00aa077c090807116210a2608682888e3b1be45c345ed80f61ad435b8adb15aa2c6457841c3821a429414483911e9e2cd2086c67b0cde041c15a807b043a070c5a78ad7015a04345a38b2b050e19bc33c82c516a6135c2f68b588387041c2dc81a5058a070c1eccbbd068b14645e141c3858a0b0c211828b038602dc5c08bd117ba0f641a241c3884614641458b8516de2f5c05b8287014a3d6a086c4410121041e083810d214a0a247b8839106423dc41c890a50592070c37c83031dbd070e7b8839103851bae16486b50d6e3d9428c8be68bcb17945de909917b9179628c8bc30df22f9a222cf710b9504360d2844516ae2d14052810d0585111616181a5088604341ec851916de02945eb43d997b602945b5428580f62b640528aea820f2e4c0838b99086201ec56e80ad169206945af828507b2020c04b8f0915fd0f665cc84310e1e1fec3c18b251ee2157c5c882ff893e3dfa142cb5f17262e6421881a5050a020c0528b94850b2e64218807b15ba02b438787fb0f0614645c58343172a0e5c1d483ab171e01460188050820f0b0c2218106837300ac7dd41a5834a08341058b7a834b2c845c6410d8886108c041870f0e221fec3f487430ed2041c086808902e3087482c410d88860434140808900f603ec00780490ab1043618f810d20863f145a3410d9f8a2dea083cb93164a2d2203dc6b702e20434083807b044a0c6418e831f05020a940d282851f4a06e421d871e850b01ec7f4810c834b043403d81710d6e089418e82931fbe01ec81085bb0dd501ee08681710d6a1adc03d8285023e005c1f8808f08760c6418e831f050206e203dc10d02e21ad435b8285023e00547ba82851e0a043403d81a5062d0b2e06781bd8fd21c720d2c1071ff63f3c2f58fcc80f704340b881a5020e01ec17886b704520c6418e831f05023dcc0dc84430ab6157c1ec8561093e277c56741b98d6e05c408f80b11e5a048478281070372407c0b08b6e83732cb40ab8b40820f043484381b91fd204340839087037205c435b8225063a0a941408319063e40840de8f2d023e0bfc38f8121016210f47d3820f062d06f60b8810d210e17940dcc10702e21ad435b81a5050a047c00b83f1011e108c21e8ef10595041e843810d088a05c435b8225063a0a94149831920421b043bf833b0d6e041c0b8811f01623cb4090810d1fae0c741408319063e3fec36286c10e3e3e9c0a6820f037a06e418b883b088601bc127857d10ba219c7ee8860820f1adc08681710632041c7fd86b50dd62d2410181bd1696278475f864a93c32d5c5a28b2b0d8a19bc36086b70cf2110c2208b5909ae15f44f88b528eff043422281710d6e089418e829306321b043bf833b05ff1adc0b8811f016200547968121021a089418e82a50e3e02242118f3301060bfc596477f821a11140b885e58d6e089418e8293020e2d32222c10d0cf619bc22285e51e0a2784370d02d20de0cac15845e5813a041c5a24445821a05c433d866f0d6a1adc222820106320c7418f82810bca3c14796811f0562048400a80b1065607745da8fa68bcb) (ReplayFast.packedGroup 6 0xd140d2830120421c04360833900aa0c84782807b15be3d5456a8ad902be0c8c1ee8ad301660f7c0b48aef085e020c385870f10161fec39b87231e4205ea1efc07b1e0a2b54796812102ea1cec39e87fb0fd21c8c38880eb0106127c211842f0abe2bba1eec07b15ba2b7c3618fe115a207fc0f189648603015403d830107b30c84571430180aa01ec180834586422ba2180c055034a0c04190c3d9068a1b140248fbb010a0c821ecc0bb200e3b6a180cffb07ba12a4782807b15b62b7c7aa8ad5050e057c041870f0ff61c8c7ea82ff816603a20d2c0550602069402a8f050cf619bc17f82af20090bfe0d2805505fe3fec80a8011002a3b6c0428049034a408403d8ae915ba16ec2f58af085ff0f6405682ff00a90f660d2805500f62ba42dd8af100f6408456e85eb0862083456c815504322bac14280830e1a20343a7878b056e40a40ef81c100160f841fb901915a10e4e03d8ae0834b01540d2830180f60c045714345805a1b1435b900c8643053479641a580aa0694180c0ad05ff1b1435b80491e12003c016900a834b3fec782807b15b62ba456c8ad504220554143810d15e217ac8118adc821b01ec35a86b7043a2bac142842501061c3c3fd8743035205f40bf81dd15b9015602a9021021a4294113807b1fa62b5a086c10d177a01548108b8d0b7617a42f58b6700f62b8c0dc83de821b1b04086833900aa408435b81a517422dac5c98323060108ae0c081a0834b015408686c106720694810822b068a0b2417f832100921b1436080850112157c2ad858109f6013a1a2c6c10d86198c3a88b8886432c9428c82c9174a2dbc191855885ff1b1436186b50d6e00b40158f9100622c5420f88fb07b623ca115c5bb00a90696810807b15be16ec222410d821a01ec1448ae2821b069402a810d051208aa145c3a109a508ae810807b15e21be456e410d821a015410c86b50886413a0d2c07b05122ba2086c289034901560868b5500aa2d3c2548b4b0d820ce45a2832304560a2c5ad8b4b0d821b0c33186eb16ad0a2e5a78ffb07ba028c0aa80830e1e1fec3c1828b0146055419186b50d6e09140ef82ff1cae2d2217fc07b15ae3fec35b81bb03c6276c57c80a913410a2e22186b50c9a192c04585b90abe0bfc5a9422b80aa04345a786c106722d2c5a2832316b22d1403d8ad716aa3fec36286c10d862d5c2be856707b6282c0dc841c821b043402a8bbd16ce05441458fe707b22ea45ce8b6716f617a436083390d861ad435b866306423cfc045808f04550c86051820501061c34406874f0d6a2e340bf85eb14620702145cba905160d12181c02f00990a2e22186c1067201ec57186b50456022c042864b005e219a115c6c50cf619bc360855b0abe160427e84b9056a0afa086c10d00aa12a433d866f0d820ce4115828b17022e845b5832301460c0c5ee816d056a17b459e428b8456022c02a810d051605b436f867b0cde0ad4360833909521ad435b83930bca2d745af8b71165a0a1c19045e582b60c8c0518fef07ba2c7c04187110fd21da42f285eb16e617b614389ac8bcb056c5c38b99050e410a1c9c6b50d6e245481f9066851701541c9828a8ab31ad435b89d90a3217ac5f3422b8d82015419c810d095201ec362822b15d22e845b5832301461dfc1818bdd0bda2dac3628b0b02921562181cb6b02b61adc842808313ba1c2c084880b0e6e05e42b38bda84571b0402a8339021a08ac18183930bca1c7403d81b915b11c7625483230e3a2e1c36086c30cc61bac5c1471d8d8a1b0438e85ed02b6028c21880830e1e1fec3c1832300f61c942af849f05062b547b88f7f15cd1c9603d86b50d6e023c0ec81df0eb91c7603d86c50d822bc42f6c02b015217b435a86b70fed17962a284a902b61b140a486df011e156c2af8561093e17945ae8b71207a2bec04c808305061c3c59687fb1ee21e0c7bf8b688bcb056c19180a30e3a2bf409285e48e3b056c2f28125162210c4141808315ee1c3c7cf87fb06861e0c1cd45e58d6a1cb21c9c055072606e40d243938d820ce43628149072614645b74393864614642ac8b0e860712a45ba8b631ede14645d2872f02b62c0c04b80830e1e1fec3c186df011e157c24f828316663dc47c0422b8d82015419c810d0952056c361822b07260c0c22285e50152024421f86630ea20b244ea87250e1a20343a788eb02fe1c72475c0a900561b1436181bf03be01d473784168ea32e645af8b9506461bae3288a368bcb015408686c106720e4c36286c30d6e07fc0a4875111d6015408686c106720e4c36281490ea20c0c33d866f0bca05fc254815b087e268c406870d0dd627567938bd293470b243a786f9037e078c588475196be3ee457f4559824a243a222c07b0d6a1adc5788add15b217ac1648bb687271ad435b8915207e27e2086c6b5021a088c1c9410d80aa0434222807b15d21ad4046808b0c960214360833916d626843a844458d6a0434046808b0c96021402a867b0cde1b0419c830302da0ad422285590592268403d86b715b62b7c56c8ad506460a1c4cf49a18056219a222c67b0cde0434181816d088923ae5ae89d515f9219e2ea804c821b0154086877f97260b245d086c106722dac19186b713b91d465c98ba10d861adc840472f80f606e456f472d82f2243439e83dd20111c7e38880828607))))) (q (q (q (ReplayFast.packedGroup 6 0x2066014881897cb08840484be39d4613545efc61d0bf92f7611281ae8e330eec23b871900892f6e16a831497b302cc05b8c728e331c640684bd7816604ac0ac810f20d203aa5e9c03d00352f462c98bcf8d361a0a5e6c20d02fe0a1c7f981a897930224043864a978f0934315806703fd2f0e25e8bc182ca03040814bbf82a63d8407741fb83f6097e055807484af097c0438256977b0c1413682da97771504037814c9773086c18e4bb791ea0bac4e84bb588c2136c23d4bab8da61b325d3c5370d992e9629b8b46974714dc24a4ba18176045a5cfc37509392e76110831a97331864366438f8d9e1b321c2c38500260e3a5cbc72d0de2195a5cac037081a0d2c1c34b938f5a1d3a5c8c6d10d992e3e291856e971b1e9c3eb859f0cd211e25c5c37f09352e2634e84d6970f119c24c4b8586f612725c1c6d50b012e0639687a30be52dfe233849696f7073c1704b7596d611ea5b9c6d50d992dc62c585fa96df1b6419b4b6d8f9615b25b5c7ad100e1a825b4c7a908f52d9e110831896c71b5c3664b5f86ba167a5aec0df0935163e2c7858d003509261ae8420821709240854b458a4a2d123b8c771064d2d6e40086a496b3073c2fe4b57a0221a825aac1cf05b52d4e0e78b5184ce0b6a5a7c18303ad2d3681887bd169720043504b498b0a17ca5a3c6d90d992d16231851e9687088416b8fe4968310c43df4b3f8692427a59ec03700e52cee1f683f1069639e259ccfa10f012cde0508095013e32e23f0c4ab0fc23a5407842ff804a025c59a82ff1ea61bfa59ac12f00b10bf62c885fa821b081c1918ff9021a0bf2599c53b02992cc601183af165b0e5c8318044965700ac039457f82ca030408b441f8c56107a2bcc57f0d9215e2594c0c704ce045a592c0ad0e452c8e0b280fa9643057c83f4b1f834209a413f4b1d8692132451847fb841605fc3fd4b1b8136009c1ff805c9597186c5654b19805e0f44026455d82de15721a2c59906892c5658a84290866388258ace2d084e388a2e3c0bd017e170c2e38682962314fc366435586aa0d4c3414b0f841a3ce2586c539082d2c2e233849496130cc43664b07878e0132581c2590dae0cda57fc42b084e37dc2dc8dec95fb10a43df4afb82d6024257cc01f07720ffc0228af7a06e016a578c16d01f52bbe2d7838c95db18742ff4aeb801e0122574cf531e690c4e0b5821b06560a541894ae7843a197412c4ae58c461b32571c53d0d992b86164820d034a1d34570800703892b86164815b021d2b7e184809095bb07e42ff867f04fd2b6e0b78acc95b313dc2338ed695af15ac22a4ad5867e0e52569c63f01212b460bb805b1f421ce2567c7f707152b361148e809597162c2ff4ac98c3217fa518c43f074d27e60b7855e93e30ffc02d49e1879e013a4efc53d092d276e2b5817693ab0f041d349a3810e021418c41fd83fa1b324d0c349070d245600c838891e716a40d048eb9d1a068240ec7bf1e69206e3df9090903311dc06848178c1a1d0a40ac2290631204e1a483c1071520463cc8454901f1874366480d9d1e167a405c7030e36033a401c34907151fee02c870703811fde1a7834d0d051fd601a81fd082a01d23f6c22906351fae1e48302856703f434e82ac85570aac33a82b28fd310b481a47e581422f223f1c4291ef10a0e10882828fc310bc7bd47db816a411a3ecc6b71d590bfe0a982fe8fa7054c07547d1884e426a2d1c6870b451f1e2268e3688ff1a2423f447d8d1211f223dc68908f51a8e34286a28d4f1a1435344798d1211e23e2c2e91c69169634385a48b3f1a1c2cf45a18d0e16823e1c8030fb11d0e40987428f23204c3c8475790261d5a39ac8130e691b963fd86e48f671fec3d9471b8ff61c6a3dfc80b179d1b7640586dc8eeb202c3f247738eea1dca3adc7750eb51ede3e987d08f6b1f4c3df47ad8fa61eb23cbc7d30f2d1e8e3fa87e28f2b1fd43ca478b8fea1f6a3c1c81d0fc11db63b687ec8eff1db43e3477d8eda1eda3bcc76d0f451dae3b6877c85df1f1417747698f8a1faa3b2c7e90f851d763f487b48e7b1fa439e4751901a1de235fc81b0d7d1d3e40c86be8e87204435f472f901e1afa396c8170d7d1ba640a86be85df1d94177400d8dd20032372c6e500191b7636e800c8e5702dc7a143d982a20f62392c53f1d91063634a818c8e4700f473745fd8d6a17f216ec6b705b917fe35a85fe8c031ad430045fb8d6a17ea16dc6b705b5020e1ea80828e3b056c82846e780f61b9a388c3511d111c3e0178e708e1b01ec578470b80f62bba380c07b15d91be603d8aea8dd701ec57446e180f62b9a36fc07b15c917b603d8ade8bd301ec56e45e580f62b6a2acc07b15b1145e03d8ad4895301ec569444580f62b421efc07b15ad0f7603d8ae287b302d4091810e868b165c00d43218db2392a18bc0b9200e03ea180c5af071104363e2876a8107015433d866f01063c143704083a0463fec02a80832002043402a821b0d6e3c9418e410d8a2e0c5a041c10d010602b433d8f4d04fd04361c98083a0460a24140810d00aa1adc10d832b063205bc04290611f4a01ec56d8aef15ba10bc105817f04aa077c0e0874f101a1c341428082821b408c08641a590161caa086c05520c23e94144807b15b62b7410585eb021a2bc202ac055034a0c841c941a580aa01ec1ec805500f6) (ReplayFast.packedGroup 6 0x1f3435350cd900e390a865c03d084143261bc8420a18f1dc435250c5849e414a861c4e709d22972860c7ff0d41293e27384e909b6293a85fc4e709b621fa85ec4e311391c1e21887068473080c11c4f958a763e52087c207021d2c3e0ad8b0ea11700a4845506f814241ba395c09d0e552b4604b8ad08bcf02842f350bb813a05da5e6c15f17993bc62148ef08fc305843f047e981421fa283cc60720f104e617381389ef3181c7bc50b9886a0e624f8c09b13e12cd60128b3495f3026c57c5033841a40ca3f1c0a50fc53f161078fc4a073007c81c4f398a6e3ce2833c03d20cd41460b49050a16f05a408c503f815640fa7f9c0251fe52fee2a08bfa99eb1b5c67a50b38c0e39c27d7c0c11f5d42c60b787ec976b14ac5da4b2381822c8a854c0ad03853a1e03d8e86a14f1adc08e80170d6a046c04683f102ce01525b8c61b16e13d263688f48a14b05a47224ebb8bee3aea72ac21f1ca9428e334851ea143110c84fc2230121426e21f84b5167d4266226856c83d71d640f5509184da0ab2846c4f70929422e23b80d2a11318342cf4e239c4617f2843c6571c5a1a9a842c6f50089420613382dca0ff110c83ec16f0ab52ede5db82e305ce2412483c2e305ce241a83dc93105ce27ca83cc3651ce134d669a90790c1e183453d50799a6a2ae43098a829a6b1814304860714f93296415882709d620da3b0cca50ec234d283ac537092d41ce17081ef0fb12b360548acca0df0ef42b5845a965702a45955069805a39ea833c1ef20c316bc82ec1830341416e0b48ba0827314a409c50598d061fdc82ac5950035414e36b86629d670624759472b82b22ba439550518876156a827c61d0b2e0f9c2fd50478a761b547ee504381720a4407d503f83e240f601b8070a07702b458c50378606013c0448013074d40d6309859ea053184c72950238a82053280fc53d0935404e1d58c6aa02314942318478a01f18343294ad1804a2b42806c6b10bc11bbe37786a697cf2f9c2b84f0d82a6028c38941bf837e1d4c786500b86560c6a652c12f02463292804c55b099d40063138e5e9fff19cc34082b49c07140c2f04df59c0637d42f58dae9fef058482b4ff5847a0ba41944ff3825e025c02d4ff18d3a0ad2568c12f15a13fbe60c8c1f0756306a617c205185d30361d58c0c985f082c6174c299852309c1d58c2a9fdb20143534fe98b5e06827f3c6ed08b13f960dd8e3c8de71bcc3534fe38d1a1a827f0c3b31bf13f7e1de8dee9fbb18943664fdb8b5a17827eac0830dd5319e63383f917e9361e2928d869fa735941d98d609ae335c41d98d729f9f161430385a09f9b19f433884d29f8f1b5c7c74d318a7a2dfa656c3af1bcd32866508d31025632b2650c12f024632825c5c4670a7a2e2a5fdc62b00de10823fcc53f0ff12fe62ad870a97db2fac5fd8be9024a2fe25f5cbeb17da04ac6084beb825e048c5f54fc19bc6310a7ddc6150b4933d6127833a97ff0ecc1dc8cf497fb2ffc1d58bfc9bc70ecc1dc8de29f732ce402d4fb788c211e2598c33f16613ece3a883669f6307bc12a45e78df61e141d985e69f5f059425e80fc9f4f0cfc1d683948eab00ac3aa4eff80623bfa7d2c0130032390424c478d881a1cce1a583e88e63062c0d7470787c218d43b4878c821f0b240f18731021e000400387068e631ccc39887530e0a40cc00180588e0f080c38340f182b202dc0784fa382c23fe27cfc46d1e430d6434147558152013211cc5eb02fe08e40e087551f361db482582430c6908e611d82391e4218d27ccc7710d4d3e560a48b330176047a7c9c6830beb10f42fa835907d53e4607e82b49f1f1adc3664f8388ce3e0634e86829ee7184c7b94f7f805a013a7bec46907113dee2828ed69ef30d8c7384f778a7615f27b9c3610b3d3dc61b18b8c9edf1b2c0a48147006601d27b6c72d0f2a10227b5c69d09993d96315806f03fd3d8e30a82e9046e07b27b0cd851b2617ac6cd47f18f861fc268acd151b120a1c6dc4f5d8a721b644074c958896194a27fc4ff1e4932467ae8c9507ea32427aec3f707f2347a7a7c68104fd3d2627e8f249e871eb423c4f3f8c421b3279dc5410839333e66d8ccf024a31f279cc50109293cd62c2868f1ca53cce36581fe85171a641454f2d8a6e13d45bf4f278c723c863b48ff8859b1a141664db38d0a404a6c3c46308f5344e0dd83db1b66344c1438d869a5b151428e4cdd8b621a0a3f9c7f30e5932a62c285a0859b0b941664c9d993a3c8466e812b1951327664e8d2c8dbb05fc36e4f258d2a1aca651c12f0246328a5b4cb690dd12e4e5c9847899a31a145ab4c9d99a204bc64e4f218246049463f4761825632c2166c60b03761cbc3b082cc8323063c0c886829e3f1a0c0c882e08f9738ec27185470f761f2c2b74f0d84063fe2784c34d08ce2bba77ec42f0f7d3be610881631f113bce04c80a317d93bc62b1854e9dbf02ac0f880749bd337a41dc8df89d93085c0f78ec583060752756c01717a239040724e8f8b4a3a2672886a29d0314ec27a84671d8939c62c2859e9cdf00f45674e6987ee0fd46404e578d0a1a9417490109c6f0ba411e8e629c6b1954716c6f11009388e300861d07d1388600f83f700b51c1e0f187069a430ef41dc8d208e0f016438381be9bef056405b810e9bdb086c12a4cb984360c6a5f3c7b70e9d)) (q (ReplayFast.packedGroup 6 0x100a866c89b2336222a75dc6b71d75430e8d4887ca10f46ac4404ec38c1644a25a6c68d169938a61788b508c4308f43104d6f88da398253bc241210d26261749172836b17440da462185d21cbc73187b905e23b0c8c8424388760fb20dac621036a173c4c48d6f15662a8452f824321862a1c1af90110f5a43320f4c1b703d118860da85cf158906d62e789891ade233c31091230dae38a4121898d14aa2a5c55a823b09d61a9c84387ff100a1e9c3a59011077206d2177c46d0d05090e6b7862722461b5c53b8e29063e048416091a5089e13b429186850d4e421c3ff8805100e08cc11d82430e861bc43db82ef21de15b421b854b1ff1469636b88cc94ef15041338a4b09d21a9c3ff87a70f7629da310c5cf1312233c6b7862114f2295454b83db06be13ac8088a530f5a0414403911d16b71a944e24621a2ce35bc87885cf1312233c31088a92336226a310d16704ce1adc5258973148213a48cc8a610dae188436687d90282041413f9191056e1ef45ad89b2a3331134875c23b210d3b0e08290809313173c4c49123154f173436d4a77a0220d7420b87d907aa43aa4c4cd6f154e2a5c55389890b9e2adc4c68a2905d229da553cd6f115235bc8788aa708c6459c5438a5f234a466428c8ec2954f1a246b790f10b9e459c8d3919b14222a2c4bf82e9154d469e3448a63234e2a9a8d7c2b91da146b613387d8a357137445551a989c222728d3ca0505d225ca8d2c4630d120fcc1af84e708f2294c3d6916707b61d3c51a82e913313b0e1af844909ce3b0c80851a39d660a4c16d4b9d85c22e7416e51a1847a19528cfc43b07d54676082814696af199c5ab516f830645ba878c52521e1466e23183db2333139c1af844908f2100c3ca87aaa32f08f4194519588c6391a8c9ca8b07b62b128c8c4631c9143c6291852714cd2a9e2929167154d43662c48bce954f1d0c53b87ff21e129de2928a55154e13ac8964989931218243058976931329dc30b8988954f29e41af8a54952b13a42758880951b3a8c2664a4f952e13b45254a45948a2852524c2370649291627689fe948729145278a431491294e29290d8949b45dc16d4a45948a29345294a45951a2a542728a44949b137c2758a4c94a7294c26e8aa69523365c62481b11b85292654884e11491463e88e8305022203f41554d6fa3120e0c1b9853f01c2065c6b7518d8a2212528c5c0ab04b14626070853f0936461e234918588d639828c1c7bb0a3d46068bb82dca2ff138c276887ea2fb044c754517b9102139445551798112155a6b7c1470226006a6b5cd6b1c2215ac6b74d6b8aca158c6b54d6d9ada383c2b38e12a2ef09cc13a801aa2eb023c0448258a1ef3a8c1f690f709ad45ce2a38e5ca2e30f6c5b6516f842e075a4dec68d0d1e26f275dc2db1d761a0a8b6c0d11e2205da8b5c72f0f7239228b3d16722d31824305897ea2cf266430b8a869c5338a4305860513352db62a38b6d1c7525ee4bd86090c1618144be4f91860a09b47c8516588ce13e424a516388820e9a16fc08b02de0b7a891c62722612af655e8365150d38a6561861113312a0e35b801b04e641624cacbbd060a448a4bdc97b1506185c4ca4ab986960fba4bdc60f0c2225ea4c7cab90c2218344c749c98d1e272255ccab90c2a265270ec0fb09ad31ae70e8e29075e31aa8b0c9990c2a2af249ac9350c2a237a8aac6b722a93a2e34d8e8aa2bf3acc16d51538cfa19cc8a9515d8a7a01ac1c084209d530b8475482dca2b7148c8ad4fc78c4614f47e3515b8a4e29e28accd950362311a8abc4ed229e1682484c523121145561368f82a2a706ac2e5515186ba126a8a7ce510d4145361a5914b80760e228a4c6990d05451e303860b11b9449e3039126a28b451453c853512654516296852f1249450e01e8039093545062938a70a18b189486249298a4614a44944e8986360b6a738c6071d1239c289fc6150e8544f61b1913b9e8639c289cc3631ef23d0e7a187dca26f14ec89ac11905c13b4e2a08ed297270d945c9513389ce0d8c23c51318d6e397a897c03d071544b62318b92a2570d945c6512985d21d3a893c60b12bd2d260db8b4888ff11fc3ee51258d360ac25c9c6891725448e7599090a2430bc416d511f806a01e283cd0790dd13c861ab8f20a237181c88d50798f8641e288ec26d060a0b7253dca7b0c2a184c4bd4a7b931e185c53d511b8c1618244bc491d887a172a48dc91d2236246c2968928a23714bc29a8a66923b14c429585331239446601a8072920b281c29a890494ff18243038a7e88ff1eb423f51178d1a288a88ac2f10649444e21e8662a2231adc1368bd0a21f0d4421c83eaa21b09b418882daa2170b6c884c1670231441e2c286071d6944161148662a2071a4c2e5510181120fc287fc173116d43f634c85caa1f7023418d50f982e620ca5aec53d07022d7287bc08d01f52db63dd8b6ca1eb183487050f3802a047a878c4e90d4d43be2278652a1db11b400d4b498c0e2d22875c105168943a63d687dc820f009408350e7855e43960b280c102311e9671d87a51769438e3db8570a1c31d0c3ff86a6a1bf3e7c1f84a4389c613b452150dd803609d486dc46f0d0543662318b4521af1e9423c4b8988de03dc5c450d5971a1ffa869c0a7103543464138de99bd231223e4c7b90f91433e36a857c8f9b) (q (ReplayFast.packedGroup 6 0x1e8c0da8e370a761adc366862d139212741ba85e093931cbc13380e104fe06d44cbc50120191e8e0da87a30da2099c3dec0e123591e8e13380e10fb204448be81b51d0214ec35b86cd0c5a1e8c83a849d0aee11a41c0855f0036023c0c18e888f47099c070827f036a140c15f472f8f46457c4cb81b50f461cbc4e48aa10a4a118c5a587bd146a03345ba4a358db214ec0a381051a5a3dda4cbc7a30e5e265c8af81b50db214ec3e1852508c6181c8da913d0d1a26cc7d489c0932f457c4dd87c38d1e472a3d1c2670f861e8c55081b50daa46c453d8999146a0ba42928abd22591e8e3e18a5d036a1b548d889970f46181c1748a6f0a4a44b41b185d5148129be303853120f1265e0da86d52362265a52ec7c30e5e06d450f89850daa46c48a082e90daa46c42c286070d0e3b0c3da8a7107b62e040db82e1020a2d5c28f47c3931e1f0c39747a38f4625fa4cbc7a314211f0e4cb87c3236645ca3e1ca5d0f862b0c52e87c3133629743e18687036a3b0c17487b50dd22d2c34687d923be2ab427d91e28f8729bc3e1899894df06d45198463227a46d43468973130e13ec35387ff0f76479252ed1b3146928ce17491bd047a06dc89091b8932f46cc55047c385d21eb634390f48f532a4c3468b4c8e5f099c3e1872f223613f43d68a33132e118c3d48a5c94bf13ec5c14a5d94de2a7a519c7c30e5e13f452f87ad8f8613f4552472f8f8613f439747a988c614940da86d90a763ddc2c08545095e12dc27d8f1f14ba041486b472f8e5e2a942318525036a1b6429d8f770b02151425784b709f63c7c082851d0f7a1ea4808836314c51cbe8c78687036a2a943d6899714660ba4292872f225a1ee41b18a5d09f647963ec91e388c61494082851d0a8a15e23d6c1b523c22a9423187aca3c31b548d844fd836a1b4427e91dd8a7616028edc4fd0af5297e3d18a8a8f87297c46587c315261e8c53a47c38fb2041488d84650f861e8c44d47c394e239243e187bc94bf297c46742df82220b7a5cbc1b50daa14ec7c747ad933a28e48c78687036a14ec56385251d861eb43da847b019a051c0828b96a3370af419b51738a4a2a8252fca5f227714944544a5f836a297c29d86b7233606d434991da94bf1adc0da853b2336263c89d81b51542477451a899922e6297a86bc36321ae147289dc6b7036a14ec8cd898f227647848ee91df946e266c530917385d245ca89dc69323c206d429d913b020a4774231913d23be25ca8eec53b23b9477e231913d0bae118c3438a0523be3b0a8f0c6b7036a14ec8cd8aa30d2606d429d913b020a1a1c4c28a1f15263b0c23291df8f6a2e5e5cb851ea3bb1b442838580a3b744ec08886d1057a0cdc19d830704b23ddc5c9c0890abd29be292852714dd2a7e54f8a33150a0ba45c951d98a7e125a8cac4e3115906d68ca8267036943de12190f6a2d7149c8b551d78d321a0c82ac59320a947563118375082d474e745801a836b06d445f51d18d1e2d328e7c371093547362338b7f093613dc8e2c03d0712458600c81a0a0b31a6482c4fed8ef21cfa5a6c5850c0e394a0f5cfed0b4106d68e281b501c21f6408281eb169a14fc35b9161116a119c24d835d007a0684746868b1d1d472e30391b4969b138c5a651c989ee2dfa8e3c03d11d547160da9161115247140f551618c0e45828e2c8cb09d246ca8e1c7570edd457e133917d22bd47062368593229107ae0f588cea37f11b45e8518f8c2a181c4cb515f977a0c1415b8eb322be1a748c751bd8c2a46428ddd01b08a946e63438e62a32346443e24fed8f163fb28d9d1b30d4d06fe10181bea0f31a1c83c51b789be22aa8dac6a123671ffc3eb8ca8a363188c89851ad857e09fa51ec36506c628f271bc2b91c6d457e136915f212107ae0f588bea2fb00548be51ab8a4a2a5a866c06b20452ed613e814c94f7180c8988a7a83d707ac0da90cd1769465e27c8b7ea19b1a5436986b704ce0af439291ad04fe13fc09f80dd02820cec19b8f8f0436197c0d0862d04b20064044838b21be10625dac1eb04ce0af48d6827f020a033407088b520621ef43d48bb5115126262a0919a83d706d40f588c68c430d8c53841eb8c4206d40f5911b10f226243928523119a232c45485df21992626343889b1196213c4c488b49c6f038413f46218d0e06d40f5911b10f238dc39290f10e4a1a1c427889b119618844544e37836a07ac88d915b109e0ba48d581051c6e42020f5c1eb232b06d446341eb8a821adc8cd81eb119938de1788e36972f0f5411e82e90d0e1afc3ad81ed00a61cb43c590b306ba10620f5c541036a1adc8cd898f236221e4392884f04ce148c34382e9047a1d0c397876f0f72465c4548b97232a04141708149036e014c0f54b978d0e159c5cb498f931e18143058607132146c60da88c7235a04144278687234e148c8d5c72f0f7240c445a51a9a0622ab28d3c2e910f146962b38ddca337188c1c745f18b0a17c28c8d19119513c7e35b8f1f1d5146463ad87de83d70ba411e81ea8f871f0c65447f18fe2195a8b9c36322592d26070814c94a710ec2ab47ab887a3c841f847a387b60d948088a530f5604143d18b4905c126262328988a237446c53d513b8d6e3aa41708015003211c40c851078d0e441a874c365202243a42d2512986ca44ea891c4d109a610fc2ad50ef8896) (ReplayFast.packedGroup 6 0x259e308860f12cd26be347868d135d4a36007928ca52b0ecc44542cf84c60b3a949c01702314a460078118a51f05b4080528d802e0e225e2c153178a03a23b5c76b0e114a2e368858093b702944ed4d6d9ad635b210fc189043e06ba944cee3005e021c0245287811603ea8fec0c123f94a16115928384ca0adc01c827ea50321e445f817310712b5e1d88ad68adb10dc215856ca49f186c927527f817203fa93ec16b02012e3e2a38b8ea4f7109422b52798d0e33443328eb4a4ef0384768527588760fa2939c6810cea1342421c84709d2210a938c6b50c3a2eaa71bc2651c6d49be29e8420a227390424a463fa22618fc2fd526d88de134a935c2b71da149a61738742a4cf093c932c6d706714386342853505d64382546ce8515192aee01e91ec950b2aec3098a84a4c707440e381b4a4c3188c3158256960b029c582525f82c2128c8f5525d88663e9a92dc427094a3e9a92cc42d06860e5292bc56502ae42ea92ac0c1216d1c660108718a4a70cfc1d6925188ee0d9a927c58b0bf949366cb82871bbd492e2c88b58a4931d1c0d4524787aa17ea922c5f907d542662969098a487042481844ad88c212b20bac09d02ea3efc0224e2d9c5a1a8a5acc61f16b1179e21385e68f97148c3e54b158a8a2c52903c619240d107e037841e8be3181c2f851d58a7a4752920c6d91eed24a629289289def17e477b4acd82de2b3259ac0971669478e35b91e2a47f3a8c02a4ead80323ab257fc27305b504360aa810c95bb109457f441b83de2b7220cc41b0d96106291ec15323d52c5e1dc8b16a0d7179c1d98e930fa60024000906aa47700bc766513f8d0e44fa91cc6870e8548de1268247012148d629386e8a46700b402652318fae1692917c76d0c7548b61208e62a45700ec1c3522984d609fa3b8c7710d45489e0b9852f0add48965de830503de0ce2911c08b011a192a910c5fd1caa172a90fc0f70561435e79d90d6a43b0a5c341470786861c1a90dc6730cea032a90cc0a900e9043e04c810ea42f11ac08f518f8a7e463c00d46458c7a19140ee521584e2047a4e6c9cd1471484e00d811323010bbe34e82eea2f7067c8bd5211a1860532907c26517a10a7614e8682a4031904900866283cf06ec0f3505988ce416272cc5ed1cb21112906c37f0841482e2918b6ca4130dcc234849aa40f18f42fe50db8d32436a879d0f303a948160b782dca40714ac2b850278d9a409c0a451f9811e47e2900c217043a17f28ffc031009d47f60b280fc9e53022c79451fb85c625526f6c9a31bd947e604482549cb33c0c72c81e30bd127c601389f0a3ef060c0ed51f584ce09fa8f9c167023d47c632e833aa3df05240a691e301763f5c01d805523db0d2c00d51eb816603aa42fc4e910bd47a66d08c5d0362373a58ac42f1629479e142881aa3cb17ac0e051e38032005408f8f1d011a47867358054a3bf0d5c1f451bd85620ab40b580fca3733e046b7d0d71add29261748a48a36709f41c94b93810a2e4a4fec4ab175927364fe82f3139946c634290e09f0309947c042b385660aaa8d5c54107ce105a6e8cc3b1b9a0ebc6e84fd39fa6305a8c8d11307d9463e06c8113028d45fe17282e913b945ee73090bf22f545f634d8f3b0d0545ee06b827ea2e70084022515f8c2e07b2383c5eb0e0d45060a98712a27b0d2485f512da2fe45ea890c5232355445615890f5818a1a0a86bc69d21b5430e06b801aa17f09a4135801a9e7709bc79d507985221a0a7f8c4bf09661a0a7cac98d0a8e261a79dc27100353716333847896e7366462581b11b892a9617982e3218d2a5634e846f04e21a0a527c53b16e529165528a95149d289e83f855b0aaa05b47f84a1d8d020ab2500ca01140628742738a269403291427584e914012a965318aa509ce2ada76bcddf1b860c8c6b34ec3a17e430a744c547116934b60378f3a9a3f14ec5c84d1b817a02fc3414ca981921a0a20fc541083d302606184d29703018c7ca4b758c1e36ca3a6c74d0e6d2b7e1838ade96af187c35a8b4b8a762d1a59dc52522812b1601a807485bf1cbc16f81b5157b14ec26c8a338db2160216fc1b523c206d439784d9146628d416f826d1c6e1782519c8cb05be263c4278abd04da233443c852514652af65518a1f047a0ba465491910fbe06dc3b9911516a122be45184df115d0f8e1f18cfa85bf06d48f082de87c72cec1f18e84933b22a4275888a85bf0b7c4c788cb1e6a215a44ec99d157a13ac44e4abd90fe267626f84e514951e8e42184df108913f627e88a689bb22a444584dd116913f644484dd11650b7e3d182670e5e13640da8abd09fa15e4552854505be2e745628105133a1a1c29284630a3a1ed47618a38957b06d42bc82df0abe023c18d8a9f969e2d42549cd1f18120ecc68d4a7b89a62bc42664a6f8d1a2ab252ec68f139528d629d83751dae11a48ee86c7082e3a142bc49c98ca23f9a4cbc087010a0c6a397c72f036a14ec35b8e8104ce038413f87d90222272436c86cd029a28d43168415132e127251acfc71469272639781b513921b548d8826701c21f640888e81146b14ec0a680350a76053403a8b93219d2726133872f01c21f6408881b51d0214ec4e48a350abe15d4044849d029a00f452e8074946b27240da872f0af228d40da4a5d86ea3a8251ac5011d412726133872f01c2)))) (q (q (ReplayFast.packedGroup 6 0x5ec307853105d63e2410287f281e7010c63b931501e60b1282bc43320ae320a84ac0850605415e21b85158b7232320c8c19103b90b161438c7e81e7053c0b5816702de31c45ec90571915010e1628be9029e021404585bb0b8216fc6468c83086a010c638816b02ca31fc6398c75042a0274598904b1ff232047cd87690c72193407981af043e05f463c903303be08ec12c8c7a81e72bd40d582a301e62f4a021c5bb191a1704641843517d242540218c8b02de145463a4043990612ac646814f050203bc394878926b60e6c02180091eb60854107932f18fd1d961628be88a9f128492e854f0eca1e129aec53709354d6e25583988a2b022c9ad8be9013a31fc0c085c1190616ec6468215086a14546398169191612ac5df535b85023b8a9acc1ef04b1145605b814f011614529abc04917d14cbe9978c78a6ab10ec6455353884a0d041f05351990e086463d8227191a0804053842b0ca23c9a9a7c15f050e3e247da8f159f86001c0d440f183523c5407850d38ca2434a87ac0c321e94d3618f8996a6970cac858534981f631c29a3c4c9191541262149048a68b10ac643534398ee4d067a58c7ca67f02b4048533d82aa081c3df533b841a3e2299acc7d053231da5e9c7f717a54cce8cf80a5084a4cd463d933126661e747c4815502ae054c0a88c7f191631c463980c126764c4c82f8c88a677194464690e5166641fa99cc4430c954cd699a8c8b164a39a464080ad014a109481d80491912003c56b879d1f0a496492d849f18e24cde0b680fca66b2c9473480a5084a159c22a879d1f0a4964250903b19114cce212834321694cc6102820918ee16ec646519f8756320401883a9009d1f9e1958c7c8eeb040c638454d885632320dfd19f18ee029c3ba87990fce3e1421a83b3037e116a0f0c29918f906fe1d984350fa242ac1cc81bf190a15340f08c8a9f63085c7d852c988764b22997c21f265b0a4c63e532b8786014292acc87233f084c21a80a70ca206c45f48ea5191231d498983b10f3a1e847c28769072e0e6431a833d068606fc25085e3190a322c21d834707d5408e2138c8695e7029c64346378c6a0fcc2f183ea8be70f0c026434782a605446388c73204649520f0c42703c21f9c3ba8f850f320e5c582833f07e64a9464041e1829e082432880a7084e18d42f181e1072e3e143ce8b0508b60fcc2b0919f20a2005c639815b02b231fc63882a501f5078619e8e84837f082432880a7084e1d1440d87790eda116c31b852d06860cfc1a3800b014e109c5798609080e1e3c3ca87830e5a17cc0f0824505c606fa994c7690c714c9e591932598e6054463a4cdd8b6e3372991c0630299386e3118f6e98bb4c8c62e83b31c354c8e1d583af18d14c86415882f09d220da98fced1263b00e4072531b9092185c4494ccf8c2a184c42047c18ace1f0264dcc9b199d271e4e38a2f05e627da25dc4bb09621a0a98cc96512920bcc4aa504190ae410443c484d8d4a271a421c84310994c5e2a0841699fb4c5c67e83f9190d4c5e1ff83f519094c560a984a501dd4c4e213856b0762116a988c0b31eb54c3e215930ca4f70fd493d4f2382b23a4c39e8f22a61b02841de845b0ece011280dd01b08ad4c2e3898f8d261300241ca530785c2059c16d4c9d82d2046a46dcc9d11b54c160638116a60726ec4f782f3143d4c064f989c105e6288a46ac2e905d62352205c40b254904e60b98138a5ff119c8a452fd889a15c297dc46109be11ea66cc6a51d8238f25d3c6d5174d1d863b08cd899ab140483a4ca19942335297cc12502ed4bde248838a973f14145cf52f588be19a45af92b2a5e718941c752f18c1214d43a149098a522422977c43d07d14bb63028cd08fe71a143f952eba3ea00e496752e985da14bc3a152e78c1a1952972c2890675394672885a2a5c702cc0b080eaa5c3028459852df8c1a3a3a831d06324b14b760e78bbc9e1f3c3c2cf52db9f423fca3bbcf3d0eed3ee604d925907ee3ee296cc0a1162d1dc63478770a4a700a49294e899d1222fa96bc69b05694b5687e83a10bc14b4e30f92d18b2217f2967c1cf03a6068275dc2d9214a3aea604cc0914f54b3625a8710a597089439852c986ae0fc2963cd1b00352e3615682b102d644547c180fc83cf0b940f3429f971a43020c5c6830b96062c14f49158022245214fc225053e06ba962c03300f14b0e1748324a5830ee46e752058a7a0dfc24a50d7a1ae006a3f8c7f10b49343e0b4920482bb05640a8815d1a1d4afe04f92be9b17083c10582031b154afe05180a7183d301e0ac8151180d05e62b38178a57b027c101871e9d631a342a38eb0a57704bc012809700b2185c7f9516d8166054c8b652198056486295cd1e1069601528a7cf7909d6453a95bcf2d0a6e13d495ac03b09294abe34786a2a557110c95452078b22481a64dd2af2556326a959c53f09354236233908ca56318f417e52af825e326a50ec673143934be0aa80a50e89339629e849c99571a242998742993f327c09581231955327e64f812f1a5d335666a8c8299b3322466c812519c94ab6669812519bd3356670812519a9326e653812319354aae0958d2a9c5b38b432b52a98452192a953c5370b014a9621d8732a5470d3c1c452a183223ada94fc69f0bc14a761038f2ea53716d43415299a14e0f7a94bc01f0089) (q (ReplayFast.packedGroup 6 0xc0d4454d8b8206c463b429da6be005c11383a7093e012c638807d016205842148fb4844f0a7428a41c5838a089a14ec29d17d2172474986fb03622d9c63d807f044d0a762e487290ef20ea41e183c718ea321c6408c890ad633f414e8c7b044e415c2a64b6787822f6464345c9809631c42e485f782a631d2076c04b18e202c424f80ec8b93012c63880b101d1089e0258c7100fa089c10c821b042e31dc63f8c7902be04048198f88844f012c638807d0162010c048809318ea054c7ad41c5a68a172464641c38432005484741019f862df2025c04b020232341138c77001e021c10e8c7b03624d5a080c5f7018a030c03e8af50386040421a90332095070e0608c730096070c63d821b18fe085c63c82c9043231dc0bf808f00fa005c7cd81c50bc617ac1f88c848387070c63b8c7d0186031414c90dc8387012c043800f036249545f481c3190517de06093248627178c31d404b818a030c57a804b02033a44641404b8086012c048810118fe2d9c63b9361191a495463d8c7d052a0cac4cb404b820231fc5b38c77018231cc0619033009617dc641831326ce3232189d25518f631f417083128bef0304639843f087217da025c10118fe012c63e87f3852a4c9a025c4230112040463f8b6718ee0304639807d1ff21da49b38c8d009610e4641925518f61fcc2f186350c9a1f9c12e47f3802a1fca025c0c118e601f42118f891f0a02240078c850a32322c21f8c83190e0d0c855839700962fa29b3c443087a17de2fb8c8a820304049b0c0c501862bd466e519fa046320a080c10120674d7c6434101808640cc34c869b020140ce64680c118e6056c1788b6718ee0314061800f002a2bd434185910b12077463c817f233e40cc0ef81a0a33f01f47cd904b086a10c46418ea31909077616e81dc96cf07845b350dd95ea010c0808699253501f686e8c8d0b7601f286ec07d040200540d7821518fe4cb403e4b67802a06ba2fbc51919090a9e1d9919f17d101f61008015008631dc10982050416323463d8c7900fa0a9c0eb810b0c950a9e63b820b18f2084463f82a705ae005c007917700fa084c646801515ea17dc5b38c8b13f211bc86e84cb01952d9e63b820b18f2084c64685f9190a084463f9361054f31dc1028c7b0086080403e821118fe02441058c79002a3adc1268b6680fb31dc643820b18f2081463d821118fe084c646807d040202c400a804315ea110c6459367063a0c640ee828104e231d418f832b0bee159c88a82a7178a31c29b3c213191a10f464284431916082c63c821118fe4d8616b851918e54d3e0b19327052a31fa3bfc7790efd4cfe02180fca66b055c824530f84de454c74551e582be4d7c98793350dea3ef479e8f5301d200248f25335a6be01141d985c119054c3e0af935f000a000407487291ebe1e248f2c7d119061724646842b042a3e22854c6f50f7e425e63f815518e93e9e21a83968a9f159c0ab8c83084e0f442a78c888beb3204641833f084e0ea49af8043087631d42fa80ad267e094410d8c7918fe055484b45f5990632045f4842726be2cc214ec78919024d7c0218af52152320c213931324b63e9c56b865118e2127c25083f3191a322c2fa80fd251e31f413880c505391dfe3bf8454a15332042b583c90b722fa464680230ca24c3a67ed35f190a33f42128454a0af1104021821d267d3e36021900a9de30274022400b8016055c63a400b886a083c9af8ff90e8e1d143c483b300861f449ad8399001631c424f8101050206a499a4ee784320964213843b190a42ac3c3876903de31e410785eb0c752eb610791e48ecb3e341ca42c5858a004c8548c7b266231d40518351190a0d246408353002e010c6438cfd084a3a94644856b076e11543cc87bf267a054c0a88c7f18e231cc2648103222247ca162c2c50a2b170463b42c5887e0e9c2648c710982127c0218af5190e03cc9af85b30b723a446468213175a4d3c6398c7f005e0b54026917d1dcd03ce28a8c8680871d941628c8726be03cc641804318ee02341de83b91912320459f909b0b72127c25e8c8b191a31c482b8213269e2eb463f816718e50b1664380f319060b1428ac42b0a292f6658b8c808eff0fcc26a42c5990e053c9b38c7f02d6059c0b78c7117b2322c1628c89094603ac394877f1de10b169b082c4a6d30f1c1815367990e4d7c63a804318ee053c108871f0e7a4d9c638816d1916159c824864d02f60214045831f0646097463d5367808631dc643935f029e08449b2cf891f860a1c0d480071eb54d860798c8326c214529b1c77908a94d86643935f01e6320c0218c77029e02341098f891f7a2c5c0228c81003a00041a483c10b5e0e9c4098389093e34c438984bd18e14d7e0528c74a65f060c3f9c1ef03ad03ce64387f317d20ecc0218c7701e631c463a80a5084e053c0b58c7f04223e2498acfbd212b3e140228005072d1fce3f9909496330eac56a47f3990e109c0798c71029e010c63b8c75014a05ac63f82111f123e140b68c8b07520f4464484a1073103ce6438427008631dc0a78c75014a03cc2558c8b02de05a463f8bd9042242b2162c2c517d103ce6438c75084e02948358be901e63224162c085163103ce63a84a5190e0ec4213804318ee053c052856b01e61ca47af87890ef21df439d90b908aa4c4c27784f113b6) (ReplayFast.packedGroup 6 0x31ec005804304a2085c7d89067087e1104326832b1902322c6468c7518fe0ee410981552091002e0e280430016094463c400b990606bc5f48c870016321485587870e8e0a9c1898c7704162df408087e905024c9c6384313838a010c1eb42a7801632146418c87038a010c15383d718ed0a9e0d78be921561e047cd817f04161fa40b88c8d212e2eb410d8b128017320c6438427035e2fa41d9935f038a000c02183d718ee002c153831318f209740b8821b191a31fc84b933b1f0a3f0c1cc8fc5093e0a0414387748627010c12842a7838a010c1eb8c7719060a9c164cc8d043a0242080c42726be31f41958c7f212e0a1c080933a854f109c0d78be907664d7c1098c7d065631d463f8155042e31e485490952675085e10b9358801707140218c831d7e19746468c870cbe198457a86cd035e2fa47d88c790016322c213935f08162cc464041c5990606bc5f4808f08460a9c0e2817104ba3234643864d0baa17341648c850876322c0058fb118f10b260d78be907664d7c8558f850f3a49ec22b8c8107e60e142468c89262631d20e2c2c9084606bc5f4834718ee31d404e8c87038a3234221831319163e1477c87e718fd07160d78be9042631f40f7832b18f2425c00587e903890c4e0d78be9087a0c4c64343478592093c2dd8c8d190e06bc5f48ee71916002c63c80ed043d0b260478ae704b23234643864d23f20b241628c76859306bc5f483b30846084c63e832b18ea31fc0aa87e9190a10ec64587e326521e82162d0050b9a4a12153c08f15ea0b1412c91f90cbe0a9a162c1f9011e2bd4366866104ba0a9e5848c7c838b4d5464241af835e32340e285b91905071663a81c518e2321c9af82a718f64cc41a3842702a60ec4252930a835f0a9c63d9331190e4d7c63a81c518e2054c2158651058a320c0d78c890dda4c4a0d7cc83035e321a162c3c905920b1464543479d4a3222164cc8726be10ac0e28c71054e31ec9988c7502a60f2432885671fce0fcc16484d519090b2664391ff1cd10a9e3878b251902321c63a83c91906153c9998c8b0bea32120e2cc87073631d4001804315ea07140ab815502a2322c63f8c730992132c6419333190a10ec1a383e9023e0b547cf41c58736071463d8b2505920a9c64584c90bea1c3a164cc75190a4ccc1648c82854f071463d82a7038a31ec5928c81015a31d42a783028737000c99f42c9838a31ec153c0ad0fd50716001804315ea07146418c7d079240dc07d84c505223a420e2c1c51902089e01889e0838b0cfc1d5842726624d7c001804301fa127c3b2410d884e04320d7c3d118ea4ccc642842720760c0c77f804f035e31ec0448c8100261e1c7c282090ca20eac3b4879d0c6e2c120d7c4271dfe3204086c3ab215d03b663e828105320a4c63891e518fd01f607e80fb096612fc83c404b82ae3bf2001c0031906408c63a903301da012c638807d01624502076d033009631c42fb810d18ee000c64181af18fe03b410d822918f6495464640ed809631c40868c7701da31f414081af18fe000c64184a51912010c2e481b10a9906be0258c71021a31dc03e80b1215903b602580ed18e10436086804b18e2089463f815f26a104360868c730192005c007801515ea06bc2da917c838717e4777410d8006320c0258c7100fa05640868c77044e31ec57981c3191612ac21987450f124d6c1cd83a9067e32040d891ff17d1070e0018c8320460b2463f822718f607140218af3054e02440258105002e003c3938281063a45dc0e14727821a31dc0258c7102b2089c63d8af30006320c03e80b11f6a12940d88c890a9b3a945f442c9844e0b2463d4227844e32340868c77009631c40ac8003190601f40589033190e109c63e89fd1eb6322c1408287269631fa153c227191a012c63881590006320c03e8423087a110c3a28c851916321c3c4834309560a9c1ca42c9838a2bcc1138c8d021a31dc0258c710006320c02182c90506127c2558c8b26ce2e4c04842c98006467a0e2caf3044e32340868c77009631c40018c830452088c63f8c79050e408c0e24227821a31dc0018c830a9a089c0868c77009631c410d8c7f050e40cc1644227a066000c641810d18ee089c2a6d25518f5089e0258c71021a31dc1648c7d050e31fc1138f8c862742ac64242c98006320c21a804b18e2056407642278006320c21a804b18e2056403e80b1050240cc7ad41c3819611bc5c9410d802a0434112932d035d043681985b50b76070c0018c83191a10d40258105243631c40ac807d0162005c007801515ea1d147da8789093e12ac2528c8b1912043463d90152076321c138917d055e2fa472086b12156143c64283cb0be904360258c7118fe16ec64685b50386000c641843502b201f47fc8769038a31e408682c10626405a0e2c2c9021b043463a41c38006320c6468435009631c40ac807d002e00540218281038631ec57981af043e1d1404787891c460fc464283430a320e6c80e8c8a8007012c63880030b8231dc63e828718fe07145f482810086089c2a685c9a01631ea2a6c1c5053b06c45f44227843606c463d41c58792003c0274003800610fc645804b18e2108c0b08c8726be03b6058807d1eb5000e6438017044e0e9c03e935f053a322c25a8c89058a2fa42a680ed077a31ec3938e93038a1d1c37d8c77008a))) (q (ReplayFast.packedGroup 6 0xbac3744c758daa14e42be45158a2a389a639c109127d31c634c84d292c3181c30a89608eb30bb402b85350eb207b2523c6870d12291a631d1df0d05316630b92e898073b0c843889e97d300ec97b4be78b1245225ecc4d3017229ea5ccc21b04b202145dc4225843e2d44170822516ff059c18d4b6d82120b3a5b3c46716fe125401d8389002e0d3c1a58349099a134c0b68f0701f6410c02a8f8296b709948dc4b258c3a44c2336c2630cd91dae01383670ed6016a58bca6314aa138c5284b139d7e4992583c2650d052c1636b876495fb109c8354af582a605da579c4b9251d234e369919a91a323c446982e311a123c617482e511e118e621d863895cf33b460181b119d12b4e62d83f718b12ab66488d1c94a70d541d347cf8022005407247cb81ba035c82a47c980762b3a3dcc5d71efd1ed636c8f8e80ff13bc3d887b31e7a1cec1ca808100fe05da3c9c3bb24ae3efc778478f93b63c4440c474f817e43b2396c61f175517be1328571a41e474a203c0bb02310f6e0198072825b04b446783db09f222d21edc53d113604b41ed88cf0a0a222a202c27f1a2e09ac07f43db919614dc29084d9117e11248b8412d919604b429e83db113504b629b853d107204b444d86090a4213642028a5509ee2aa43468cd10a6e0bb44c6819b236a2ac2202c839025a222c41c85370a7a226c342848f0a421b2436584d909ee155474488b508ca1f2c5b68e5d02624a0422682ed19fe2334427824f232104b629e812d080a181c8b3819b1501101629b853d14f2123c29084d9080a2a042c2915709b21a3c4db91b105d649ac50844058a7a1a1429084050e9e33443da86670d1e1a3428f89b714ea1624084915513d1101629e82ed033625fa096c48f09b204b430485370a421b24365840508962ad42b88ab10b0a0d847b987d50fba1e0c3cb85ef080e18bc02b8663131a093c8708a288ae314dc202844b0b9a2ad2202c6090a6e14842b88403080a0d8402b8ab1033626322b8c6850f261e54400872d05d628a49358b5a825b148426c84490c121a143c78405025a199c3508cd1100e04d4871412d8c1204b45f3812522d504b609a812d0ae21f24724478f8c121a143c9878f0f2a20043dc87cf0e5a1a842b881270cce39224fec6d50ec9278685f91e10d05275600c81d503b6088c82749b18c4a386a453c02f009d1fce1738cd08fcf113432947758c461b5472547658d6a2e623a9c6a3048240aa3a3c63d249519063208ad28e8b0e0480f47278d92108238ac0f700351c3e1328589237118e61a583f0847b08f496146378a8e2ab22fbc54f117a229c26d88b28beb05a452945c984da48522a7c54f236e227a2a7c4e921791536446889109d2226228acc5d0772318a25fc61916e24a8c2fd44b388ce481223cc37519c9102e38d80d087af044c17081f302890d1e26f8346873714fc8c643598a22125a1a3c46106ca14c423c43138ce6038495982c986ba1692153c2e9227d0a7630f81cf0bfd0a6e00d8e4106e24aca128c61d0c5606d210cc6c90d8e105a10bc62b1a59078621481630f7d0716055803500ea3e742a0901916c609620d7c40d1571069e0168b0681e71b240a640ed82ce051203ec0a515f9010e10c900524d6095200ecea30831002e1f2861d05f9000e001800b18ee08141098211041631ec6468c7f18f231f4195865d03de095a005c003035e2fa49a08c7f040e31ec64380ed2009000e001902301e6320a001c0432686010c00e8c710016024c04481af17d206c463d8c7d0656321c63a81530f7e3e2437a8f85162e000c640800500021c4c24f87d119060d244ea40038016024c04481af17d2000c57a8b17008a32041de83b30b5e00f46448c8310261ac459f8349057e3cec82c4043803a31c4005809318fe057c021936518ed010e0218c7f00fa31dc00e8c7102be002c0498f891f0a321c0d38c810b82043464141a780062bd463e828f053604060c08bd280fb0a0400e8c7118fe057c00580931f123c547ad401d820231dc03e81a7003a002c63a809318fa0a5463f815504221efa0d3cc870736109c2149347190504060f0807d80fa010c63b407d801631d41cd807d190613246458157190e10a425e8c890ad606bc5f483bd0af2007404983a11362069c3df407d803a3cf4643839b093e06bc5f483b3084e0e62021d005020100761cd800b035e2fa4080801d18ee1a6437a8c870126000c57a8b17190240140c082a317a500763d887990dea002c0808c75190e0e6c24f8093035e2fa463e804319120ef42b58ef1162e13bc00e8c8108e6419c2d78c791026082c64184270e2a1fcc84b4043801631d4643839b012602240d78be90006010c57a84bd096612fc25c807d19063a3464583b3084e06fc2b3845519020fcc67e83590b220faa080c1af015e002e005810118ee06bc14e41bf84ee2f4a080cc87001606bc5f485c11906109c2dd8c8d041219440df8638801731ec0058515190e31ec02181c5020210ac164410198f6040463c820b190e4d7c10b8f891f862df414081c50006010c048821b18fe0a1c9a44217838a31ec0219097043602420e2c10118f205fc1058c7d190e4d7c63d800b011e108c21f84390882322c6428c8d038a4d3c0b08c70838b17ac3a28ff90eda1d4c31a8bad0c9a077c12c4101835e2fa463e8c8726be) (q (ReplayFast.packedGroup 6 0x99413f82af01763f5c0c5801b1c821d3c19e8ead06ae04840a08c8919d207fc3638c8f0abe3ddc685439f8b760e7c944802f00921a6c04981b905120f3c1d485d10456077c1328ed1055e2e6c69f833d241e3ab4234835702422fec0a48ea50a76323c685c39719222ab4677c3ff1a4d0e5e02f854d1a5233bc38187091f0a1de41cb84551a4a15ac6854d3fa5121a6c0c085b508090e7e944802f0d360a240c085c5073e3cec1578b9b080a09fa69bc62b1cf1345e073815302ba058469b4d0786460912677c427085610947124ccd8886157a64cc42b0ca2116a608c0b9200e03f2603c299251130165bd907297871b448ed4bb1891639fa5d7c29d087a2d6259cc17f0416070259acc071822054c6024b218c3e16640e685fc960744dc2be4913887a4912408cb1916722c6a025c425014a012c40848f182ce0b549824717894212946668d0702563262372c88d11fd1b762a38a50880b00b4963410f8a6a14c448940d585da253a069c42b21a5016679d921c808333bc06991f500b215fc69f80b51da209fc13580411b823e747649005198236b46ca817f01aa03ec081c08b010a05ac5818f2881ab00940ef8199217e0cf43728703166a3592020c27f04d6016476880411bba02660b580fa808309fc1358ed119de034c8fa80590afe34fc0208099198204ac0878dad250e3b12020c27f04d63b4406991f500b215fc69f8cef0332010407d8085009235943ed8c468133034c01a810300e101666778d171aca034c8fa8ed104fe1a0433a805919823e746e08ff9014634fc09181b9188e008420281b101aa377202cc15301662ebc012812f012e033c78984050e360c7c381873b00b2016c95d817703be23c429680991cc5034e8fa8cef02423b4413f8d6504d61b7468b80d3198207140128097080a3772069c1b901a51b7606991f50372056e773814481a73594768812119de311c010809d02b6377420280d31a2d10160aa80b3019e3c4c38b83231ea6370459090051b29056e13f826b23ea07140ad81bc838b47cc0a241bda3ea3b4418a415b9762040c0ad827f04d647d419d86c902c747cc0a3415b806a07dc10d8b1f00ea189c0e241039762021c05580a91b82311c768827f0d0219d439881b11b29034e59180d281ab3b946ca40d3a3ea33bc69f80b5004209fc13581850242033c38b80d30126025404f8cc11b8200d40fb80431d92006c6ca8dad067a1b72069ccef0042048469f80b5019e06f437d8ed101ce09fc022804101a637e406a8de7075e37bc25e840481ab061401e8fe881a70eec069803d1bcd02660598099004a2ec406787170e363d4c381805903c636b472a92a11b2a2c846ee404187520664020804f188d010613f81991da247d413583a903260104239819b020637bc1d78de723da0e146f982170afe34fc57880d48207034c6fc90bf04d612f45e18351020634fc6f9816d01ab14646fd40d3876a0eec6f7913d1bcd010667783a9009e311c010804101aa034c09080b3016a345c2bf8d3e8083359438d870303be0ea40278c47166a33040f981f71b5a370402081b11b2a3b942dd8ddd1bfa17046f783b5075e10d46fc8de723da37cc2f58f3702b6058c0af8d3f1bf6345c25c8bc09e6f027c10192bd1e6e06f400380d2a12b080c7c4508f82d210ec76d80171cd540f620e903d082d421e52985caa0f31a1c3069268a0d713e425950598c1a31da82bc44d0cad3e3679d801b0b323e0a379c6f31f19412618c821b2209410e07b80caa0674abc4d6502b8c920bf2811c03d0b5e204a446c88d121d40762338ba2a017032c82a50038a5e49a2167c2f3059d223617988ee85230a4426944e7911a21ec27388909173224c108c60d112d0836108820d1b0921d643a88b8832319d433d868103213fe6063811c9f8b1a3c4e04fc38a7a2b927e0c44d241534b60a88d2c9f7f18448d04c7b8c2631ea641cb25190504b629f812c8f27008c3c94fa982a603ba7cfc0a526253e36295913283cf182c0f3463f8c3218fa7c5c6b723dd0b7e2cd82de8e5f166c3974a358a0228d2087c15b021d3d6e1fa9352990314dc6404f278d6a1cb258cc42716313b2e0f98eca9e2b14f48e74e599e8239625cfc53d173d2c363118b0c9e23025494b4efd8942497277dc61925613be623392b69dcf059477d4d6f84ca35ba766c2712229289e2218a269d87181c8944e8b8c2e4662734c61321d1397630890ea847310d411c489d8c32480227ec89d09f9392e29c8fa884df09bc7454e4986920d4c24d4e358e221072713c5fb0bfe110484f4e1b8e22385e2588e909c2b00e47664d2d812e4be268ec1591f1533fe0fb81c499fb00dc1a5840d071133a616b8085010e47cc87980bb264531860b480bb0282046262ec32f0d99088e11185f9169d316e0b18f268a2b145462bcc5d076a0ec41d68c5a8a2b145462b83bb076e318262bce15077a315a28ac5151c2d32367e08dee9917037c06c905486ef189c1bb841699130f3c5fd4875a1f221d214fc52d06ca13a414f451b8a360f5498b4c87a1aa1a9a642c52d25f92d9e27c8b670319320e0da862b22612e3e8018fe28e3f14fc8464127a062049c5c742cb85961c7a3f3c60f0fcd2da63448b689903140c24b4c7f8db2477263ece350d4531ee298912a899b0e8434c8467099931e6175922c98ef) (ReplayFast.packedGroup 6 0x6ec66c52af81724cda94bc4990a9e14dc2884b5b8b562d6a2e4d1fd0b920ad2944cd1b01c94a1e01a803902990e0e1b9838291932324305884aa4cb0994719d18721b10e0e2c48383240138be72c80549c57482c02a4a7389d2137c539415d9d1205726dbc761107135167448dfe96b7120c341481582ce205211cce610b1a2d6a0aecd451c5638bc6d38dd71b6e38cc0ae8238a3334664456525d85d20bac46e51d38d6e1dd24a5c95f05ca275a468c8d123a60b9c176894aa4ab006400981a0a49b119c26b524584ca0adc94282aca45b4a0c0d05221a50a487683282b0a2f302148bc521b8fb206d472252158d061b1424b48f785d623da907c12d0935482e7ea8e58a40339048be51ef9e0211c2187c30f062202428f2c2ad05620c3c57d4ead80263ab28efd1fd21014196132829520ca03f28cdc0e3233547761a49162a3b714fc33e8c8b092d2d661368b5905b9474e17588d0a39f19f42e284d6a3734ad424b51b7916a46d626f88a8a23b22d427188bea1cf09b418290e7223946b615b9276916322ec27188b09f1b1ad47c651a1a63e1f3c648c0f71921467e1b684168eb3185c3ac519b81b6006a8ccc4df1141463613682dd23fa0ad20f0c20703c145c676691bc8f0705cc3c1516b88da475a8b3c0bb01c943061f38218922314a4488410fa182043c51d495784ce06645bd811312ad40761b285a48cdb13d480e459d8b3a19b28abc6d522ab14e42c0514985ca44fa8a0c0e121aa41d289bc5250fbd44ce86a8496a2571b6c72f51298db20ce288ac62f25a9441632386490121430e86182fc9efb094c3314b8f9efa2e3a87cc43f14a524062978db28fab434c3ec478389c624022f8c7d50f0617c287ac46723ad43ce72084969223149c48850ed81961d1400d4de78936379623584691983066465fc193003532f629e86830f56120c20b4b8d8b7616c45c641fb829a00dc0fd4c6799822fce5f983f707ea32f25f9cde507fe32fa569cad318ce0fd41ff8bf2998333046f983f91bcd43ae24d8ccb08ce14427bec4d901c2332c83a803d1ef943a607091f49d63148c75850e382d6135a870d1fd028d43765918146a1ab038486a4f379e6e0ad2843c67d0d02421a86bc167028d435634091aca1a73c0408c4077815601da5c7c53b208e27f43974b59a3fa0aba4abc34516b124062a38b8e91ab235448082ed12ad430e38885caa18314cc2988910a06b0a5493e4f438852115214fc53106ca0a7c33286671e8640d285ecc7b218142be1ea8efaa15b1854303896ca153164491041e783ce3f3a3efc68f1b65052e037814a83cf079c3ef413d80ae04f284fc34b0711425e1a28682a01705cc440500986ca27fa7f4c6231cf13f161b88ed49f0f03748614f77817203f279bd0f501f92b4e5698bee9db70ebc6cf4ec583f6053272ac33f06cd2da62308b689c4b189c1904e1f8c2648d2700c6c9067537f691887fe9bf71b5c79f432d865a1b326e9c62316c5370613e81fd166536fe36c833a9b5b08ec7164d83875e35da6b5c24125cd34fe0cd85e09a7b0ad434084d29a4f109c1ca46298c522c42692c0e11995343630f86cc853f184c14f42cf85c60b3a685c15702ed34169268d189a0703847a792b29a031a4c3594cf3a59e2d42677c1d305c133b62bf80c1178205947c84ce98b5e1782110c03d163d0646110819099c7023c18e4ccb8a7e1272664c08900e932563078c94998f346c2458e149963190c95c4caf995e04ac0928ce2995f000c0918cae955b17ac6df41e78eb6079a46dc43923bd101698c8d6b11b50e7e0a281b5023d039e07388a685ff0ffc01383ab067e04343bb83688097159c02541dd846e28da073c2ff04fa4a2401780490d36024c04482ff200e06e414483d103ba039c1e783a9030217042eb85d10b6a16ec648822b04f60abc556818b080a39041ab833d073e324e5c98578873f077c2dd85570bee37e46e1839f1c5638cc70f865119250e7e0b08e011be208241cf4c979bae374c28c8d3c992704343c08f851f421e7458d927b198d324634e84d31f9a19e434082ee991f06e420c4c898d1a3f12608c09b014a32c2603c5010e2f14dc24e454f9c82126a17fc54f1e960774017818107a216fc2eb85d10b6a16ec11581df04ee4a241408289009206e4042808901262ab43418e4105de157c38b85790bee332468082ff1af90bbe17790d68e2f157c2bc85f70e2e301c6c18d0505fe332a603c579085619441048c11180e3a246c04c1199e6316c6814c0782a64c4238bccbb1ab60bfc676454f84fe0994944439f886a3e1a151c1ff0d8e16020eec02f03020a2494481b90d36077460382a30ba216d4115827f155a30448df840483bb175c0ee439786ae483a147c67d20150776944839f051e3d2c0178049010e1a6c0498089010a06e414483cf0752060475285c10ba216d42dd822b04fa077c15b8397155a1a0c72081dd0d8e1b2c2c09009028a153a0eec69b0d0639040a281ff03ba0bf41ab801b152a477c73c854f8aae32249908ca10e2e153c4594c89a5023432556c6c3204207fa1cbc69b072e005c06489e0872f006c76d833d241e11a41ab8119083204845998aad0a9a0e5c64b4aad99222ab46778c92873f4a2401780490d36024c044808503720a241e783a903020e7c75285c10ba216d42dd822b03be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x340c1b9917a837b1f0c46341bb832e099c8fa8ea9033e459a09ec5cd0d1e1a7c15f87c30d421ffc3b181bb037a182409e8863145d04f634786a110121dcc3ff873504ce47d48e987d900720334082905d16a20bc409e8a49109104f652d890b12be482409e8a0c8c131f0c0dd81bd14b61a3c35088090ee61ffc34288f50c121ef45528329046e25423dec90b12c2289480189d68c1323d452d869f057e47d44398039218e417471441bd83761a3c34f87c30d421ffc3d382bf0c4a252c36a81bd0f7a46544dc85210a721f7c3048892937318943668315138e2ea23ded1f5019a1ef24a5c7c3037621cc347869f0d4220243b982bf11ea359c4a59195138e0c9a4a5c62504ce47d40cc8ea5182e21946a489b901ca02ec839894a93732d9424786cd0cc2252e0d88d5490cb3b9410f8b50837b14dc5d38f8b21fe2eca0ddc68f0d3e1f0c35087ff0ec60afc89381bd0442219454081bb229e2eca0ddc94b149e1dd430187df13ca06ec4dc853112f12a06110868f0d421ffc3d391f5172e474c06686031502395c6c3898090cb1a3c35087ff0ec606d443141bd8d3e0afc0de8fe5229e411a0dec7c3224e06f4432869f057e064c0cc90d521ba15048fd9050a1bb1f0c34f9127037a219486a819903260afc914827f0d0219d413590f70cfe19d434092f721ba0e8c60450dd8d3e144c1ce83cb06b5414613f867f0cea1a0486e92b125ee144c1e583c506b6135c8288146a4531a7c43290d523f709ec06b819903260afc18a89c725ee2ea48b551cf836236e286ac69f057e14349584bfb97f647b410b48658d3e0afc8fa80cd0d1e1a843ff87a70f7b361c54d41bd8d1e1a7c35088090ee61ff43af87ff0fae0afc29f80e10f7a340c86a91f5092e06f4130835d1dfe271c4328c3f051a06c4192422181c20884681514f9d4a0e4a893c7c3145d43fe77f8392a16714bc8d84fe59766411a7c5cba70cf20e4c24d8f391efd273e2278976929b0b8c174894c92b3256417289ce90c721247f288629efb14cc8934f5d814a45b2473c2eb05c6239a1ebc67907ad1d1634087449e47188c7be4f158ce2473a14fc4e9053d32660538c98858b093c1624eb189c63ac24a9c0a512a505e6052817895fb027457e4f038d6a3d725d8c34d17613b0e3628f8a83230b4c0c84ebb88d23c5228dc5230a3535be16b8eba8dd31a1c3744b678d2a2d9a56bc0b71e45034e10480d287af19f46b7427584ea0f5a4e9c0a3267901f60ab807c93a33c0c9504953884e2b5a0bcc15702f1241e2988ec291eb20c487f887281ab23d417380d491eb23d417288d891f749fc91480fe91bf237c17682e511f5237e4a982e711bd23de48388f713a5199e8a786672271267e17491fa929f253c4ad82e513a1253e17482e3129d219617188652166218a432c2e310c9216642c82eb05c6208a474c99f05ce23a242cc82505ce21624e9c90713a5240e9b8890305da25629b8c2e905d6235a9b5cb7f13b3243c1768964921b4dac4ec82e712194dbe17189eea6db19cc843536b85d60b8c47d536792720bac51753558d3219fc9aa90bea1e343c48d8438d8fee00ec1c653658d320e8423384f714f54d8634187f7091648aa9afccd51e714d6e4db853511dd4d66487853514214d5e13391f501b643d29aac3a30b95454613e91510b494d4e7228b9ca6a344f48eb534f8a4614a4499534b80aa3b06751863909ad249e294892685a33b0416853498a5236ca97ec01707464bf23a2c26923361d1485f534789b216042fb49218a52149c4904cd586fa0dbc8cd8e4119a94d1624a849d267311a48cd48f98a762ccc05d814891bb237447c82ed12a1237617282e711b946568ca88f905d6275a70ed223267238728cac2e305ce242a45bd195116d497629f925ca68722dc2978830a683036c2348e60a283140463f9140a67f05bc5dc533ba50e097e0fb825e899b13dc2665337951214d449f5333a66624ac2988920a66714cc29a8a6a9247248c536853512594ad627b8b868fdb059c3f6518186fa00e424e4a9996a24c1c18d4a17a1022d440889263012127ae00b800f149a46040e38115012127964f5853113c9252e95a894a937326e454c89811fca285a92ec0e12391296e92e8a5b12151f5613387d4a6630bb44aa532d91e2059c5d0827ea6533e7420c53218a7e4c82993c0e11a064c9613f932386fa0dbc85f53218d320e8427b846717b2472298cc9b70a6226ea989ca1105e627a2540ca810a622a6a982c103066e05bc26b52fd88da29ea604c68118114be64e284e913754bde7c390bf04fd45fe8bf91fb12c92c4e0b7816b099d2516043808501120c745894943928a0ba41718942928b267c172894498b7316c49791278a62249262dc5330a6a29c2482c9050a6614c4481485390a614cc4104b7f85d60ba44724a9f8c0e266221bc43718b528ae54f8b7f0fb125864b091271455451e97b827e926b451c49a52f79e024c722cfc6690b3d4ba61b28a10a413283429a890aa30b05cc81250ad8a7e03849049185092d295e3ff891994aa2464974897292d742b44b5860b14ad4b3e3158ae2a58f2e4c2be4c7398e627ea95dce590671296e176895e92df488c18e496d92da296c305896e92db1814308896c924714cc2988922a56f022c1848a9ea56b0b8c1748950a5630c544e38dde8377) (ReplayFast.packedGroup 6 0x5a42af843f03b7145444541bb8ec247a4413882b06be20a206ac1bb08fe4a7c0cd819f0b5a16bc0ae827704fa0adc34f8589032e143c27e87010d0a20ec19c86c90d4e1ffc06a82db03ae021c047807108421574413883f1102316443d40d58d3e13f435387fd0f5e3224287870103b6315c28a87110b7a311420b868300f225ec87880c901aa1d8474484ad1059076e34f84fd0d4e1ffc34281da907711fc94f869f02ba16bc0cd819f04ee0adc2c481970a1e13f4380883b0fb2322452b85150b7a32a4622483b8d3e143c27e870119122b4452b855d8a2a0cbe2de8a52843330cc6168c0f179a31520ddc47f253e066c2d685af02ba09dc15b869f0b12065c28784fd0e021a147ce9015161206ec34585bd0d4214543ff81db92da24620ddc54308321c443d585ca82bb0cbc23f929f033e16bc0cb819b0376076c34f85890a1e13f4380885311f60cec19986d91dca4cb44b78ad10aba43440ae827f0ec219d403c85cb0e2208620aec0e52512005c2de83f102b90cbe23f929f0b5a16bc0cd81bb0d3e162428784fd1f3a20ec36c8701065e0cda41dc69f0a1e13f4380885321a20cbc19b86c90842322448d916919a20bb4173883a865f214c19789e494af25b43428a570d4123ee47d8265150107be0f7916e988f099434d82ad061a099434d921c988b16f4621c355003530e655d834b032e0e2a4b7c22912dd1b7636e8a5490bb217444981e7108130c65258a591cd22902604c3851cee104c7994bf597ea0ee41d98d9c97eb3b6c6d14bf18042007c0014bef97de2fd41d58bf0980f30dc1d58c38976702740bd4ba187720ebc6914b859cb20cd25bfc53704fa16b424d8679168d2d9623f89d9119d299e37c86df07561b82459cc8d16ca32b4623463189220dc431844e1917a13844594a6594ca311c1d88c4294cb0ed47ef49d9857a1b4c4ec84d91a01276636982bd16fe299c68082bd1d4a0e4c5c282bd0d26296c2e786d32446234c19d89d914ca2ee25c2cb7f11a60af43498ea50726296c2e786d313b229942ae8ad10676401484389070d062e1452a4b7f8a062852533c6d3057a2dfc35986730cea19c45338e7296ff234c15e86931d4a0e4c52d85cf13b2299415e83930d261b4c2ae8ad106764aa44838b7f0e22294c0c88e891be9296e13391f5120e296a532d26b04ca3ab40c9919a8c6f18dc55a49d98da60af44ec8a6513c92766132830d2441241e33f85930b2a21568cd827e88ff13745d0847f119d214e935931f0d36346a23fc47f14a21b6415e847f0b9e1a4c3598ea514960e4c230885304ce21548a348538db20af423f85cf0d261acc7528a4b08c20e4c42988559c9a29044838a5890a71b6415e869193b2279223fc2bd13b2233436c88a90d26173c3598ea508fd181636c89e488ff0e4c36c860504ce47d48a380cd1c9a3df423f88c68c0b22d4230860510aa214c89c460588c21a4446386890c0a16141b191391e1e14cc131882288ff0d8c23f8f7893b3276415d4ba197420af44674ba19742298c5d98ba10a16300c6fc844f156d2ece5638ba18a1628325ccd2ab0af1204e01e8812970b1a0433d867f0322062c38886dd1be92dfe80285ca96cb378c1d58c4095a3023c7d5455d82de338c2ae4aa58772357a540c27f007239ea2e2c5c50561299e2d788a71bd1299613391f50fb24adc06d811894b712143414a25a28e099c4f24a15857a28363698d0093cb0cec5cc833693b30af493582650d2e4c7c75280bf01720e4c94d82b0925b14a449649d78a5224ba4dcc8d90a6a25d2456c4e51159267e4878533143d263e5058365142925860aa8ad091d30bac47748e791ce23a2284c5091b2d1f9e88d91d3131d1ba635188010dd115b6226860f0fce321484c86570ada08240ab8f3092a31d54612460b8c1646c24a5c361201123261798ffc90e7299c2718a648bd7311462685eb1861211613981cb0cab0b8498384068c67301c0c98cd48c631d1413f456986fe4622094c8cb10ae04a432a88791152213c174860b226d12ce1ce83d282531954347812909b21a14319894b12a22dfc35188010ad212cc8b488730fbd15a634786a30ffe2dfc26c8685108a15a49788631240a0dfc9a08ce4908b2dfc26c8edd06f6211430587df0a4212549a08b84908b1a3c35187ff16fe1a1440f884525e2138c2948841108e1f7c3ba8605119125464a586550d1e20f441289d90c164d224a5c63302521364856490b9f9e231a439c52910e348d441448639056137c416483590de13a44384655833618ce8e888c68c63223c272887a8ad320b4272882688a314fc0709132825304a446541bd8c120882094c12910ad04f62c2860703d504a634f82bf0d0a1a3c350880910021dcc09e81bd10c6095c43c84510c0a20e41758c7704820c9419482f1025204dc0998d3b196e33ac5918fc91a2a21945d044518d1e1a8440487730ffe1d5c41a884b119208dc8128e5705da04dc0f642fb8b124bfa0dec1bd027a1a3c35088090ee62014378869f057e0484439860510f2066c12b824114ee19546e186330c6215a42b0890b109e222c7fa8a4908a20bea485c3d1078a0f2c61a8dbd25c236ea2b4c68f0d4220243b981b5133e4bb4192832905e615a443042fb85f62072439c13d1199218e0cd81bc8f870e8c2898a7a8f7b19d42898c088c13)) (q (ReplayFast.packedGroup 6 0x16ec927412b8d2e04ac021848105fd1b76443887b11023f0443f44818da61ad43498a0d14b62792095c0430d2e0bfc35a85e303be187c0cd819303322e942f086d3175616443498a0d14b611fc24088550d06123c7fc90c30b720d6c77b88f10aaa3e7402088b30dba37ac6cc8c4b1b5e330c6a18cf10046028409587fa8d2f0bfc021869704ca1ad471985e08d2f099493586b505761a5c24784850d063a34793858b245928ce32c85ca89134014965833486670ccc61242ff96ca0bfc02184890a6e1b6451992a7092230a413f867b1e7d28ce24480430a6e2a4c51947d5a56e1f52549c2ff09122d940218537181209ec06d8b1f11161b64242860b17ba0cd472c897b0b7a22ca2dfca93174216fa5eec6d908fe14dc5ee92551e7e1b7c37c808307561b9a5eecfe907de1b6423f8fd50cbe2e9a58fc2ff0b9a2d949428c4685ff010c17f803d18562d94021848905fe00f45ee8b1f034209ec24581871ce52f7629b849104fe19ec85f8631168e0dcc31642ff8086122417f8ba30ce61b6435985370cf23f6c5a349d98abe15da17fc0430912140c5b286d90a6e182c17f8e030b5a1ed44f242ff8bc2166c2d68b47188e1b7c37c844505fe1704370460b9f3a0cea2dfcc0d181512264ec851109c21c0424485af0b7e1b5c79f8b650a4237a430547af8aaa14543d744898b7e010c36b89d90a2213843808fc316ca49542448b17807a0e22244c9d916ca010c2df851109c21c0436b8bf501c6068419d865f16c6122474685bd03b527662e985bf93b216fc2d78c2689c3138458b45bf93b22d945ee8c27032e010c5fa80e3185a01e413d80db141a16fc6198515162e2a42619c7111c5e3112616ce411da916fe2c485c10b7e145458b87011c821a0a5eec9d9141a010c5ee803d0bc230ae0cb837310a92f764ec8043141a2fd407185e1032e09ec06d8c2b185a145458b8bdc985b1c447ea8c44985740142e08515162e1c049324c29807a124458f49d98a22010c4ec88ca90ab42fc42a4b6599ea2d9244bc449089e225a604cf4f09352d965b28dbf16ca30240cd8c27941a1782604c8f10a21138689684e097eb3d3c24c4b65849e066c94f8b6511952f762aa87ae81ab035461583bb1b3d03561de83b7184d010e45380d5008618f402180d517ba18648294bdd808603545ee82bd240e419c28786911df52f7636b861919ea0cec32e8bdd23ea09fc764867f0bf92f763e780391ead2dc630c863d20a519c682e8670955b1b4c881818b202a0cd2444cdf11fc23122199cd910766365206ac043155a0ccc15e89af056e066c06a8888935f1c442dc8b7091132224443883f104e21f44d7861105da14cc6d940d586660af428780d515592f3681a91de86672ab42d485af033e0ccc02186b523ea2f3494485bd0a1e076a5e6c5cf155b0ccc02186b50bc20af42c8869323ea295e01c928890a7317c8098c648f5f1b746ff4671868a17f2199c0430d6a19c4478850f0bc213f42c881970336067c2d785ad10a60ccc13e87af0d921b6452b81d5010e40ac03887110a2a1084552c889110e20fc4408e8b10f5295e92785bb0aaa3a246eb8da7036231b23d7c3391d6e2b2c92787110c920c74042816700e21eba199c8f109fa143c1998ee5152123c615e86d3067519c60218ec90ce2143c2f085af15961a4638881da8ce30af4369869105761acc33986750ce227940cd8e728d230af436980430a161a4478184d9057a3b240cd838525a616e44598c30910b37a4445483784960cac0eb82da906740545ee8338859b00ec1c5411795a20e9a021c8a7008503562d7851480870b3413b80d5057a143c27e8043060e045c3ec92b701aa17348694829a582375208bc0d50dae010c19c8a57059a0af428784fd1e9620a40078013007a00d444585150e220e9c20c808d022e06ea414c0d514ae0b3415e82770a1e13f402186d706723d2c1838701123620a43ba80790376059c08d482981aa295c16682bd04ee143c27e8043060e246c28786d711e2222c03880790a2a16e4791482181663c4a183c6d706721c040cd819310420c1c36b833906121c04862864319ba024472280af03e60b82410c6d711163dd460485150b724312021c2cd057a143c27e870104ee295c93580d5049e094c1958f9d0496010c9978b51106e1dd42bc928f193a090c3b088331042208c40f8d13105120de28784fd0e0223c40078013007a067c44585150b6616f41d388370d05182e4428827107e2224176860a91e3246c28784fd0e02173444581a11e0214542de8a531d1a20de046845f022e1d8441b882b105e1bcc41842cd94ae09fc33a82610cf649ac06a91f50dae0cdc47882f106763e7467a865f16c614841668aa5267e15e2552c5d30a1d0b362858c030d661d8441b883310460b3440f4a5781aa09f413d8cf50b9a451a4b6c96d185925ee01c8e8d0d0638542c681a092db36841dc8da4927b2a946b2491b8b5e20b248cc0971e5d17ae48c81b10bd524666d48aad1b8d23ee5fa8c2891830bb449e48a391be46c2429c2b710a5035606a88ca9077228c4608e69112920b68b0838a895b10841f6447fa00a3b9419a40d5914e03520aec0170026039206ac0d508fe4a7c34f850f09fa1c040cd8e25033e01e40ae85af04fa12b42bc47af8ec2145441344ad8d3e13f428788390ec2) (q (ReplayFast.packedGroup 6 0x6ec0cf8197033601e444b8a5a89631ad42c88884860f0eec5f641bb84fa010c0dd8f2d070a09dc15e85e1060e064c0cc862520a616c42dc888514ce222a183c04303760af413b887f0db20ce415b8f011d5612c4183888a896302342a88b0315a10c1e88f81bb060e0af42f080af0db20ce47808f0709b2010c13b887f04fa3cb41c282b71dca0c7c56f91f3096215f425a88fb0ad21ebc0d8881f106220ec0f388228f5f16fc59a882089630c7c2b9820b096216fc68b87ae860f0af42f0804304ee06ec54981930332399c1834a93857a06ec36c85e10672447c2c08579015e1b2c56d905294cb065c52dc589110926265c38467241d225e36092ba860f43142d8888484171b2c3628cdd20a506ee13b82bd008606ec0cf81970b52082c2898a450e022212105c1bb033e16bc0cb889704fa010c2a7812d825a2e1a0ddc89704fa09dc15e82b70bc21b5c19c820b0a26291418383851dca3c0488f91090375082e0218699112e09dc15b8989251a471448a820b17a52626021889704fa09dc233849b0d3204b44c4456999422fb41d78c9f000615a40928cd29313126490a803d2545225e35a8277057a010c43f819f032e162c442d0db22d6006a43fc6b50bc21a6477d85910dae18fc631483397fe33dc1d78cf88f5f16fc47d87af10432fbc7f78691012e2fac01288208f5f06c46e886dd87720ecc6e5469197fa30022b4ccdf075e3382095c6b50b224bfa08bc017071503fe33a9355074641fc9264043914e010c0958117057a15a42a086310a1636fc5b780ff24d647d4836814681ff045c2e7804301fe04ac08b8569057a18c42858b6f1b7e086c34881f723151a46021812b022e15a436982bd0c62142c06e854124e22dbc13d80d702923f5c726857d0d522b3c4bd92c9083118c63188d028ad3010c08b82bd0ad21a446df853b26762cca348c04301ba045c2b482bd16de36fc10d853b0da603fc12f814902ce409c0fc887e8ad3010c08b812b0a1614fc36982bd01c209fc33d86cd1a0600f476288f0822f04ac021850f0d2215a408b4691808604ac28780e10a222ccc36c853f022e066c0cf92c700e904ae021812b057a1b4c3598c7f0cea09fc0708c031d0635122aecd291a42303a095c12b01fe33a2095c0431a4a31fc521855d0dba1b1c09593170e221eba2aec0431a4a31fc521811701fe1b74363819b033e09dc13e80f30aba1a4498b455d8e0201d455280890ab91b760218d2518fe290c3808117200204ae09580ff0086349463f8a43022e066c552412b81fe010c63f8d2514861a5a08bc5e101ff03fc08b85d30086143c28880e11666173401b812b0903038429f81470dae3f0c5dd91e3034104ae070853f028e173494691c5208e3c74933411781fe010c095811685ff14fc2a0838482571b5c15e86b30bb219bc33a898904fe03841c2411781fe1b5c02181170b9a04ac0708833092d04ae2e680ff0dae13f41c2870115c9045e07f80430a7e15042e6838481ff03fc08b812b0ba61c44021850f0a2203847248b0d1bce2ccc9438cc9074d04ae08b80ff0ba61b5c021850f0b9a03849598de70ce619e433e92870d9a08ac519411783b61b5c09580ff0086340c63f8c030e021b3432f83350eca3f740da8dfb05fe3b4408b42ff83b61b5c09580ff0086340c63f8c030e021b3432f83350eca3f740da8dfb01ba120408bd255022d04ae36b80ff0eca010c15b82bd04fa173466584fd0e021b347ee865f24aa31fc0da888b0a2a0e9c568833881ff010c29f853b0a16173407f80430a7e14ec601888481ff010c29f86c504ee222c28a85b30b7a16e43418355218a47ba021c8a70dba1b5c09582bd008609f417f80ff09b2138429b9075093a20ce33c8469007a1cb67e1838885ff065c2d7819f0e5903fe095827704fa1b7436b82b700860bfc01e88330eca03fc0c9824f1fba3904853820b06e243b47f590351961082e55c80551e823bac88c40ff808604ac15b82bd0dba09dc17f8833007a1b5c78091c50456417407f905507e6188c7e38fc30bca17a408e83df0e02145c10581590a22158444b86e10e222cfc044903c912f1be4337864d0722109c2e58fe70cba3d542f648338d8a14f4243889723890bfe4458043025609f415e86dd0dae0adc17f849b093a19e436686d714b606044194a5b8cb2144433e86790ce628cc843843f0af90bfe095827d0dba0af402185370a223e9428a9163218a04ac13e8043057a14dc28882b7093211ac7d286dd0d960bfc13b8a5b023a144428a916320a63e746db4a5ba56e486a17fc67d0ce6481c10f82fe941b18f4854489799ba431236ec12b0dba0af40cb85e08dbb04ac44b86dc9177221c43d844d1101225e15e8ce8850f0a1c42b488998a20eac629487fa58e0962396ce41252d1b76095827d057a010c2f0819f16fe390428884988257229c09542aba3fa0aaa34bc55506b63a24718448d94ca22221adc8971176112c44842ff8c3218f4861412b85fe010c09586d70eca0d6c249827f04d609a455d8efa86b704ac02182ff0d6a18645d3835b0a222fd40718cf50b9a417490344818456311a1adc5d302571a5c17f86b5008604ac2d785e1141a1204246872c8257010c17f86b5025617842c891870c36065c0cf89af10aa0d6c1f383d5174a17844d7851109c2145436e47fb843e) (ReplayFast.packedGroup 6 0x262057c28311e102660308043003a1a54369818d0132173c057814f04fe1f243e78199110a12c444485931d0a4ca4478414f813200740218061015e066402186950da61a04244867f015e0634944826704d61a0434a86d3217e4d541d1824b029e4aa470e82470669092e1f3841b11e102be2e786d3031a289200ec01d00864a0c9358061015e1a74143824a84a709948a3401d80c20bec36b801d0675076e2f58f60803b0bec12786d704a602bc0308043074a3afc081801d03b50bee129806100860e8c17d827f04d60af217dc043007209ec53285e0857b39842f0401d84a602bc04c806100861a647ce803904f60af40c9819b09622b3c00e42bd84f61a648a3827b1cca16243414253808602bc03082bd04fe00e43e78252857b1ef402142538d321d3c2898bd8815f026429e8dd3008617845c5827b05f502660308043013249ac94182650d3a02bc369818d04334a2454085b5056102be0218061015e026493592830432094c34e828784ca4a2454085c484a709947c180db0b1e178210cc04301324a0c93580af00c2092c13282188133026403080af11e2010c34a86d3031a094c13391f500724a2407285a90176301478042538da6010c0c6825303f2150c5d542839772234a129c6d313c903fe78c84d681330264057806100861a6407f827f0d0209ac134825281ff010c07f8589007209ec0cb888481ff02bc2f0409980c203fc80280af050609fc02184670bc2067c2d7849b0d92026419b4283808602bc13d821985f6178207fc06101fe09fc134826b0cea1a0410c80af04a7010c2898a7b0bc20e8c0cf801a81ff010c34c8219015e17842c48a56813342fc135809901fd0866057821900c2010c23385e10b5e380424d421984f6036c07190f50085053e56888d2815f018402180af049e053c935928304ca1a7410c91470b124a22125c5132341086634e826508ce3e0c74688f284171a6482a85ca83b709fc19b816f0a2649ca0a7c0af029e150c0ed414f815e010c36b8061029e023419b8bb923ea00e49ab414f815e0184021846704a6093c12586d70122053c8fa827f1d9219d4982820b0432018413f867f23ea3b2456489890085086601e913c8417481c887414f80c21b5c19b80db01c602bc030824f0496094c04881030086119c0b7814f091e076e32f8b62829f49cc8eb40d581aa25b2057c6d700c20cea03cc079015e0eec1de8dcc815f30ec1db8c3680f320a461e40618086127c15b807900c21ad436180af029e076c733820b065601541ee83d50dce490437c828515e6154c2a883e3211e109c28b8e7507be0a0c2f2420b8ab207ec35a86b7225217b44b786e283f705440a983df1e0a145a0edc6b722ae251463a888b096a154c2a88a671d7e4ae456d8fea829f02bc0308079057a010c0a2851301c2053c5c5900c829f19e45ae85cd090105167638a450e0102be030866f0d6a1adc33c8079056e010c43f8055065615642f680af1d0205144b786e318fe49040a98af30a2d051605786790d6a19bc43f8055065617b477585cd11160e1436f8145248212d453341458ab21b1436087010af60eb456d86e10dc613240a98516815f19e435a866f10fe015419585ed0ab21adc56880af12de1b8c0a7815717f102be195866f0d8619e4829822920fe16e4105406180861ebc03080790a82374c057406180861ebc0308079028a0bfc1c28b0901c207ea0a2c2bd008601e403081450bc207664099240828b018415b82bd008601e41988513148a17841278f0104fa09dc1258ee304a60cac18f865f0cba1a645498cff0cfa05142e584d516460e9477d8a1703b2222c143821880c3208403080af857a1782030c07900c20bfc36b8fdd2389018615e85e1056e01e40ed82bd00860cc428991290db214ec2be84af096e15445a589fd208e01844a28f6f1e0247ca030c0790086099c56f8f1f015e044c03091d68663119c3fc41db857a178436b8339057a178436b8b7100f231fc0ed85b90cc6431436581b504fa3c040b14079857a0adc021807906620cac3e086790d6a19bc362805510fe2a9452d8ae50c720dfc2be851295cb1b143618f9d0841296e02a86b51d461564853807b0d8a222c5338639069633f4385857d17d21be45f68a5a954b3a8c53d8017151921fe87b801707dd1f0602182770c361f0241bc2ed00ae457a409c5530aa23afa3e0c079056e40147ce827d04ee0cac19882bd0086127c2f0864d049e197c32e8b631e0220dc1f98fc30eea144c5228a930cfa43f440984c1098a0e9475f814f0f82222c143c96d0aba0a1c44b48378bc2093c780865d0d3240147ce91c510fe385c2e585950b2220dc445811d0ad220e243fcb87152619f443f90fc95271a6434185b314f5296e2b38932912f383c1dc8e088f8331a46108c6d18221f02444c69901ca1d3c94480b90b66135a43fc543098215e2418c03d1059208e1a48e9880f30adc03c819f0336208c3608339112e3bac038482380f2208602187af84ee186e0cf8a6480f30af415b80430bc21b5c03c90a707be17b433c86990672156477581510dc616e41148adb04173f6426b4079857a178403c87750dae3f0c28986230d9a09dc021833920a6082c2dc907f08de3c1c267458b8b16186c71341bb837622241d783b91c1506ee7038c4f0766381203cc04304ee)))) (q (q (ReplayFast.packedGroup 6 0x23c678088ed829a2b14042811f028d097e01a825e91c3450400e4359803a038429f90ad09ee0d62304c609215a462413b8b5a8c6329fc5424451857e18c4228428f8cfe0a3a46cc5d1135d234e0db8cd89187184c53648bb85e631e245cc6130c1a279a458c199032621523c1d3431356270c4768783137d19c67808670915b08ec63e4359832e067c2a78e4106f60d6244bc0e321e90f8e0a683e3028d1b766e886dd180d2226008807090ff13dc23393250931165e33e85970712126a001cc9f255a000a43bc27926c121a69aa84b086b70d6c45d485d99762fdc0d88cb490930dcc8cd483b8b062d7a416c8d123610aae15582dc905319042fe4821999e4c6a409c61511ad203e456888288ff036c071801b0fee11fa3fcc66504951f3e29289d68f93149449642478a52091a1f1c03707c5091e29288d8815f466c30e824680c3018405747c38f86184430a8a2c8f87258c306895e8f833aa430584068f7b3fbc6b883b91b051ebe31186e586ea49ba305c08b03ae4c1a302c9dd04c626b22f5c89b11520a7c45f45938d461ffc2c98db28b8b2c8c5ce816b05b9164e89f860d133516366878c6117390db6037836d1a6d15ee45892df116d12b624884ac8aa310fc2bc45438a521b9226bc53d04b112de6ba8d7d07723082256c15d0599122626c8b0b09c11206071828488ff038c8894219890211fc10c44819c0a313c1da8e0880c30184306884888ff0eec1d68c508837183430a88e083b30c540ec43e3829a01d4042811e86ff0db430e91aa866b21dc17188688617023c87d4309a3522ad217fc9f514520bcc4e242fb929a2562162cf210d6a0fb215dc2bb0c2618544ba42bb9302185c53442878d0e1a2445042859c824d7a141cdc903c63312135c8b90c1e184c46142598d6a203a127d00b10d9093644b8c54828b099c85f89d50289092e3438eb4848f1ad41b890c115c5088649e8c1683b341040ec421998aa0ebc70641d98aaa3a2470941458cfe051485f41c5888210e4300414587ce2bb2076c11101d903fe07f86110c1e18344bc40ff81fe264430b8a7c81ff184c30a897c81db0c2484040af80c2212a03bcab70a8e2aba030c6110c2a230a021c35509a50076453804300c2007403b80af0a761b646df8b6f061a0c2c07686c3204e02ac0488551248102be02180770d3a0074030927704ca4a0c07f86c1015e3c944788145049e1974162864d0bb24954416870d0bca0ac47ea86f9042612f474382850ab2299c99a414580ee010c00e806124ee03fc05788f12506173c362814503be064c0fb9211088a0e8c76186e1093e1b7c40886f8828b1ad48ba925504560fc47ea40ff81fe173403080ff19ea010c03b869d01fe1b5c00e926b01ae09949418061034208ac4bd82b1098a47c48a940ff80ee0994021801d00c203fc8df809881ff007403b926b01ae010c11c807725060994021869d003a018493580d712f608ac33e82b11fe20aec2f04077803a0184021807716de03fc7958553248103fe00e804300ee0184076cdbf169607e46df81d916de086c63f82590156490459988f9095e12dc13d897a80ef010c030801d00ee19ec13f80e1015e1b04076809908fe19dc3378679074643f48388f6901fd03b6021801d00ee19ec030827f01c202bc2e9806100ee1b0435b89e4815f144c0a2407780c201dc67a819b003a010c2f0807700c21a5404c8019002e004c23691d720aa0e8c1338aad0d2a23c446980af049a2b6c87140998326066497b407780ee0074030917b0026005c021809904ce45aa04cc06101da1b4c19d801d00ee03b4369900100c245ec0098017038a097c04c41c580ee03b400e806122f6010c73286950b1a040e13d868281db0074030807722f6010c7328609002e1a643e1407780ee018408186d7067501de0819255003a0184076827f1f0e061c03b80dd105a010c36b888b038a3c945228de8838b12ec45940ed82063c04030801d04f6495485f803501da023407d80430d0219d403b91230ba6144a076c6d71d7e03b419b410380ee00740308043020609fc06e81a1105a061c2f086d31e4a136425d88b313ca320c618410384d6099c13d8269034200d400e85e1013307144694077803a0184110401d80c2010c00e8f490206026403080770432010a04cc061008600747a480990207066c67a85e08133018403b866f0d6a19e400e86d90086182c04c8ea3170a0cdc9828f2a80ef007436c8061067601dc00e86d900c2010c19b830d048e1a74132928324d64a2454082b10b123c541298551246d01de00e86d900c20cec1258077033e010c5328061049e010c00e8e65033e1b6419b867504ce42fc5dc83a3260901de125824f003a1dd48e292550086018414186d9066e451c340867504ce09ec4e88bb915a2040c2a983e924e6481c26c8077045a20ec42e8bf30081092e00e806100863d2469f824b00c247d4302801c85071b64123424b807209ec00e8061008629947a485e0848f13d4953401d80c20e4c00e42198d82182c5c286c10c16156410c85af088a4a6409286c50d861b7c37c842120990866360860b0d8a19bc36186b50cf2495412992851faa0fbc5468c290841053e36286c30d6a015495c84ac813301543758e59200a020a00ec061008600743698695031a0264935928304ca086204cc01d0ba6) (q (ReplayFast.packedGroup 6 0x185412541278d3e049c094859b0272099c32488c08273049c42c81390d0e04ec134868f0d461ffc40487630ee60b3c306821f0e850b3e4fd8c73059d09a609388590272272c477860d0a5225ea09dc139024e26b4347813a843f150c7fe413b946e243c306934882730bcc09381290d6a0fcc10f81df0eea18f477d8747240e413c1ea81b70baa222c42c813b04d213b435387ff02721d8c3d387bb19b2237c71d89ef0faa1d14095426990b20bfc4e292810ee104ee42c890f1452277430282d11c8504e69a788090ee6201c3db87ff0e6a271447789a509da05cc09c8109244e3e64194813b0a92152c17a823f020d095615f88b0843f1754093812905e63bec90383d5043e0954134936b036e049c09488a3269e1a8c3ff88090ec61e9c3dd8773113a38f489f898d12e6255471d88df04ce261c0958980913b44fc4a44269824e4dac093890912ca228c4904255a40e3bec2c8863d0c3a1ad429c86d523a6227433181d504aa2e0c008801504d2433c70d820b1725230647c82bf25d51f5698089f316da24c22c9c1cf15310d160e98a4c824f239c35187ff0fae3f3c35188070f6e1ffc460890111960bcc29e801d06ea164c6f380e301b62b6488e87bb0d0e2c141a2934f0faa279c3d6860d20f627d409388389203232c35187ff0fae164c17989010d7624943ea85830b41249648086bb0d7a1a1c35187ff107249a4435490191822bcc480860d1199230617985930c5614e45a689248b2724fc4518b4d0b25228e332868f129227144778ad10c2a14bc1254593927e007449488a30b2623fc46082f306ea14f42cd861d11f23b2c21045938b26235e9a7897a914724a449f801d05e62b6488e853d0dae3f1c7e18b05269e235c45149299252213c1768838920336cc292892f12022a5a2c9c6b90b2524a649f8929109e264630a897a927f24fc4738b4c92f314e4506493f85e63c0c46549259ff62d1a490c6151b65235e3038ffa8fab099c3ea48838c5e492a3eac1cf16aa2ebc5e38ade85e7166c46b819911061f54490812914f226dc4928a1102e60bac3b882f105e62b244f449218b36220c49086bb127e26dc79a8a86927f24842cd88d711062494173859114fa27a2490c59b0faa24fc00e85d50421235e2cd88830faa235c481892091af166c4418af311ae166c07f87d5127d2486667893e8c93073c92586491531220e3ea8883025224844bc859114fa21624bcc613127f45144bd49218faa220c309914511d34dac4bd48838faa220c49088e90b0a232a490c613228a25ec41c82e710d623a42c18a7c91d340a4473c68f10ad220e3ea801d0c263c04441914511ce25ec9b2911d1912472c460c8c11331220e30987d515e6007418f914512f623fc568868f0d461ffc40288070fae1bc43db85a506ba0d9458188f925d609f495a911d11060bb44cd8a571319239e3ea914514fe441c8e88ad091bf0d8c4bc47d58faa226a46bc92505da25fa3eac7d511be066446b819311ce0a1494f48e78c26316c4bd88e706ca16943c588050d4640cc34788e891cf24bc1758a1e91bf1f5446b861326d625ec99b935b26b21a3c120893e91af1f5409486b50daa186446b8fdd174e1484094861312f6239c81488df0d45239e094868f0e8e239a46fc7ff0b061f5c53e85a506ca2eda46bc7d50252186435a8ba70faa316c9b588d68fab215c347801d0c2640a435185850ffe1f5c2d2836511be24844bd87d5032606641428aa091bf184c42b868f0d461ffc3eb85a515e6007446f897b132214dc53285012302417447c88fe9323184c42b8af30d1e1a8c3ff87d70b4a237c4bd83652052160c581899114fb099c0e78b7b14fa4c1c9494b03925e0bb44c248df8d6a1a3c00e86d90a420fec366861f141a248c6d685328fab1f5446f4af38baa0072572c01722d52b4647782ed129126e61b29230910724cc49885d509c6220a41dc66d10763e0a23ec36508f9256635a89591e591dbe34287430edd24fe3098e2d07f64b7a46bc61312f522862c8917c901b14d44bd46e98c260d9434286e90cca2032168c10905a1220e2b6893e86bf224c450835f110514ce4dc85310a66235a564c19b19e52a160b58a84958b11a47e24405862a1012559d1d3171d2abe340921a955b3aec8764aa58d362e3221bc215086d2a4e0529334950b419493e46f389d21bca0a4c149029a02ec8f94a7f95660a7c55042118c26084253ec29d175e0fa24fac93324d227d24c8c99114d31a3c4dd4a658d6a187c5d24a5b8a620d946e290bc94af3e5484c4a2d86ca0d8452549c984122722512cc9521de18bc92344e5916a13944454a17811e3b62506c5010b01279e639830893af14fc06f814c93ab0154195839293a309b41828bbd1d660aaa4e1c3cb0b0126fe1e58576935f13a445f49ab8d3a1a0c269829500a9264662d89ef14e224bc55182e716e9262627d8c7e9303287c4c2892f230a2a5a4bcc4eb202123fe4bc933111fd25ee3fc8db292f30b9417388e492db1864506447b88f627ba478c6b5212d107e06b826503263e1c5e98397083d1826070853f0c1223c24b1c2370ddd257e2d98fcc92b309947c1859923351d063a08b38929b391487284d0928b1644861493d87ca0242456c611115917c62f88fce925b3aa43058e4491f3099c170930721a50d66070853f06b2) (ReplayFast.packedGroup 6 0xffc736810c84ef00d40fe81a084d710941fa87e4849b3d4c79e84ab08664c247fb42198046011496c809d1a9d07660ec821910790476045811c8433090411b884a83bb0774120823b12b507764c182371435076611d81dc823b021412e410f803a043c35b8315114e41041ee410f803a0afc2e7827d003a0afc087811d0a7e1abc35886cd23b23494234803d071210540a6411d803a0afc34982771cde007415f86b10d5e174c13b827d021e04740ec8c0319061a5c44b41d9914e1a4c29d88a11a3e14ec349801d03b20c2c86b89d883b32d4484081f50226495423886830b2218b416f8a58823b1a4c453811d1806222c00e83152082093208ec53b114e214208ac1f904ad043e00e82bf0d6209dc00e82bf04fa1abc0878115111600742e788a70d26086401e87f7071218149678ae324c211ac82e841511f204742aa8e89062a41040ec8405050636d210cc5d30d26339424c835b0a2a294c046843f06163a249a990411c2104560878c03003a155474492811b01043e00e82bf0d5e4a9c00e82bf0d5e173c13b88a70ba609f4349826b179a045492a912f04320c2c5299155003a145408781b711f1086692a912f003a095c4328561114e42045a881b71d9615441f9853904b228ac0478a531116086426e83af10ba25845734551803a1544087c0ff148e2354087886d0d7e1d6c44387c5107d045643285cf0ba61a4c00e81990c92216c18592a914a6172c82a828f022a157c2bc485b83322b3c45390811116154628a8579214a3a42135c01d057e1abc2e78277114e174c349855124aa44bc135853910a322844454551803a0afc2e78277114e174c349819910be2b3c135c01d04d60c5482082190aa2294a135ca4710da043c443826b10a2209c45d885a9143145487c85768b1b16342bc489d811e420a44bcc0318610ebe6ba8d79075e3082439c5671101218629f8de690bf1b447264117801e045a429c2db04362a62138c00f04e22b3a225c8530892112c4c54853939e25f2310c6730c4120ce2428bb107a520a66c884331b310ab602480e71dc20ab22a0c5411ba51d6648b8971046e1d623f8c17324051f566578d33195e328c66b47778eee31aa0cecf3b00360bbc8538358832b06540ce801a8eef214c1d983b91c3119c634e867086b309c41ac47718452172a3a2c0db112d150e34d85428e6b1a6c8734691932a1a744e8467184e2487a320c8330d21188633e868122e118265ae918e8c0b277c1c484988bd7112c3f84597945a18822bdc53d082d153631188290c82074449e85fa8a9329cc4394543a24a02e48de44e39df61c444b644518eee39521bcc6b511410d6623790428627072c57f43098d6a3432034c06913ad062e34d8265263e2a0405f9125055e06b42dd85c10b6a062c35b8b9b1346097217fc6b50c3e0e5c17e42d18d6a0e5c77d424980da0de469b421f8c4a165c3b2865b164217ec84f854e828b0c1484840ed824e03b403281290d3e0512076c065024e04a4076861d0d6a166c72f811f0cb619c2076c0650252049c34f80ed028b085c1f382bf013103b60768065024e1a7c228411f8a8201ac86540ed8b36049c032812901da3c040a284d90c3a15042bc928720ba19c48588b51236e154c08f8eb9220907a62a0806b219105160328129024e1a7c0a282bf043e0dfc04c414580ca049c34f845101da01940a28257024e166c0f48578843f1a7c2cd85e083d31a7c15f81290c3a150478092870ce22bc411590b11a0a3b5c4d641458b364a7c07680650252187409385410b360dfc27d8f01250e19c40a284710b6e23c2076c0650252187435a81270d3e44aa032caf3024e07a455e81270d3e019407681e90b362d5c69a88e10d4e07ac3ff85850f4e2a8452d8a8683d301940768199032600740938249264e14fc0708e410a9e47241ae8c8925be1a8c3ff87d722a2184c54440ed80ca049c2cd81e90a76087c3da862d24aa14ec943905d01da06840c3801d1312490493a855f0c8e180210fc53b250e1b644f2827d166601d412f82fe83d3166c093806503d2136406f853f01c247346928c8906ba15ea0f4c21f0d6a01942cd80ff024e00740f586a70b0619943ff87d70f7616941ae82490a7e03848e68d250626051c082860910ca213c0f4862f0a55092603285ea843f1a7c0328127036a09241ac859b01fe087c79a92f88493049c0da869f00ca166c07f81eb0b0a0d6410f4065824e01945dd80d701ba09f404c801917f504ee037862b0db239347618e7881bf26bc4544065824e150400e869f00ca1b6478188e11c964d1c64485430d4101962cd81270a82007409d87ff0f76152430e806501c22b6464480df028e19c4082862f109e07a6456830880cb152409d87ff0fae049c42781e901da18742a0859105a23eec032824883d304ec3ff81e915462ad427189fa83d304ec3ff85910c2a187440286f10eae1f5c093854104763eec973835d084218bc02981e90bf9152e1ba8d248a9304ec2a1c7ff0fae3f3c465452b878a172a271c52b22910f963eb8fcf15410d161f2931685ff3ba419c40df81be433217ac541028e485c80f413b8d4e1a8c347813a85e7413c5ef81d300350b46882861d17be17ec931893c859f1a7c2a6426990be2182125c3452425087e53f8a868277271497c84ed09c626cc56c89c08273))) (q (ReplayFast.packedGroup 6 0x2a46128d951b22109c0498b308447012c0448b7904450a0e2b09178844712d41e2832e8097012c6ca81c39b32159c6a4404b9b3217c46c8804b196635246ca84290322024c0ab81c300fa3e243cc836908aa30941f983f707fe364c6c78031079e0c020e1c2231b2a10a40c88283184a02b46c48207040636346c282c50f3a1e6c7c28fa10386364c92c8519095634e468882d71dcd070e6ca8093010e17e43bf8183169e070c0ef82d711c2017a3bfc3f307fe244c1a58d8e858b06446ca8093011211541f983f7058a364a141cd9508520644049808906d21e7422a83f307ee0ffc6c987331b1d088e6ca84290322024c6cd82231b1202b461282831b260fdc22a83690f390a0e6cd82231b1202b46128d950852064404980890506363c1b4879d0b6f11541f9873286d306447de8f10844736540c882090ca22a4c6a4404b8be236446cc81911b2a02ac6c48d490446012c6cd82090ca22a4a025cd93068635240558d89015230946ca8d99032218bc02585b71b1d012e011826b07ea1e743cd804b0ef60b1c10183688b6f364c6a48157015636240548c251b2a16dc6c282030fd116de01b81f320c1088e6a48157015636246ca84290322024c11186f50dfa3ef479e8779212a1dfc22a8c991b0a0cf41f989131b35088e6a48157015636246ca84290322024c044822308aa32641f98d9b058a361484a88a31f0a1dfa162c9130b6e0b12451cd49015230940c887d1800a3bc23bfcd9501521f4461242239a9236543ce87991f0a01f40558d89015230946ca80890412080c6cd8d850bf2088c1f5833d0fa1088e0558d890406361410482231b3517c66cc88a30be2364c1a8877f196602ac6c482090406366c6c289130447019c111477f9b32228c2f88d930efe30940568d890412080c6cd8d850bf23a8a3bfc5f11b2636542148191012622ec3bf86fc91c3049469c48bb83223c422f8cd9508520644470879d1f7a22ec6c480ab015a32cc7888c2486d33d6c2f8836891c306446ca809308aa0fdc65980ab1b1222ee10488ba914736644518cb3015636244608d491b2a237e03e8798918306446ca8c991175228e4518d48917716e46cd48a39b32055c6ca84290322024c3df8799114211520c8cd950322365c1de83b1184a364405680a90b7236246598d491b3619442b58209117636640ab88a2917736540c88d97077a30940568d89076236441db8d8f0b72366c104842b075202241a483a7093e35242b580a91966024c0428b1d1a22054c21b881d115b21b467348a39b2a10a40498fe711430fcc1fb84d51b25064645085b911423654049808916f222b46cc88a31b1e0d2459f8e17093e12f46888161032236240558cb31a92159c21b8ce700764d5221bc12f15d248f218ec085010e45dc79d831c832336546cd865104123664215809301123e8c21b87691b1a18d42f1819107e23d82451c8a31b2922b66ca88a12136363c451c3b91d4a3092450c3a91b2a0ccc6c883ab23fe363a180c34b0601227e82e8d84912f0ed4443c5b91b2121b60908125080f101c69c48659eee3442430c119210120ae44f81731055027e3cc8737013e15ac0bd824120dd217e21380a108aa4c543ce485d8cf619bc15c82ad0725216e02a920b1e960e4a429c1fb0ab121461788a4c909714fc0708de68b27164c5aa822912ad03ce0799206907f175c00e477184ce2a623adc26710a51cd62d783848e4f226c466844d117d1c9639d8f5f1a3a127c2aa43058b221a6c96e86b504da0c1415b92450d0639945ac46bf856e1cd234bc7251c6e043c87446498572043a31fc53b13f918e61d98bf10089150600e82be89c71a7469e44358fee38521f1c6c70e4d073e74f84ce835f073c10f869b035d085e29f91d9199611ac1f141af81c206bc0e7853f0b36085c78088ed0d6e06d42ea8ab2842f03840e7821f24d6099493b81af0b36064c43081991c820d748ec84d9086a1a0c2c18216886b14fc35b86771572175402a83891e2e435c18c8e490ee10b4632d8ebc843f019409441af835e19f42c191db1916136480f835d042f394435341af843e2d740e7859b01da0b4421a81af042e068221ac21f160e03b20d7cea307aa2d741f9864d0d6e138c80b85d50b76013c2f486f907261b9c3868293053210d410783dd0a2e057c0d78a6723cd06be31c81af0e16111404d843689c71adc751859b0b963bdc321865d07e23d9492a42d1803209bc0d582d107e23a8c32185ca85a3478c29f8623083a47543aa8fd10725087e31181cf0cf21a048ae80ed1c8206ac16891d5043d0b463d58fca843f188c8ae853f1c8206ac23386810cf2085c98b8b970916397c2a0865b21c24db450b92d6839f481c10f81cf01e5087e10f82d10baa138c2c8869b0d6a2c1a271c69b0c7a119c27185910d6a2c840349200843f01942cd869f01da175415f80e10a7e06f40cc821e8c2f176c4634551968a2a6a079c5d501e5047e8178aaa81e7173482e80350aa2185c08f85cd20ba00e492a85911df600741f491f901e618fa08fc5510c2e18642e6811f20b915462e685508b7b16f474884c114a5185e0da91f68aa3417401c8035166510061bd918883db1a1c30b87d70eae1d0c7dd840103d9137618a80548933140423c443387421a645ec4405a51a24540df43af8b2217f49758ec88507) (q (ReplayFast.packedGroup 6 0x36440ea871f0e46069a0eac0ef01a6364456c849f0752365c6ca847300020f6c65980271b1e0f3c0d3cc250bce06963ae84ef031f15ac6a440279632009c1ff845081a72b641d48d9508e600041e483c1184a363c38f802325b213541ed86f71b26319c3a880d282f312842528d99255e3442077cd9508e600042488d8f02f203bc1f9818f03233d34612418f824a008c96c86f70ea239541e28d9082f336542488d8f026f222c092c00107560ee46c881a7184903be07784911b1e365400084f7111e0ffc65980e107b503be2488d8f1b2a11cc24f80ef07520f146c8833f026e057c6128023024a4b620afc0011e9904de2488d8f078a36441d4800107f60ffc1fa83fd196600cc1ed8d49024204fc69c81370092309209bc151014a127c5bb802325b205d437a86fb034a1cf40bb85671b324abc68884a71bee0b8c72d40ef8922363c6ca8473000203bc6c881a70e2230946c983b900464b641fa8341024903be2488d8f091e36541d580ee824b3ecc37b40ef80022de443d851106b60ffc659803325e601d2069c34106cd031e1da90631e2102ae00087228153026c80d805a81270004024405f87fe1daa025c00115d63bfc6c78d3919ce048c82f8d9900960ea41e38d95105202942b380c3037232ca025c3030003017c65980a9184a02ac6c480011b3235246ca81910126031c6c281f30095031e0ab85670852080c95e8a930e7a09040bd404b80be32cc0558d89000236646a481571b2a159c214804b0126021c0c781d505a63634191929c80bf00046cc8d491b2a159c21481910126031c22a879b0f321e7c7d0873d01a605e402d801f00fa30941448d89045e017a069c0d319ce3524042886c818f36541ff80c71b1d034e6ca80011b3235242b384290322024c012812f0186363c06391bb00b5031e6ca808907e60fdc3998d9281870ffc8dd89f0800300045c940ad879a3dfa000c04b1b2a127c0618d8f015a309496c86f50df63cf47a9873d1632364425a84c91b2e34440008d1d1b1a34e40af80c71a9215ac85d8121216d02b60618d8f093e012c0c88d950126021405680a901de36246598d491b220ffc25a84c91b2e34442b58153086e034c6738d9b024a1c0c3828f5f0e7a347457a8d3902422ca2092c04b0cea36544f88b1b024204940ef81e31a7236146b7905a81df030c6c780a91966009c6ca83ff093e2c643c08fa10601030e6ca80c30856109c4438d9a818736540618d971dfe309409a8d48818703bc09b84d9009619d434080310186134c1a4831c8187012c33a86810542030c2648a7a826f03bc24f804b1b2a30946a481371a220a842648d910bce1cf411181511a720b5477442238ad6024c9a6817a826f36546a4856b05e2127c0c8809316ee054c00087291ebe1de43be873b20de1154277817b13b6183c2988c78800335240a9849f009606446ca80931f521f4c68e8281000234e45ed831f010103be6a48d8d01de309409b82199dfe365a09bc0ef184a02b46c48323040e055409b8cb31b2a15ac48c40ef82aa04dc659849f009606446ca8093003e04d46cb856b01023bc437a86fb1ea61efc39e820d05f234b485d80ef1a72048468882d90afd04de6ca80a9015630946c48d49026a027c6cb4135896a17c46c840818ad62c9c778404b9b2a012c09b8cb30432363c162808116f210ac21384251b3636446c984c1098e10347c94081858a04dc65982191b1e00dc09a8d97010230946a48d950ad602ac6c4819101262de41118ef1261a1bf432887791b3611541f98f0919b9088e162849f0432363c6a48081184a012c6ca8b790042339c2038d9b0b72364457e82231a21101e0008005058a127c09a8d97026e32cc6a48d950ad602ac6c4804b0322082464c8f0d0f3a34447c284c9072a364204fc15513a6027a162cb930095086609a8d970102309409b8cb31a9236542b580ab1b12064416282190dfa1de44604369884a364a111c0b90996130c21a41379a920204612801f009606446ca8ef10dee3e841118d8f08ae04da111c081184a007c0c88ef10dee3e846ca808507fe27c47f988ac810302140548cb31a920204090812f024a101c6734081815232cc6ca82231b1e0ffc09a8d971a9215ac0c8809313e21c14384873d0ef2115404089da8447088c6c8804b01122de41e185bc844702a465981351b2e012c6ca82231b1e115c6ca84271a9202a465981351b2e064404289530f3a1e6c7c28fa11fe6339c1808005072a127c2528864860302a465981371a91088e6a480a9196606446ca809307fe009c4a9879d0f363e143bd8fa124b63954929805b1a2211cc673812120d104d675283010446364402581351a910a0e24f8b18826b32cc6128d95084e13640c8809306d217c4381879d026a363c141845508af0fcc1fb832fa54a364a09bc093010a3fcc456805a826b3c4437b87510dea3cf400f842707fe2be458d8b191fe6115c72a8135026e18445b443018446064404980a9184a0b146c78037060201140108ce70796124439a806712350c066ca804b044636441628d8f084e064404986f50dfa1de4197845708b60fcc18045f1893e12e457e8d108603158479e8037079606441808d9322f2120e24f9258865f3cf411180a9058a363c0558d89184a36546c88b790ca2366c1e58cdd2156120c5ca8d92858b) (ReplayFast.packedGroup 6 0x3ac7c28482817311cc6c880bd1b2e0ec4049803f0ac200045bc80b901d63094077879d1f7a1ecc78884f319661a7c1ed85af06ea1dd42f040ef814202f46cb83b1084e00fc2b0814308aa32cc1f981d481d7364405e8d97076205e41e78a50817311cc6c880bd1b2e0ec4213803f0ac2127c27787b10f663cf43ce92591b2615e421d92750f1a0fcc659809b08a9001600280eb184900166ca8005196602e44508095817a365c1de8f110dfa1de437d873d012a024c01f856108aa10a46cc90b701de34e2002c0bd1b2e024c0008ef507b610341f98d951b2610940758c2501420ef40a1879d0f363ef41638045000a3e740f983e10b72076a075c03b000217ca05cc349017a365c00080b1017202ec6888d3902b204dc65983c1045e03ac39487790286063e0288c248287024c6ca800107b602f46cb803f0ac202841de8222826f0d241e080b91a2202ec69c8159016202f46cb803f0ac208bc0758f5f0e7603be6968d48818f0ef46ca40bd807e2de40638143031e04dc6c7803b09220d240778803245602f429c86271c6a162486d41379b2a04dc0c7c3c5018d050e01f800101263bd40638f4d184a2de40fe8d991b2a10a4056818f1b1d031e000803f1e9a30942b08d91018e36541998427015a363c248814307e6217a0fec5730aea07f20a1c0ad1b1e0284049803f0ac2000459e922b19660d2c7888d930dfa0fdc9b140c79b2236540008f4d184a109c06380ad812600fc2b0814325b21d9c3f24093807e158409080ad196600cc09f8d491a7205441278d8f1b2a02940bb873b1f7a4b640498c24849f02b46598d49027e34e40a88121007e15846ca80a502ee1cfc3bc824f1b22109c40e815f0666088c22d823304be362212ed32b1849093e0568cb3007e14ec0008b790fea293c5c883c119d1088e1f9840d06d211520c7c491204502b601f81210ac202b46c7815f184a35246ca801f07520ccc1de83491b2e45ec5f4401f812a3c4400f86fb1b321cf468541759b2a30941de8333097a365a069c15315ea12940698736815b0484000819115f2365204fcf11012a2bda040c201012100fe6ca803f1b2e063c0408d8f015a0f3c04f40d39e7a3d4c1ca800901d5027e6ca8d4901a636640408d8f007600fc6cb80ad07523094111809f02ea32ca04fc0a500023bd41ed83f3081a364c21284550f3a1e6c7de82c71de200141f08f9d03e63d846c48adb013e3632111cc251b2a35240698d990102363c01f8d97015a0ea4090801f196604fc69c815113b6088c3928d10803f029400f8f110dee3e8402d8e2107e60cba111c121184a034c6cc803f1b2e365409f8d3902a2276c39e8e9d1b22179c0d3c49f02f1034e0408d8f007e365c6ca80ad0002034c0908f4d184a35240d384a10405069e92b873d0bce080a069cd95007e365c2b185450102363c01d80ad01a639ec68884a3034e30941e184cf1155069e1d481a704070f046c841a78142058474b824d210905d6069916711c220ba0b8c1570f3a1e7c46f8fbd0e7a3c445d98cb3046204d67ce8d88810300fc6cb8d95000202046cc8563085235247a68c2525b21e4c37e81210ef2050c3f240819a920d7401f80ad00020204688816d1e9a0f4c21f8e9a81030204092c15f184902060a98d95007e365c2b580a5015a0ea4000802325b2020437d86fd063e1cf43bc8af50242050c3f2845d085609046cd81711b1100fe6ca8001032204946c78d49014a02b41d492d90dfa1de401f8143026a36642b38f42828700041f983ff07b632ca09ac0d3015a04d42eb850c807f04946c792d90dfa1de437d873d0dea3d4c01f8d49014a02b41d480d3019a00045bc812115f232cc09f81431a7205440bb85671b3204d4957850d1a22088c68e8175114a49ec3d24125879602b2063c3cb1b1d02b66a481a7015a00741278826815b00040639233184a080c0568d8f024236540928af919650496092812100022de4019813f028634e4111815114c201340bac0a50002309401192d902ea1bd437d831f0e7a05dc22387bf040208d412e8d88844726c41c74203818e034c28941a7818e02b46c781251b29031e6cb80d3148a365c0698c030d3e365c0568d8f093e36541db8203184a4b6437d875d031e13c2056c0c701a602b46018d96818f034c28580ad818e02b46128d95018e069c6c883b31a9204d44398d98818f127c0d38d911b2e088c61280c707e636546a48427076a254c3ce8f851f7a1f441ca40c7834e36441da80d3000248ac1a58d93018e49646598785167a04fc39e8d49024234e40a882a193b63652111c03b000201320d3c03b01a62de440180ef017a162486d8d1b0d26290c28440ef8076200c1a48e6081a736540778d9701a6069c1118880845f127c25183a7087e3662111cd9501de063c6cb4203800248ca0d3c001076e0ef46c78c25007601320d2d2331849034e0778d971b2a034c1018d8f034e36440bc81a4834f0f2461292d90dfa1de40c7826b1b2613542dc83f31b3610ac3f241a581de080c6c783a91b2e365423981a51b220f2461281a725b106961018d8f075203bc6cb8d9508e62c640d287848407034c0778d971b2a0f046c88d490ad605e445541d59e221bf43bc81d5094236646a4895307ee49d46c941d59e22069e0d286fa81a70ea40778d971b2a11cc000849f01a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c6ca405b8152050c659401f800a007c6cc816900b604848fa811a80b736546cb80a91966007c6cc843b0f1a363c0028ce708ee00a402d8d111a9215ac7ae405b803e36640b4843b000203047738af104da0c3c15940518ef61e744a9401f9b2a02a46598d9707aa00146738563003e029c6a4815700fe02940bb873b0e6e3d7c92f8d1102ca03040408d8f081a016c0288001012202ac1f54081814a158c0ab81770e6e0f5400083b700a2020403e40a7815232cc1ea8d95003e00ac6cb856308520014673800102422cac1f9840d1b1e00a423b83b7014e11543ce8f851ebe1dec3d98efd24be0d9c1b584f31b22344419e8127087215fc34d8f3b23c9029e6ca80a9196604840538134803f3094050801e8157178c100802b2432006c0ef81c902fa2c846c281c10e9a039203fc565000a339c19e834b06a2363c6c88477075a128403f40a9800a339c0048d48813f00146738009825e0022022c43f06a20fc42f184d507e6001467387110752157c056816902de1ce439b873f1a7235246c68f450ef2048c1ec8ae1058236546c28ef708aa10ac6cd401f9b2e364c0028ce7184a00846ca83bd0ac610a402286f50dfa3cf43bc845507e6014400f8d8f1dfa017e26a8d9080a33cf46c98439087a36446cd84a12171007e6cb8d950ac630941de8429000a339c01080450dfa1de42db4009803e36240548c25001200f40028ce700a202d469c80b31a2216bc02f903903be078c44f405f82ea47f200fc0a9000a339c02880b31a22002400f805f03be027c1d4833302ea0d248ba83a6813f02a46128009000a339c6ca8025013e0fcc1fb8d93069649d46cc81371a91017e612800519ce01440598d11016a34e40b280b10012007c029903907520ccc0ba8349074e2f0434d889d1f22056c6764051801236540028ce7004a017c6cb805100b602a461290451e2102a6055800880b70ec40758d9080a3017c6cb80091b2a026c0028ce7004a00046c983f700b61c0c38d80d10152309406783a900a1033e004800519ce00946ca8d971b260fdc0548c250136016c3848779084a000422a84db1f724cac6c840a9877a027a02fcd9501360014673802500be30940548d9310163882054c05f184a00246ca809b000a339c012805301de063c6c890450c71017e77f80099b2a001467380251b1e27c43818f850e3600241db805e801336546c789f10e061c6c7c2800519ce0094004805f9b2e033c0028ce7016602d46888d391f5e47f41418d90801327c4381871b013611dc40c800900bd007e6ca809b000a339c01281791b2e007c6c783b708ee27c402f87030012102a00fc1791b2e19346ca800519ce0094000801f1b260fdc21280a9077a30940188866803f064407581791b2e36540008d490ad6007c12e419182f2365c3268d95000a339c0128d910762109c05483f71b260d2c6a48427000a339c01283b101520fdc6c983f3013615ac7cf879f0e7a05dc0ab92751b3105e63268d95000a339c01281790322069c6c881a51dfe363a0d2c4270349069e04d800519ce00941e384b5097a3664688815f01661c847d08f0b13e2016c0688d8f07e611cc01889a0832305e43268d9501360014673802500a606446c883c70e22364c1fb842500b61c243bc8459034e426c0e141a78ac20f1c38884190aaa36642a3888e832319346ca800519ce009421381911b1e06961ff83ab015106460bc8001079a01420bcc64d1b2a00146738025184a2be46c781791e22027c37e83f307ee1de46c98191254a36620c8c7e31a91063e1df871082f336546128af91b1e193404d83a9066603ac84d8d9315ba366471083f70e061c247af877908b215840af85d30a21057e0028ce7093e12f49718d10828700042068b3d069602647cb40ef8796127c0028ce701de03ac96684bd1b3234440b091eb1d261bec7888eff184903be0778d94826f0014673812f0ace007a077c0ef11150496000805081df36441d88219066503ae1d4800101de03ac0c740ef9b3213541d48711093e00041f9840d196603bc688805102e903be0028ce702c247ac3908fa11fe63522075c3a9259a031c6cb40e5843a08a46c48d8d0147028c59740bd893e12ac8fe8d10807f408c01f40b987e60fdc1c38037196502b60028ce702da05a46888d491a72048c57a403f807e363c2b08d95000202b49b48c24815b024c6c983c50e2102563aa8cb281274b643b3826a807f0014673803f1a2202cc6c78d951b2e024c61292d90dee3c2c84540939b1e36546cb83b7000a339c23b83c910f900fe2bc843f02da157a002cd9502be309401f80951b2200146c78b79015a10ac2e38d9a807f00146c780bd1b2e000401f83a90776069201fc0b91a7204946a480051b1e02f4049803f0ac2000401186fb0e7a34b465980331dea0f6c0728ac5116102e605c80bd0af200fa05cc005017a024c01f90a517464c72011c0231de102566ca80051b1e000421380ad032100166ca80051b2202f46cb809300020ec404a879d1f7a02e46c980eb19663c440c840eb881a0f6a04ac0051b22025407580bd1b2e0ec4213803b007e15840af8c25014211541f98aee81d7024c0ae40b9817a365c1d88f85034e496204acd91017a365c1d88427012600fc2b080010172005c1a58ac51b262cf4659809b07ee025422a8c250f3a) (q (ReplayFast.packedGroup 6 0x1160028ce7016600ac6c78023008a001a028c201013e32cc0158d8f006e00045bc8215041e36346c28edf03e210542098c5d04b5012e0028ce7016600ac6c780071b2a159c05280091b2610bc0ab84590f3a1e7c7af873d247a03a492f8ff702f6127c1408d971b220c7c17c8b3f0616363201fc00519ce02cc0158d8f0046001c6ca8567014a00246c9842f02ae27246cd803f08b21e747af8045a47a3fdc24f91dd1b2100fe0028ce70166001c6ca8567014a055c11a817b0b721cec6c88f5f1fed00ae011809f1966001c6ca85670012364c04989508047001c6ca8567014a00246c9842f000a339c1d480231b2200ac6c7802906820fd40498455184a1e741e3877b24a2365a015c20300470ea404f8cb3000e36542b380a502ae00246c980010686008c6c783cb1b2e128469387851f0a1cf43ce804513b5008e0048d930686001c6ca8567014a10bc1fa809308aa30943ce801f1f0a349a00fc007000a128405e84ab0096365a003c0091b26001c2128d94800f007c6cb80071b36008c44b8c25013e01cc6594023800e366c01f8d8d02aa007c6cb8d99000a339c0008023184a008404e8ef100a21bec106873d2142017c0564023800a339c6cc80071b36000401f8d8d0056016c10690a102d234e409180b502da34440aa801f1b2e365404f856b0f1e32cc0698d8f0046364202dcd99000e366c221803f1b1a055400f8d97000a339c00087bf0e6e016c0918d3902d2024410e8d89064605ec02fc56b1b29016e0aa87bf0e6e0a82003c007013e32ca003c01f1b2e001c063808080a33d447784007800e363c01f8d8d042a007c6cb8d9502aa0004052856b1a5e20743bc80458242088c59e402387861d52003c0091b26007c6cb803f1b1a055410a8023184a0014673800700e632cc04b83f925b6412a003c01f1b2e00fc6c68007005702946ca40078012364c0aa8215004630941a0800519ce11dc0148f8920962d0438d877b1f361cdc1b383f307f232cc0158b2b243204840ef80a3103236240038edf175a3612011c3bb013a3d44011403f803e365c6cc80091b26001467380011b2a027c052856b19662b6c6cd803f184a008404983bd1de24c346c786fd0ca21de46c4822304bd00fe04f8cb3003e365c6ca856b1b3200246c9800519ce01cc01f8d91008a363c1fa805100b501161e7804480b70fd49294045813e025201fc00115b6366c0b7843f00b60244100821b1b12326432887a10ed218d200fcd99003e00fc022809f012a0cca02dc00900022b340b78be51ec101166cc801f1b2200246c9842d068600146738045184a008404e8b2c808b011401f8124808b01142aa8d8f007e00246c9801f1b2210b40028ce70ac2365405283f501261154612879b1f423fcc04a4045803e36440048d93000a0114673403f803e36440048d93000a339c1d4803f0aaa011624f84b924b202ac688403f8796363c0048d930ac2365404983d11849007e1e28005096a426c21f83a706a6007c9ae803e803f007c6ca8045096a1442022c5d306b5007e25a843f074e001475d803f0a1500260028ce71a92007c0048cb2803f35240228d9902ae017c6ca8d49008a36642b38429014a0fcc02d8d8f014e048400f807f0dea1e6496c845501033094039c3a90ea9007e02f8d951a9201146cc8567085201cc6c880a507e6007c040871108aa0f1c0b88c24808b01cc6c88d491b2a029400f84b520ee0112053cd49014a3664053856702ed01ce6a48d95000a339c02d8d8f016234e405a81510246033c06880a900e60004100809102de363410a820d040e366c6c485f903e222240eb40d1800a02c402f840f028d033e21380a500520b2a058c0a900e6017c6ca805b1b1e0eac2138d49014a1044207801f00022de40b4809104021b342ba85f5093e12e46888153261502a602f8d9500b6363c1d584271a9202941f9800519ce366405381570ace05dc22a81230f3a34e47c280bd163101ce02f8d9500b6363c1d584271a9202941f9800519ce10ec6cc80a702ae159c0bb84550242048c3cc8d39049a4394688405f9a92001467380011b2a029402f808d0876366405381570ace05dc090812300e64a4469c405f9b2a352402d8d8f003e001467380a900be127c25a84b91b22344421383ab15aa02ae74a923c80bf017c054801f0156309490c80b10aea15cc1848242816302ac612921903be2cac090802b1b2a109c0548d49014a001467385f51a7202d40a8855707da05bc6c68b0f1b0a17e476f8d9b1b1208543288d068157365404080a91a92001467380ab0ac217d43ed8d388157365402d8d8f25b21bec39e80a91a920294056855e815335246ca80a5000236640ab8567014e05dc090807300260fa2053c05b1b1e007c39d87371f7a01fc96c8c25014e36441e38710814f1cdc03f808100b6363c39d8fbd25b230947c28d991a92007c0028b19017a0934025c04b1a21020602d8d8f07520eac3888d9080ff127c02d8d8f003e3cf47a98b191b2212d40af8d98803f0014673801f1a7202d40548cb31b2e01fc2068d951b1e029c61280a101021c62053c07f015232cc2068d8f1b2a0fcc6cb800519ce029c6c892530ef61e744a98d48814f00043f540818246352203fc0a9196600d402d8d8f015232cc0008073024235240028ce71b2e007c69c80b502a2) (ReplayFast.packedGroup 6 0x3bec806418b8bfa4bbc2ff4185896e0ef40a8418184ca04aa0bdc0e7072505e618981b482ef1a6497e4175830a060c8858eae82e316bc737400380060c1c3b0416391b649d4267405f80be1744272405f918e232c0b191b7223a017c27241638b0a058c427813902e2213c27291b7223a14dc326821f0b360ba443c86d912f218b43da91ad11fd05c62c2860702e229bc72941718baa13920b1c16302f2149c0ba84d902e22254447868d02ee39c20b1c16302e205d40bc8a350b361a7c0d785e082f305d426c816302e205e451a90ad101d05e60ba84d902e242b4293889282ef0d74692417582ea1a7c8cc85d109f905d645785250f5105c6294883882cb14944934163a69e44b429184d92242149c2a5889082bf3b2497581ee82b7119c5ec4151896e307c1dd8d728287207c41e8173108d04f6415886e826f2cdc77941358d0e205a099c53719aa4d12098c613137104be30683610bd504960ac86e282433c5c91f40ef8da2140c0778c81174614dc359864910ee169c5b340ef8ce6119c32486b281d7465c364818c81d30b2469240d3856e034a072c4eb190d035e2338e8d08fd009e1d58026800f003c00340d3860a1a42068c53108f9033e1138c8e818f0a04076400b8c8e002a061ca330bc1010e2368042818319e49b640bf8c1e415a05ec489148902e601e8c38816b141c00e40b18c1e1bc43ca878b1ee60d842c18a24815f06c4000405786ea2b64280897907c6324c77a402184ce008413f85410d6e17842d485ad0336065c86c819f05de2f3402b892d015e0b7496b80c90b7639841ab85fa815f1784010819f032e1adc133827f0a8216a417790d90b5a066c02b892d1c821a6c058801d1e960c444a28ccd1c8a0b842fc84fd0a1e076464b4057804217840cb819f04ce09fc2a086b721b239042d482ef0a1e16b434d819b00ae02bc1ab801b242603247a582e10bf22512057c5e10042067c0cb86b704ce09fc2a085a905de02c42d785ad03364364720850f09fa015c46c869b114e2b2c17e85bb0c8e463418782d71726145464b89730476298202bc26704fe1adc177869b0c16468c3ec81b50b9203246218b990b95008613e8f7f04ce007401080bd044a015c98e80bf0bc202c413386b717ce02e202bc021016a060c01c8f7f04ce1adc42a933915ca241c34185e103361f0405792c51092066c34580b1003a23644598a6100ae235448889671b6502f601080b50306099c35b801d1d5a466c0c54021816a060c01c812101c2035c97b80bd0042099c35b80c1237e099c54282aa8183099c35b82a5055246fc5ac40218502060c7bf82670d6e1a6c8df8bd3055e13f4287802105ae35046b38c491a32158439540bd816a060c01c92f701c23dfc00e8267044a02c413386b715ca02e627e850f152102d605882670d6e007432a80e11a7e02d430d85e0816b13f428781d91b8502c600e8d3f04ad02b635b928d037d02ae9418265056e49ac3a28e4103021882054c09b018502763858dd2812f025c28288ce812f025c466809d0c2d029e28280a3857e4c9a04ec09d09b204f4465409f86ea14f427b80e104563c0480f90e102c63ffa04ec09d09b21a9c3ff87bb013e028c0d788791072226c17586132165028e27b91d507aa38ec45a409f8c321ad404e84d90d4e1ffc27b86d701262c443dd886b116a490c41c409d8a0222fa04bc501117e025c2e884d9013a1a3435087ff0f76140427b8505118e183404f886b01460dd430e8e8908ca490c28d883881471a8440387b7100a1bc4326889b0e4e14b453b87f30ad9027e306864d012621e436d8a7709ae1c9a04ec4f71169025e27b88b509b21a3435087ff0fae174448588ca812b09bc8cd4093860a0192040c537219d015e51f8971122e280c02b823716021d6203fd1cf187d01f649a856912d501d651c8ab702e62502039c3a10d324d9427b926c80bf18cc0c9848080b7108403891010af501461788b53138d012e30688c6808b3e9c9248786807f1b3c792402b9f621d6a011c72d225d0086453827d148637a452880cd14c644847f187ff0f4e4bec525401fa2fa1cc2004c9a30569001e00a8c90800300046a4400585ae3dd2000c001000e055c6ca809f014a159c659802b1b1e00fc1f98b3d024205dc39d801f000e36542b380a5013e32cc0158d8f000200fc1f98b3d024200dc03a80230012364c0028ce7069202e41c484730a7e051c0228d1122da00844a840458182065201fc0071b2a159c05280091b2610bc0ab800519ce00fc03e8f89103a3f9c39b8f5f0242048c099813102f634e400f809f196600ac6c780371b2a02940048d93000e10bc0ab800519ce2ddc1a490e51a2202cc389925f008a127c6cb8d9b167e1944327808d1b12398c08d903f10a100fe04f8cb30056363c01b8023000e36542b380a50012364c21781570002080401f8d110096007c02d8d9b0412083c6c48d8500a240fc326812108b23fb40bb401f8046027c6598d91003e1d54199401f8012364c1a18fbd1f0a3654052800519ce349c00f91731849016e1a4844122c61a642e18afb098a2782025c09f196600ac6c78037000e36542b380a502ae00246c980010e761e740bb817b1cfa048411a807103ee362201fc201000e36542b380a502ae000401f8d89009619340288d9b008a3d7c39d8f4702f5))) (q (ReplayFast.packedGroup 6 0x4b602e853f0c2a29e40d78ab501c208ec0978a5524ba2aa40a3868d020a456c35192df1c5a11943ff83f52305027e29f859b01c205342d2806b06ba349404f90ea814f0384053821681f708a471140f5a4ba06f419882bf238a0dc41c08f011f19017607d806503be166c93582b7250a09942a191210c2a077c2cd80f50d3a03ec93582b7250a03340a2805d05ca09a435381eb0ffe19a43d3847a81f7077c02e936b0d3e0174174883501f61b6c0ef917f143e39a46418a1081f7175434f8a450d4e01741748a050ffe448430a8f71143d03d603280ed00ba0ba451480651422028614f8a1e80bb44844c84037806e184c02e80a105da2032050c0371266184c29688e880bb00dc47286130a6a23a201bc993156228bc49c8173046e40948e1883680634ce40ae8e7e804f1adc26e402580ce0afc012803701ea01cc033803100ba1244946914b0926009c8a6834f014204b40b0815101f6222a0b0c30b132e2c4c5f28cb9054505462bc855310c103ee18a89cd01f504b60948127053a296418a89c701f7376c6ef83b11bb9028607a80670141017601880f500ce19b40504031804a00dc07a807300ce00c452c812714c500c60398ca701ea019c0ef849f1aca00c46b083b11022359c2568d5e8063359404d80271abe088458d83b70dfe359c91984b52076265c6b48d5503c23572013c3492295009624f806700e603d479680fb057e028466d8037194e04b46b080271ac60d0c01281df1aca026c1fb805d0e063e1469388a71fa5009e03380f51e5a03ec05082bf006e04b46b08ca700e6127c2398031251a009a018c06700e603d479680fb01420afc01b812d1ac2329c24f84730062009e6af80271ac900c648a91ed00623f4c445412d893e077c25e84b509aa358c6848d6902c2336c65380251aca026c1fb805d0e063d7c8f540fb80e62e1c09680fb02ce133a07dc073170e4a3407a846700ce3cb4096815101f5059e1a48b1682a3023439981511646028415f8d691a5614646b14151899e208c268412d9e5a00dc07a8067093e04b40b6816902de0afc64d80a119b6329c6958d5d1a1222345eb412d9e5a119c2ad843f18e2019c0398b87251a2bc201bc0f5165601cc033803702a2059c336812c82cf12448a58349091a222a0a8c067057d00de03382bf1e5a03d40398067165600dc096c0a10442222a01bcb2b251a245401b801b0692222c9408fd281eb0384039801d08ce4acc29f806700e605440b3812d0d6e060407a846703261822096c067025214fc8cb82bf062a27345d48181177604b20c0c53f232e3cb4553862882cf14fc8cb8129057e3cb423392b306ba3aec1b98631029a014c4458899118a22f4296868708923db4874833482a314fc8cb846725663cb403983090db617345dd812d00260d2c32d84be825b119c959853f00e603d68a18388814301d409388f480f701ec25b83b702a101ee0c28c1880e7064c92e812d06fa0dbc1bd835d00f62b641d4806708ce127c8cd801b26464d7c43f812b00e60e8426685d725fe2c8c07a8e9f057e160c2ad8b3d00921754211816700ca24e45f68ca10faa0e6405087890dfa18e20b3cac10b461f743cb9193156e2b1c3e38a8a825b13dc033866d211a4ad43648167025a0afc458839d07a63bb418b81ce82cf423495a86c909ee09f445892e5096504b613e84fe8237006430f8599039a062a06bc175003501ee27b80670cde119c33d867708664852033c467030209940338ad909ee01ec1b780d707de015406cc03d0d3a0a2c07b8195052a0ab206bc26500ce01ec34e84671d1a13dc14580f717a501ee34e8467211a4ad436280391d1a13dc233828b17a21c52033c1990322069c033827d0ce1019e132807b1f061a742338e8d025a4b3c0d3819101ee0ad4315853d0ce20cb406c88a701ae0604796849b051e06940b380f70c560fcc34e8ec102361b6c940864d083a3e74033830f074a190c0e181d5039235fc6a98d7b1aee084c38341d59846307460d8c13185e1c1a0e4c1b1252a35620e1cd471a9a352c6a88d8b0e0d036606c8bba834f01ec13290f4825b119c132807b17a21a740cd8389025a069c24d412d88ce099403d8bd10d3a04b40d3c0db1c2904b60c0807b04ca119c5e8819b071204b20c8c26500f616d47c1407b8336035c0c084670d8a01ec45383930322070c0cec27d0935064623386c5114e0e4c0c8827d05264ae424d419188ce1b1403d818104ca035c0cd819d002e229c1c980190cee1b0c35b869d0b960b0c777827d03fe3cb424d8cfd144e0644926419d88ce1b148a18677034e070c8f08e6b033a13d44d5804c838719dc34e808906060e4c0e0829305324d2a0e0c5cb0c8617820d3c6c508ce19b424d819d011248cc8d9419d8d3a4784735907d17124934453819080f701ec36281810502119c24f839107460e9475191e1033a19b424d849520fa3f5c25e88a71eb2145c37383930e160f7c149842f016e38ac2f28fd503e630bc2f68f551f69067623386c52286066c1c481811d4619dc458819323fe216c13e806f0339069634e80f706b2001415a419583220d2c546419187263c1c02a404d87263b8402640d78b9e0644132919709f2119c8dc869d10ba035a0c8c19109f2099434e84670d8a124c3fb85d7007a18120c8c4f922ca1b24767418f9166) (q (ReplayFast.packedGroup 6 0x441a4869b04ca23c400983a70256005e1eb838a8027022404684390b16389c30e89148017005c00585990052074c0e2400b802e1adc1a4869b0026003c2c88a952402427400589a0802f1adc34d8265002e0084009860b1d52032408986830b56434a010c0170d6e1a6c1328029011210e4010818700761a0a010c3490d6e1a6c01091af030e331c811403b80221adc2e68acf122a121c3118b97207900a600886b706920e9c13784670e1e0e2a00bc3490d3600a404483a70326019c35b82650026005c5f3827080531a6c014808d062244344f581cb002500a635b869b04ca00a4170803b04fe064c0df80c91d2100ee13282e1069200ec05d8cbe8053071c048869b0396004c007834903363b2c069811707120e9429e8e34802f1adc0a2819b04e1004e35b800d84ca2f4a001c2650006005c009835106a6003402a8570801b000c1a98013002e099400e804f001a01342b8400d86a60d4419e8013002e0064132829705260a541aa88f10d6e1b7c28b85e51e3a3f544d18f7507be17b42f48159016e05fc13e86e309522b6c01485591eaa1c2c006812315ad000e453800302d6007413280790112268c1d386b71c2d01e6001815f02d60ae403c830f087e00841d2850f0102144203cc003003a05ac50b815f052a0a4c13280791c2e0e9a03cc391003a1b9c28b80830bda05842dc812507bd000e0b5801d00061adc4d183030df21b7c1db87008007057c2dc816b052a0a4c15c8265003a0a040018085011a05bc1888303074e3a442bc80d5093e119c2378a4500f601e46608dec80070994748813d02be0ae423782bd027a11bc23384c1093e057c2dc816b052a0a4c15c8281114e08e406a80030d8e1b2c32f857700f2291403d400382be0ae41d2816b052605b445380d50982127c2dc82950d360a0400186c90cc23a8405e807900f708142ae807b257e06c45df8c69085631ba001c01d114e198c824821b021640642bc800301e606d2001c01d129a4dac001416d84fa057a09ec15f02d6007415c82650e220e9c5189037011e3a4418c80210b9a3bec2bc84e104fa05b403d88cf027a06d413a8470827b448443a88f50cce04f20b6cccb0e2e11ac08c8aaf1d5e05120b5c69b04ca05ac38883a700aa02342e085b31e6d05ae1d291e104ca3a442e084c525ad000e17882b9003a2e1c0018ca5119e207c4b1882482d323cc442416783263c6a078c39105021adc35a86e70242478404185e5052a17b428b820502c20f7c0ac80f10dc605f40bf82290c9619142f441618d6e205442986e282bf229c1c9869b04ca3a442d985c11d9a2874892816b098a03f20aeca2f25d2287a015c315132e00aa0a8c15f16a105160cc8e4081cb12c42a140d383ea417205ac35d1095026613e8098816302d450a40a1802e22c478040258b361a7c0328127043e03b404f80a10a7e02c430980e5004a01a41cd835d1116051429684ed0892034c35341458b36027c34f8065043e0394050812701da0094034839b0162184c1ae89bd1d1d0396058861300ba019409380a1013e03b4072895d128e25a434786a3100a1bc40d7898b0896090432b40e5816201740328127043e028404f859b0d3e039407a8c8881cb049c4b9852d0c2614fc1b084490d46034e3ff87910812014c5a440b180ba03b4058897e80d311ac234811b00d2006a058c065024e087c050869f0a7e0c240d786da814303b40508a7901da028454b809f147a448430980e511150286050829f013e03b452080a109d21bcc1b186a70cd23942050c0a1013e03b402e80b1147613b407689b50d4a20243b988050de225d410f80d314da1834227812f0ca6220c4f140d38e8e481c46989e2816302c404f888a8163184c27683611bfa1a9a050d121013e03b410f806500ba1a7c50080a101a6281c4ad89a913fe184c4a5861f0d1e112435087ff100a1e440588403215e286a069c0ed00ca0a7c50840a1813e019434f8a01224203b4505898f152e184c643409f813e051405080ed00ca284403280d3143d028603280a1013e03b4093869f1412028c510829f142505160a28126813f049c04f814580ca1a7c051412f85c62322069c68d068e137c5b5409f8142034c89080ed00ba1a1464486a30ffe1e9c0a8854912fe027c8d889b714e229d47db84610b39027e076821f024e019404f40d381da087c093806500ba0b8c64486a30ffe034c098814481a70b8c04f897e8143034c050812f02ba271414f89ba82bb184c032821f024e017434786a30ffe057417189b9028b05144c2415d8d1e44840a8c6131b65051604989ee825f497409340a1824e4c840698065014228a2069c06501da2844093925d01da0174069897e825b099c11240d38baa03b410880d3224203b43ef89b681a7087c03280ed024e0b8c04fc9e90127099c2c9405d80ba024c07680d3235a1a7c069809301da017429e861503be03840de812d0ffe1f5c2d285a122a2027c1ae85830cf209440da814722560444769854c81a7024c076805d0c2a077c2cd869b01a64dac46b40d384ca007478082b7250a2b648de40938c2a077c0498127228a25ec9b580d311fd024e02e861501260d746fe812d8d4e1364763911c8127166c02e80e1025a14fc30a81df1a4a0cc426c8f01028e456c47686a724f204140da87ff05d2024c3dd90311445) (ReplayFast.packedGroup 6 0x1a0400381b901b2033c7768087008e0bbc06f8085039e0adc073827d07ae064c0c184e3166623e418c40df80be119c26c80f9098615e416782b704fa0f5c0c9839f006d036602f84d901aa1a0434e8f6721bd035634e82910d05031626c86790d6a19bc33b867b00be0f247b589ab09a610ec0dc8295029d01d653486a2801b00a40628197033e01d444587fb0b5e003446c85b910d103460ec8324819708dc120897c818b1a7c2a040c394f246144bf40298d3e231c01280290bc102f62cb888a8177183446140b98d1e26b205bc8b3111502ce001810e812309b418782db05ba07440888090815b0d942cf80d080af015c24c40a98852206a050c813123d026e01b8902811b00540e9827322160162028c281024e28bc3478281024e1a8c4048773100a1bc43ff87bb0252178c046936712720c9419482f1138e0be402881732102264c558810501362afc7df8e3f085648bc697409b8d6a186477d8ba707aa1542046c68f0502049c35187ff0ec604a41208237157e264c9038747036e38f44fb40838bae000a040c3b7111501f6410874280f71adc68f81b480f3017c3974075803a000c094405984e633ba027c5290e8501363e6856e807b0dd420c403b8e822df2014c003043e186435a8003149e049a011c9050ea6248a010c2f103463ffa009c00f0ffe1a143a1400f801e1a8c34688b4801f004c010866d1e5a3be423386a709b21a8c345800304ca036c14285ef074204ac0d580d9001d00860098067003e213c02e88c68027000c0118021002614942e8802908da233443c88c7222221ac171803a80531a9c1d0802909b2001c66040138ba2008455183a1002600a43518665153600f459d87cf0c560924037836d1cf20d7484487d70fde2a6c0118a1f00422a8c35384d90d3e001c82a801b1ad606ac88a403d804600845518a9b143e0e8401486a709b20994003803b05c621ac35b819920aa064c442403b8c1a1fe43514029a276213c0148023234e213a014c6a30cca000c2e88139118d008e00982b70d4e267401184d918fe174412940238d4e267436c8e4b0d4e26742e888c70db2008426c8b3b042225ec912886b05ce31fc41c40218baa000a00fc5d10005005e02e898c8027037c353400b8c4e4832002c42b0151000e445801704fa229c00f8017000a000c00e800b201a066c12b81d90db9002e0018005114e008400b801f0016008c32082b904ca0a043ba86d5174e1b3428785730eee1ef40ab80130b7619742d8863d11f61b748c88ff1040a4afc58a93110b7d004e001800b003e008c01080170daa1b342b982b9174e143c5c482652382148452787750b9a229c0028663261e004c0cc801a80273e7411684d9003a47e479483e921a6063c3ec807d0ad220b40094023802e229c010800b0ac20ae4002800305021b1c36585ad0bc2196432f930f0c821b7413b813700460a647a585bf037602cc3de83231789008e00180050016229c2d680210d961b1c00b82b90bc2196498782770cbe1b7409b86251e02007c01185cb11f619f49ae850f093e15f4320856120be1ef42df8153036210dc5f740238ce61a749ae850e8043229c002800314cd002e00b82b9000a002c33c86c5004206742894021800a005c15c800b0d8a02f40018bd517960eac5f0400b8016007e0028003114e1452005c0170572001400182650a22144c0338f83003a14442898331114e1ef42d4800a802f0014001800d914e22ca002c5af000a000c006401391c623f449b81e71275003e33b92b9123a0152006c69b00260ae414a8299001a19dc0e092b8801b004c15c85e104fa00f434d82650fee05c4202800d0a7a1dd432d930f0342003c8794013807a1a6c8ff826507261fdc0b88aa501424c3c00d400f80ce1442006c03d0045002e03a814300ba23d2002c69b007a002c13e82b923fe000c132801d050216bc002811707160e144188acf01720d34888862b0d821b8428b84a900aa216c2f086eb134602cc0fb866315b61f8438540058b5e002c01e827d000647fc132801703be064c0a2800f157633f41a5928d01960de41f98e85000a4b5c0d6800d095247841ee84450df24084211843d0e3a424c04d8106800b18ac0a2801d000a004c81681fe802f00f413e82b904ca007411581a1238a0ad42ca853d0bc2030c2e5865b0cba0b447c78e5923c6268c0b3400f801616bc01e827d23fe099400e8193001e02b49468bd30d8a015442d8f1d1346051c88c400f84ca0514001801d155a003c14980130d6e19dc40a85ca80270ae403389df0a223a84967400f9d76099496b8055035a00362da801e8017099489281ab0d3647fc1c98265020205c41c180a08007000c0098017001e0d2400591ff00420032007c00b0d36099400e800f213a285c2e082b4801f0d2400591ff00422a5400782650b12045c033816880431a6c132801d0d6a0e4c09082b5142e0e9c24f80f0802f000c005869b04ca00742d9801701ee031484e87110d06285c02a4017a3fe1a6c01084c51f0212f435a8194801b1a6c00640138006061c00a91ff0d36099400980170042131425e81950d05008684e808d01f9005e00883490d36099400e8021074e06ac24f82b1056a03c400b805880430054005869b04ca007421c8a1700aa040415a4017802a00441a48265074e43d400b4013802a)))) (q (q (ReplayFast.packedGroup 6 0x240064005800a166c037818311f10016093800f0ffe001403b86150042287c153800d0baa01c44914021824e003c3ff87d70b4219942c185a504da1adc003859b0d0a0d8c1b287431116451c5e6869b0baa01ac3418021004501de093800f0ffe001c2cd87a30a6601dc63d884080ef0aec8d84005909e474c2b080070c2a25ec3e480070c2a049c00787ff00e232ac431800480e3003c40487730ffe1d5c50f823d05e22d440db87c4800b001c00683a9024e185400788050de21ffc3ab87d7195607644cf8e5d25ce3eec0028f6280db1494009406b800e11cc093800f0ffe01b43eb92390b4a148489089fd00d501b63eb8fcf0b36446c9999238800f45fc9b586b700e2003c3ff87d704ca01b435d859b00ee3b4478092550b42160c34d868308e201c435d800f0ffe1f5c2d2835d001a0e84042872f036a001c044408580e2003c3ff87d70d7600341d085a506ba2014378806d0d3e1754042802f0112017436d8b25133602340ec80bf12fd023654b813112ed022627d83d2810b003403885d50742166c92a8f01001e20243b988050de208ac105824b0c5e0bc40ec92e7146e29244cd407784fa0374006859b03424174757813f0baa095c0ec8da9196e079442740718b361a7c10f82bf00e2099c8fa92eb24aa00e40d081871532293404780fa80e3018c4a1406d8d7a1aec2cd800d001201b4012805d001e1ffc3eb87bb01364974070853f25ea051c0828f950a3901b6038800d0a0201b40374071801a1a349b5925d222e0ba44c3406f801a1404099406d8d76166c00886a30ffe1f5c074905d11f22342035c4730b3603fc0ae80cb00de1bbc23a876e80c7166c140868f018e00a4032821f004a049c29d89fd0d461ffc40487d70ee6018c05380ff0b4a01ac036836505f60574037c0cb064901b64a781dd064a287a035c28126060d9498940638d1e0a040328127004a166c35187ff0fae00a4063805900c64c0c02f931280c7166c34780c70502019401281270a76087c4fe86a30ffe1f5c3fe875f00de0c54146806304fa01b4035807e80df19ac13188b90b4101b68038b811dd901ae30f811d075e2e0488240638d3e1a3c1408065004a049c29d86a30ffa1d7c18a82bf04fe0984146814d03ee06e403f405f8c26407202cc50100b10156274856e8093012414486c50d821adc19c81b9029101261c9831f00920f7402a805f0d8a07dc5da405f8d6a077c2f682071eaa017c1f682430df2108c21e871d048a1944386405f8d8a01bc5da40498d8a1b0436186b50d6e077c18f814906563d2c429806300de07cc2f68fad0dc63d5456d870b009219348c88245085e1baa024c6b50d6e0adc4b7402d8db214ec00e805f03722ccc2c0802d09f63a9c0249241225202244fc405f80be01ac6df86d90a763702035cdbf225215640fd8e590bda018c3718adb2481017e09d8b5700be490412189d480bf14ec0fc8b4680b7164414e405981c247646f2821680af1a1c82c405189160b32023c209042606ca01ac51507a6222a019c3111c890036001800c801715e445f40098bae002402888cf013e011c00583750a7a2b6464480330ba222dc9a180350d421ffc3dd80570c56105c1ea8e391555015e64488b70d421ffc9a1868511ba01843a140338bb61ebc0dc8ad900a2155400488cf013e011c29e8033006a0272028c0510d8e25e2028c3751e7219e42808ac5008e0024190825500ad011e0049141080214f41ba80e10936117c24e84d900122b6401a88cf013e21343ff87bb15624674723403580ee027c08f400b801600d4070837504a23b4c29e800909363aec33e846b008e153c210806f036a0d14125805905e62b7c3f6404784a207a201ac00b00124502005c3750016140424c8057158a18ac071853d23360234422805a8017002c467403380a21e0a005c009013e17444634009801218ac372806d037214f41ba8de70016379424a400b81b6099424291b30ae1002606780090a7a00cc005837707e2022401a840100e100ce023800906ea00cc751809707a500f61329283056e08ac8924033819e00cc00483750a7a105c01e86c30d8e031404a867d0d36017c29e806b04ee00440d5807101aa021455740d58cfa1a6c1ba853d15b214ac31080d508f101ae1ba8d2500d608ac295409586ea025480f40cf812e2b12023c00906ea14f40dc800b08323d9c92a83f080671754019800906ea011c37284190d8610f41cb83f0808f2f240708ef48067002402f83750a7a127424d86730cf219f43408cbd0f56188c01e9223179200d455782f500e1002630e86e503720024067804724d6187400492d10c3a1b9401981b906ea14f420b83e715b216e44198378819f2b645cf8f7b0cfa20cc2dc8bde808f0dd429e861d082e1b9402383e706ea407c0198378808f002430e86e503722b6433e8bdf019e002433e8bdf0a7a1ad424c825905a21b6a004c3750a7a187406c849b08d649ac00481e903060a6a004c53d06ea126c30e84170dca0f9c0628ad9001200d42a740098ce600440e9818900e20214023800881b30dd429e861d082e0f9c0c1919a81ab00cc0388fc9008e0adc00440cf8b7220ca062c6811e7600cc80f405f946a015a023cf7701fa11ac24d400780be1a7406284d90792001c023867f0cfa470491d404780be136406283c901aa) (q (ReplayFast.packedGroup 6 0x27a200bc007024e001410f80650126001c032886b002e14c437482e301721a8c09887fe802f21ac0038065143e0b8c342801b00e9001e00787ff0fae001c02f80168027002c44d4007801629c400580070026008400783e50ffd008613680050176003c3ff87bb0fae2dec082805b16760f5485185a08027004c003800b0042099400281990176003c3ff87d7004600b40248a9703263f3c2d0858300622a74177844d1d622a3a018c19324d60adc132819901ca02642dd82fe80474dbc50f4021801e1a1400dc8011c3d004e00788010d0a387c00580050332006c00380bb001e1ffc3eb85a10b063f3c35e8bb7002649ac34d86b52511006e003800b0176003c3ff87d70b42160c7e78801000a1a1453e86bf246a24ac1758a18802f005c0058a70802f003c3ff87d70016017c44d400b81da003c3ff87d71f9e002c465401393da24ac83c8a9c801700342ea80050332001400680ed04ca18ac34d85910d6a1a0c0c980090962005c0058539004239fc00d80c916f6052c0028591001a005c00482650d361ad4341802307aa117c018860d002646d43e788590f59004e47b8165002500c600787ff0f761f24639851e804718ac57681f319f5008629c83e7233d005e132869b0b221ad4341819324d6107c018400b8d6a03b4132869b0b221a0c002862b0d3e44ac0058b5300662dea005c6b5000a18ac34f912b001a155400491210bee1434005885925021eb431b804c800b0014003c5d5001900160028065001e1ffc3eb8fcf002e1834003800500ca003c3ff87d70502166c34f926b25060adc94281a120ba1694000817d030e00ec34d803d248a0c3401087490f12008c31792d51eed008e00788050de2403c6d8810d0b7236aa010c00f100a1bc43a58281035208cc02392e6802f266c003c0070c5e18540028065001e1ffc3eb82810b36003494182b707524a140d0905d1f9e1684000817d030e161c109804503521d243b6863b085610c46f78be31be5001e0028065001e1ffc02e86150f4e1f5c2cd800724d64a0c92a80cd1f9e2b0c35a8f0306f22a2405580ad1545001e002805d0db2019400788050de24b9c11682b7067500164278021002e003c40286f1000a3efc0114005802e003c4048773100a1bc4427805d0ac2001402b83f3001a0ea4010800703b24b0c194821502aa008c71f842b014a1bb422a4023802e213c30a805d0ac2001402b800d0012001c0368aa28043008c00b8005000e166c01080768047213c02e8561000a015a00bc005109e01742b080ed00ad00160028023002e158402e89550046005c2b0805d11ca008c00b85610b3600dc0068127001e20243b988070f6e0174326800712ca14bc1d485610d3e05cc0618329064e0024118823f05ee261442187f101520152011c05300d6008c03880070d0a013c8908a9f0e85013e029806b00de001c027806d1309014e037800f10121dcc402874b00e21d5c3eb805d0a76003413283a900f2016452482371ec606cc17880530346433c52f8b33255e4b5a03cc05d0eea3eec1f9805d0ac219341ae8fe9161a06e41ea86f90dce109c19f8453216a1e72035c02100f20014035805c80f301bc0078801000e1a1470f897e804718fc01140718ffe003c037c21f0c7e009202cc0050a761b5400687650252003c3ff87d700b2287c0988fcf141d015e00b805700de003c4048773100a1bc43ff8071143e04c4508407180e22a240988aa280e300341d4807112fe3efc71f823d1fea10ac0528455042a05543764071800e04c44c281d903d901be002806b80b2003202bc69f0b3600a48a0800700ae1ffc351884f0cca01ac09c4057809e001c342806b0e85013e30386150c1a266c29d89fd1331005e00b8127000e003402b800900de333c00787ff0d0a013a037c00d00ae00242cd806f0c260282037c685000e049c007880100ae0034004887080af015c093800f0ffe001c3e7913f11c9015e0068127000e166c02b85d500ed015e2948005001a049c00787ff0f762004003859b054e015c00989551042266c4c281090a721b542318b450a3a0f542a289bf16190016002802380ba213a002c6b7000e166c3428005004601bc09482df001e09b488d87ff10021f5c41d806d246a3f3c535406f80de1ae4002853b13fa008c03c800f0ffe1f5c03882c90c3a3b4c1a2809080e30014011853b13fa01bc03c826d0d721adc00787ff0fae20ec292852700e101e62cd802924ba03b4035d3190d1e01aa037c00700de183409a8db30ffe1a3c007885680df001429d89fd00461a7c2cd80f500de2974035406f8046001429d89fd0d3e166c07a8007001e01dc3ff82a71335008e002853b00f227f4003806f001e1ffc0118135227e266a011c007000a008c29d807913fa01bc2cd8077001a003c40487730a4a149c038861d06fe07a412582f101a101c64ba807114d901de3e1806d143d01be00280230a7601e44fe8c8900d7166c07680ff000e2cec6d94023800a1a7c2cd8023014600a2011c021000a14ec03c89fd0b3603fc002800d0a02003c3ff87d701d10016093800f0ffe1f5c13686b70b36001434e80230cda20ec3fb89590fcd008e093800f0ffe001c2cd86850046316c03e4023824e003c3ff80070b361a1401191d300c2013a011d1d3024e001c20d801300da091c03887c88043) (ReplayFast.packedGroup 5 0x5c400980351d2211bc66082571cc2148429c801f050e01840ec936b036e005c01d4013800a1adc133800d01661aac02186af0d9a257c86d8cc10d06001c0b888a700522f0c002802b003a0034059800722421adc13386ab114e05c401a85b90b5a257c34190db022a180c3578013003e00540db8037006600c49b580179c9e050a009c8a7003a045400381b51906003c3008ecb005e00fc00b801303b2373201fc03f1b9e006c6ea403f803a0762017c01d15a6139c0ec8c3c8057174c002400d800a011c015800d0d9e00fc017400d800a47d400682670d6e39cc349890702e100ae023802b003a000c0968001114e2a4402281b1188202048ac4047800a229c00e8003025a17640cd85af04ae07645488045986a005c6dd402b803a000c0158150807b12440b8403b800a20fc001812d114e1a4c019803b015e305a01dc0050ba6099c001883f0b8a1adc01b819303b100de00285d3107e02cc358895f110a06640ec4033800a099c35b8d55182a02cc35880071ab605c400b8d5680631a1c47a8b60805b00142eb80050d9200b4680402f800a02cc680402d800e02ca00fc267003d008613387d9002a182c08c4007800e001200ac01502e9007e9839134800f13e40038695003e056c233802122ca1b24362818d04f23a42010c4f9000e1a5400f815b074a05dc23380db01c62854541831525724d4200fc01f0d2a13e48cb80eb170e34c43628405232e1b1427c8b87003e1a542338073238d007e27c801f0b5e2e1a00fd06b0d2a13e450a800708ce038c06d815b0042163c0814007803e1a74033846704ca00b407188eb04fa001c1c9402d8d3a019c233800323924ad436291c6805313042578034804f4a1c0694025817a0d7a011c0b10009008635a910f004d006e1dc888a802f0eec4454013877a222a003c66f000d003e1ab8162801b0d34028400b8bba0012003c02f055900164678007000a231a003c5d100190016002800b000e006c00b80250042003c3ff87d700463f3c4008007003611ac2348013000a1a140cc80d7121a387a012c021000e006c2348005056e22c2011c0130042003c00380050ffe1f5c30980b50b490086003801b0016001410f8069024d006e003859b0d3e006c01480252282049a00dc0130c26001c002800f00ce1ffc3eb82650b42160c0108ed10d36006c2a14021800e004c309800f0ffe1f5c2d0858304ca45443628bce803705ec341401782360512003c017000e049c002821f004a1ad4823800b1512001c0938005043e019404980170016001c032801b00c6269a00dc017000e049c002821f00ca002c4db868f0d4620243b98093025e))) (q (ReplayFast.packedGroup 4 0xc2ad801b1bc23b9410d80871dda2dca00dc00505e2006c3698336804720fc002401b800a020c00d401f8b9e001200dd041000a004e2eb800c800700142eb80130046000c00690408027008c0018013062a47d4002800d0a0e099c00186d10b1a1602009c0050da2004c1448393002e007c2818c3f004a09ec020801b252a3764013d0231bb5009600286a9187e05c46ec80218036377200fcd010009005e2eb8004800700143688ecf0a0e000a009c0170336004a00bc00500261b445d48e4d002e00143dc800504f62ea403f80010d26175c077838d0b8202da00bc00500261b445d48e4d04fe1a0433a8c810d66141c1c280251bb1004e0028db90ba60762007d28b000900360028267001a1ac48fa80390d6e1aa401e88a70026003c74880b6802700142e7800d0d621adc13391f50d521ab400e8003025a1a5c3e5868300261b34013877116a2023c11480c10976440a009c039028214ec757874f0a15003e33e848525110036133801d0006171400286b704ce003405986ab0086001c35788a702e2004c36580350b723a4433e846f1982003c03d83a522620fa42fd400f800a003405986b704ce1aac453800702e2004c01a8e91008611bc66085b90d96005c00782fd0041005e002801d00561adc133800d01661aac02188a7000e) (q (ReplayFast.packedGroup 3 0xc401980971ad9007645f80050a6e00842c04001804a000200cc023005e2d0c07d40118032004400e4005800a0002011c023061500ce0119040800b1abc002403180460c52017c0230635009e0118878804b1ac400240218a06001200ec24b02f1006e00380b30001004e13e80008007020c0024001800a020c00285d700063b8c00280270ba6009400d88a7187e007400080211bb201fc44e8ddd213a004a013c0250036229c61f8007004237646ee9295004d0086012801b114e008461f40298bbe0012012c01d001a0c52009d2951bb5000e00980250036000c6ae91a5117d004e002802300260c52012c08b011e) (ReplayFast.packedGroup 2 0x5c001800d0066009c004801f0096003443582e30012090400386890002398c290800f0009002601588cc800b00148904007915200160018001005a006c009849708d619f4002849d13860dbc1be80290012002c0038f8f197e390400a8eaf0c5a00440888018800f000c00e8021000e41da010c01b003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39025 : (runProg 6 (evenMask 217) (s39025,get4 s39025 0) p39025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h109 h115 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u51 := (R u115 Z2613 115)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u20 := (R (R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84) u127 127)
  have u45 := (R (R (R (R (R Z4882 u12 12) u63 63) u76 76) u109 109) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s39025 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1129,Z5591,Z1129,Z1129⟩,⟨Z1942,(R Z6743 u104 104),Z1942,Z1942⟩,⟨Z2771,(R Z7765 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4842 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R (R Z5742 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2163,Z6893,Z2163,Z2163⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4979,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1578 u63 63),Z6057,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2279,(R Z7163 u104 104),Z2279,Z2279⟩,Z3373⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5271,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1756,Z6428,Z1756,Z1756⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z7483 u80 80),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4736 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1169 71),Z5618,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1976 u104 104),(R Z6789 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2809 126),(R Z7818 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4862 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1379,(R (R Z5785 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2194,Z6925,Z2194,Z2194⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z652,Z5008,Z652,Z652⟩,⟨Z1609,Z6144,Z1609,Z1609⟩,⟨Z2348,Z7268,Z2348,Z2348⟩,Z3424⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5420,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u115 Z1799 115),Z6512,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R (R Z2582 u18 18) u52 52),Z7608,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3694⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4773 u12 12) u76 76),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z1200 20),(R (R Z5662 u63 63) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2022 71),(R Z6840 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2855⟩,⟨⟨(R u65 Z424 65),(R (R Z4890 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5862 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2226,(R (R Z6996 u28 28) u104 104),Z2226,Z2226⟩,(R u126 Z3195 126)⟩,⟨⟨Z685,(R (R Z5056 u63 63) u127 127),Z685,Z685⟩,⟨(R u1 Z1666 1),Z6224,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2394 126),(R Z7358 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3500⟩,⟨⟨(R Z1046 u5 5),(R (R Z5480 u63 63) u127 127),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u116 Z1847 116),Z6588,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u115 Z2649 115) 116),(R (R Z7692 u28 28) u104 104),(R u116 (R u115 Z2649 115) 116),(R u116 (R u115 Z2649 115) 116)⟩,Z3750⟩⟩,⟨⟨⟨Z284,(R (R Z4819 u12 12) u76 76),Z284,Z284⟩,⟨Z1235,(R (R Z5706 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R Z6864 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u116 Z2922 116)⟩,⟨⟨(R u90 Z485 90),Z4934,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1498 u94 94),(R Z5992 u28 28),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2247,(R Z7075 u80 80),Z2247,Z2247⟩,Z3319⟩,⟨⟨(R u7 Z723 7),Z5243,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R Z6305 u80 80),Z1724,Z1724⟩,⟨Z2454,(R (R Z7446 u28 28) u80 80),Z2454,Z2454⟩,Z3589⟩,⟨⟨Z1078,(R (R Z5531 u63 63) u127 127),Z1078,Z1078⟩,⟨(R Z1894 u5 5),(R Z6676 u104 104),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z7738 u28 28),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1139 7),Z5599,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1950,Z6756,Z1950,Z1950⟩,⟨(R u62 Z2780 62),Z7772,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4847 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1359,(R (R Z5751 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2169,Z6897,Z2169,Z2169⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u45 Z609 45),Z4984,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z1582,Z6076,Z1582,Z1582⟩,⟨Z2289,(R (R Z7192 u28 28) u80 80),Z2289,Z2289⟩,Z3380⟩,⟨⟨(R u65 Z849 65),Z5294,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1761,Z6452,Z1761,Z1761⟩,⟨(R u121 (R u115 Z2535 115) 121),(R Z7578 u28 28),(R u121 (R u115 Z2535 115) 121),(R u121 (R u115 Z2535 115) 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4740 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),(R (R Z5637 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),Z6811,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),(R Z7824 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,(R (R Z5801 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2206,(R Z6937 u80 80),Z2206,Z2206⟩,(R u116 Z3105 116)⟩,⟨⟨Z656,Z5014,Z656,Z656⟩,⟨(R (R Z1632 u28 28) u64 64),Z6168,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 (R u45 Z2358 45) 62),(R Z7283 u104 104),(R u62 (R u45 Z2358 45) 62),(R u62 (R u45 Z2358 45) 62)⟩,Z3430⟩,⟨⟨(R (R Z943 u3 3) u51 51),Z5433,(R (R Z943 u3 3) u51 51),(R (R Z943 u3 3) u51 51)⟩,⟨Z1818,(R Z6536 u28 28),Z1818,Z1818⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z7633 u28 28),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,Z3710⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4778 u12 12) u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1212,Z5670,Z1212,Z1212⟩,⟨Z2041,(R Z6844 u28 28),Z2041,Z2041⟩,(R u115 Z2864 115)⟩,⟨⟨(R u65 Z431 65),(R (R Z4898 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R Z5894 u80 80),Z1461,Z1461⟩,⟨Z2233,(R Z7027 u104 104),Z2233,Z2233⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5221 u63 63) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1689 65),Z6248,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u45 Z2403 45),(R (R Z7413 u28 28) u80 80),(R u45 Z2403 45),(R u45 Z2403 45)⟩,Z3506⟩,⟨⟨Z1053,(R (R Z5505 u63 63) u127 127),Z1053,Z1053⟩,⟨(R u116 Z1854 116),(R Z6612 u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u115 Z2658 115),Z7702,(R u115 Z2658 115),(R u115 Z2658 115)⟩,Z3758⟩⟩,⟨⟨⟨Z290,(R (R Z4824 u12 12) u76 76),Z290,Z290⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5711,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2117 121),(R Z6874 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z4953,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u62 Z1515 62),Z6008,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2254,Z7103,Z2254,Z2254⟩,Z3323⟩,⟨⟨(R u71 Z746 71),Z5251,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z6324 u80 80),Z1735,Z1735⟩,⟨Z2469,(R (R Z7450 u28 28) u80 80),Z2469,Z2469⟩,Z3610⟩,⟨⟨(R Z1099 u18 18),(R (R Z5541 u63 63) u127 127),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6713,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨Z2732,(R Z7744 u28 28),Z2732,Z2732⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1146 7),(R (R Z5607 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1960,(R Z6764 u80 80),Z1960,Z1960⟩,⟨(R u62 Z2787 62),(R Z7788 u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4852 u12 12) u76 76),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1370,Z5759,Z1370,Z1370⟩,⟨Z2177,Z6909,Z2177,Z2177⟩,(R u57 Z3034 57)⟩,⟨⟨Z628,Z4991,Z628,Z628⟩,⟨Z1591,Z6100,Z1591,Z1591⟩,⟨(R Z2293 u76 76),(R Z7217 u28 28),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3386⟩,⟨⟨(R u65 Z856 65),Z5300,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z6468,Z1765,Z1765⟩,⟨(R u121 (R u115 Z2544 115) 121),(R Z7590 u28 28),(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4745 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1187 20),Z5647,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u7 Z1993 7),(R Z6819 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2828,(R Z7843 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z387,(R (R Z4873 u12 12) u76 76),Z387,Z387⟩,⟨Z1391,(R (R Z5842 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2217,(R Z6942 u80 80),Z2217,Z2217⟩,(R u116 Z3117 116)⟩,⟨⟨Z664,(R (R Z5028 u63 63) u127 127),Z664,Z664⟩,⟨Z1650,Z6188,Z1650,Z1650⟩,⟨(R u62 Z2365 62),(R Z7300 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3446⟩,⟨⟨(R u20 Z976 20),Z5447,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1823,(R (R Z6552 u28 28) u104 104),Z1823,Z1823⟩,⟨(R u116 (R u115 Z2640 115) 116),(R Z7651 u28 28),(R u116 (R u115 Z2640 115) 116),(R u116 (R u115 Z2640 115) 116)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4801 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1224,(R (R Z5679 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2049,Z6849,Z2049,Z2049⟩,Z2888⟩,⟨⟨(R Z462 u12 12),Z4923,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1472 u61 61),Z5956,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2238,Z7059,Z2238,Z2238⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z707 7),Z5229,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z6264,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2432,(R Z7422 u80 80),Z2432,Z2432⟩,Z3522⟩,⟨⟨Z1064,Z5511,Z1064,Z1064⟩,⟨(R u116 Z1864 116),Z6632,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u115 Z2695 115) 116),(R Z7713 u104 104),(R u116 (R u115 Z2695 115) 116),(R u116 (R u115 Z2695 115) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4831 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1277 121),(R (R Z5716 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u109 109),Z6884,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z519 u3 3),Z4966,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1553,Z6028,Z1553,Z1553⟩,⟨(R Z2267 u12 12),(R Z7134 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3335⟩,⟨⟨(R Z754 u80 80),Z5256,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1743,(R Z6348 u80 80),Z1743,Z1743⟩,⟨(R Z2480 u64 64),(R Z7461 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3616⟩,⟨⟨Z1105,Z5552,Z1105,Z1105⟩,⟨(R (R Z1923 u69 69) u109 109),Z6724,(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,⟨(R Z2741 u61 61),(R Z7750 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1161 71),Z5613,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1972 u104 104),(R Z6785 u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2800 126),Z7800,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4857 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,Z5775,Z1375,Z1375⟩,⟨(R Z2186 u122 122),Z6914,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 (R u115 Z3058 115) 121)⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z5001 u63 63) u127 127),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R Z1603 u127 127),Z6120,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u45 Z2310 45),(R Z7253 u28 28),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3413⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z5309 u63 63) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R (R Z1790 u3 3) u51 51),Z6492,(R (R Z1790 u3 3) u51 51),(R (R Z1790 u3 3) u51 51)⟩,⟨(R u121 Z2551 121),(R Z7594 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u20 Z1194 20),(R (R Z5652 u63 63) u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u71 Z2016 71),Z6832,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2850 u51 51) u63 63)⟩,⟨⟨(R u65 Z415 65),(R (R Z4885 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1424 90),Z5857,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2222,(R Z6987 u104 104),Z2222,Z2222⟩,(R u62 Z3191 62)⟩,⟨⟨Z675,(R (R Z5046 u63 63) u127 127),Z675,Z675⟩,⟨(R (R Z1656 u80 80) u94 94),Z6204,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u126 Z2388 126),(R Z7322 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3470⟩,⟨⟨Z1027,Z5467,Z1027,Z1027⟩,⟨Z1831,Z6572,Z1831,Z1831⟩,⟨(R u116 (R u115 Z2645 115) 116),(R Z7688 u28 28),(R u116 (R u115 Z2645 115) 116),(R u116 (R u115 Z2645 115) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4813 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1231 u84 84),(R (R Z5697 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2054,Z6857,Z2054,Z2054⟩,(R u116 Z2905 116)⟩,⟨⟨Z473,Z4927,Z473,Z473⟩,⟨Z1490,(R Z5972 u80 80),Z1490,Z1490⟩,⟨Z2242,Z7064,Z2242,Z2242⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z716 7),Z5236,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z6284,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7437 u80 80),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3531⟩,⟨⟨(R Z1073 u69 69),Z5517,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1877,Z6652,Z1877,Z1877⟩,⟨(R u116 Z2703 116),(R Z7733 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3778⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u90 Z1317 90),(R (R Z5737 u63 63) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2157,Z6889,Z2157,Z2157⟩,(R u121 Z2959 121)⟩,⟨⟨Z538,Z4973,Z538,Z538⟩,⟨Z1558,Z6040,Z1558,Z1558⟩,⟨Z2271,(R Z7153 u104 104),Z2271,Z2271⟩,Z3353⟩,⟨⟨Z782,Z5262,Z782,Z782⟩,⟨Z1751,(R Z6412 u28 28),Z1751,Z1751⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z7470 u80 80),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3633⟩,⟨⟨(R u82 Z1115 82),(R (R Z5583 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1931,Z6732,Z1931,Z1931⟩,⟨Z2761,(R (R Z7759 u28 28) u104 104),Z2761,Z2761⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1132 7),Z5596,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1945,Z6744,Z1945,Z1945⟩,⟨Z2772,(R Z7767 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z4843 u12 12) u76 76),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1352,Z5747,Z1352,Z1352⟩,⟨Z2164,Z6894,Z2164,Z2164⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R Z545 u67 67),Z4980,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1579 u63 63),Z6060,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2280,Z7167,Z2280,Z2280⟩,Z3375⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5274,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1758,(R Z6432 u104 104),Z1758,Z1758⟩,⟨Z2507,(R Z7485 u80 80),Z2507,Z2507⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4737 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1171 71),(R (R Z5624 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z6792 u80 80),Z1977,Z1977⟩,⟨(R u126 Z2812 126),Z7820,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4864 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1381,(R (R Z5787 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2196,(R Z6927 u104 104),Z2196,Z2196⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z653,Z5009,Z653,Z653⟩,⟨Z1614,Z6148,Z1614,Z1614⟩,⟨(R u62 (R u45 Z2351 45) 62),(R Z7273 u104 104),(R u62 (R u45 Z2351 45) 62),(R u62 (R u45 Z2351 45) 62)⟩,Z3425⟩,⟨⟨Z917,Z5427,Z917,Z917⟩,⟨(R u115 Z1805 115),(R Z6516 u104 104),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R (R Z2584 u18 18) u52 52),(R Z7613 u104 104),(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4774 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1201 20),Z5663,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u71 Z2023 71),(R Z6841 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u115 Z2857 115)⟩,⟨⟨(R u65 Z427 65),(R (R Z4891 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1450,(R (R Z5870 u63 63) u127 127),Z1450,Z1450⟩,⟨Z2228,(R Z6998 u28 28),Z2228,Z2228⟩,(R u126 Z3197 126)⟩,⟨⟨Z696,Z5208,Z696,Z696⟩,⟨(R u1 Z1672 1),Z6232,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2396 u109 109),(R Z7359 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3501⟩,⟨⟨(R Z1047 u5 5),Z5488,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1848,Z6592,Z1848,Z1848⟩,⟨(R u115 Z2651 115),(R Z7693 u28 28),(R u115 Z2651 115),(R u115 Z2651 115)⟩,Z3754⟩⟩,⟨⟨⟨Z287,(R (R Z4820 u12 12) u76 76),Z287,Z287⟩,⟨(R u57 Z1248 57),(R (R Z5707 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u45 Z2089 45) 57),Z6865,(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u90 Z486 90),Z4935,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 Z1504 62),Z5996,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2248,(R (R Z7077 u80 80) u104 104),Z2248,Z2248⟩,Z3320⟩,⟨⟨(R u7 Z725 7),Z5244,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z6308 u80 80),Z1726,Z1726⟩,⟨Z2459,(R (R Z7447 u28 28) u80 80),Z2459,Z2459⟩,Z3591⟩,⟨⟨Z1079,Z5532,Z1079,Z1079⟩,⟨Z1898,(R Z6680 u104 104),Z1898,Z1898⟩,⟨Z2719,(R Z7741 u28 28),Z2719,Z2719⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1141 7),Z5601,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1955,Z6757,Z1955,Z1955⟩,⟨(R u62 Z2781 62),(R Z7777 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1360,(R (R Z5752 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2171,Z6898,Z2171,Z2171⟩,Z3018⟩,⟨⟨(R u45 Z615 45),Z4985,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1584,Z6080,Z1584,Z1584⟩,⟨(R Z2290 u76 76),(R Z7195 u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3382⟩,⟨⟨(R u65 Z851 65),Z5295,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1762,(R Z6456 u28 28),Z1762,Z1762⟩,⟨(R u121 Z2538 121),Z7587,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4741 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1177,Z5639,Z1177,Z1177⟩,⟨(R u7 Z1987 7),(R Z6813 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2818 126),Z7827,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4869 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,(R (R Z5806 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2207,(R Z6938 u80 80),Z2207,Z2207⟩,(R u116 Z3106 116)⟩,⟨⟨Z657,Z5017,Z657,Z657⟩,⟨Z1637,Z6172,Z1637,Z1637⟩,⟨(R u62 Z2360 62),(R (R Z7297 u28 28) u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3441⟩,⟨⟨(R u115 Z958 115),Z5437,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1819,(R Z6544 u28 28),Z1819,Z1819⟩,⟨(R u82 Z2596 82),(R Z7645 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4781 u12 12) u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1217,(R (R Z5671 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2042,(R Z6845 u28 28),Z2042,Z2042⟩,(R Z2875 u127 127)⟩,⟨⟨Z436,(R (R (R (R Z4900 u12 12) u63 63) u76 76) u127 127),Z436,Z436⟩,⟨Z1464,Z5906,Z1464,Z1464⟩,⟨Z2234,Z7033,Z2234,Z2234⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z703 u94 94),Z5222,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),Z6252,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u45 Z2405 45),(R Z7416 u80 80),(R u45 Z2405 45),(R u45 Z2405 45)⟩,Z3512⟩,⟨⟨Z1054,(R (R Z5507 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u116 Z1858 116),Z6616,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u115 Z2665 115),Z7705,(R u115 Z2665 115),(R u115 Z2665 115)⟩,Z3759⟩⟩,⟨⟨⟨Z291,(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127),Z291,Z291⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5713,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2119 121),(R Z6875 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4955,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u62 Z1516 62),(R Z6012 u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2256,(R Z7118 u28 28),Z2256,Z2256⟩,Z3326⟩,⟨⟨(R u71 Z748 71),Z5252,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1738,(R Z6328 u80 80),Z1738,Z1738⟩,⟨Z2472,(R (R Z7456 u80 80) u104 104),Z2472,Z2472⟩,Z3611⟩,⟨⟨Z1100,Z5545,Z1100,Z1100⟩,⟨(R Z1920 u69 69),Z6715,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2735,(R Z7745 u28 28),Z2735,Z2735⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1148 7),Z5608,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,(R Z6781 u80 80),Z1968,Z1968⟩,⟨(R u62 Z2789 62),Z7791,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z334,(R (R Z4853 u12 12) u76 76),Z334,Z334⟩,⟨Z1372,(R (R Z5760 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2180,Z6911,Z2180,Z2180⟩,(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨Z631,Z4992,Z631,Z631⟩,⟨Z1600,Z6104,Z1600,Z1600⟩,⟨(R Z2294 u76 76),Z7232,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3388⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z5302 u63 63) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1770,Z6472,Z1770,Z1770⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z7591 u28 28),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4747 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1189 20),Z5648,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u7 Z1995 7),Z6825,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2829,Z7850,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4874 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R (R Z5849 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2219,(R Z6961 u28 28),Z2219,Z2219⟩,(R Z3120 u122 122)⟩,⟨⟨Z665,(R (R Z5041 u63 63) u127 127),Z665,Z665⟩,⟨(R (R Z1653 u80 80) u94 94),Z6192,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u62 Z2367 62),(R (R Z7302 u80 80) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3447⟩,⟨⟨(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R Z5453 u63 63) u127 127),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52)⟩,⟨Z1825,(R Z6556 u28 28),Z1825,Z1825⟩,⟨(R u116 (R u115 Z2642 115) 116),Z7654,(R u116 (R u115 Z2642 115) 116),(R u116 (R u115 Z2642 115) 116)⟩,Z3727⟩⟩,⟨⟨⟨Z247,(R (R Z4803 u12 12) u76 76),Z247,Z247⟩,⟨Z1228,Z5691,Z1228,Z1228⟩,⟨Z2051,(R Z6851 u104 104),Z2051,Z2051⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4924,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1484,Z5960,Z1484,Z1484⟩,⟨Z2239,Z7060,Z2239,Z2239⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z710 7),Z5231,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z6268,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2434,(R (R Z7429 u80 80) u104 104),Z2434,Z2434⟩,Z3524⟩,⟨⟨Z1067,Z5512,Z1067,Z1067⟩,⟨(R Z1866 u104 104),(R Z6636 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 (R u115 Z2697 115) 116),Z7719,(R u116 (R u115 Z2697 115) 116),(R u116 (R u115 Z2697 115) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4832 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1279 121),Z5718,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6885,Z2136,Z2136⟩,(R u121 Z2956 121)⟩,⟨⟨Z531,Z4968,Z531,Z531⟩,⟨Z1554,Z6029,Z1554,Z1554⟩,⟨(R Z2268 u12 12),Z7141,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3337⟩,⟨⟨Z774,(R (R Z5257 u63 63) u127 127),Z774,Z774⟩,⟨Z1746,Z6404,Z1746,Z1746⟩,⟨Z2481,(R (R Z7463 u80 80) u104 104),Z2481,Z2481⟩,Z3619⟩,⟨⟨(R u82 Z1108 82),(R (R Z5558 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1924,Z6725,Z1924,Z1924⟩,⟨(R Z2744 u61 61),(R (R Z7754 u28 28) u104 104),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3879,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1163 71),Z5614,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u104 104),(R Z6786 u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 Z2803 126),(R Z7808 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R (R Z5778 u63 63) u127 127),Z1376,Z1376⟩,⟨(R Z2187 u122 122),(R Z6922 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5002,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R Z1604 u127 127),Z6124,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R u45 Z2316 45) u61 61),Z7265,(R (R u45 Z2316 45) u61 61),(R (R u45 Z2316 45) u61 61)⟩,Z3415⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z5311 u63 63) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z6496 u28 28),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2560,(R Z7596 u28 28),Z2560,Z2560⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4770 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1195 20),Z5653,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u71 Z2018 71),(R Z6834 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z2851 u51 51) u63 63)⟩,⟨⟨(R u65 Z418 65),(R (R Z4886 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,Z5858,Z1427,Z1427⟩,⟨Z2223,Z6988,Z2223,Z2223⟩,(R u62 Z3192 62)⟩,⟨⟨Z676,Z5052,Z676,Z676⟩,⟨(R (R Z1658 u80 80) u94 94),Z6208,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u126 Z2390 126),(R Z7343 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3471⟩,⟨⟨Z1032,(R (R Z5472 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1833,Z6576,Z1833,Z1833⟩,⟨(R u116 (R u115 Z2646 115) 116),(R Z7689 u28 28),(R u116 (R u115 Z2646 115) 116),(R u116 (R u115 Z2646 115) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z4814 u12 12) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1232,Z5702,Z1232,Z1232⟩,⟨Z2055,(R Z6858 u104 104),Z2055,Z2055⟩,(R u116 Z2909 116)⟩,⟨⟨(R u90 Z476 90),Z4930,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1495 u94 94),Z5980,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2243,(R (R Z7072 u28 28) u80 80),Z2243,Z2243⟩,(R Z3315 u127 127)⟩,⟨⟨(R u7 Z719 7),Z5237,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z6292,Z1706,Z1706⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7440 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3534⟩,⟨⟨(R Z1074 u69 69),Z5518,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u45 Z1879 45),(R Z6656 u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u116 Z2704 116),(R Z7734 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4838 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5739,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2159,Z6890,Z2159,Z2159⟩,(R u121 Z2960 121)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4975,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1559,(R Z6044 u80 80),Z1559,Z1559⟩,⟨Z2273,Z7155,Z2273,Z2273⟩,Z3355⟩,⟨⟨(R Z783 u12 12),Z5264,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1752,Z6416,Z1752,Z1752⟩,⟨(R Z2503 u80 80),(R (R Z7474 u80 80) u104 104),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3635⟩,⟨⟨Z1118,(R (R Z5585 u63 63) u127 127),Z1118,Z1118⟩,⟨Z1935,(R Z6733 u80 80),Z1935,Z1935⟩,⟨Z2766,(R (R Z7760 u28 28) u104 104),Z2766,Z2766⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1135 7),(R (R Z5597 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1948,Z6748,Z1948,Z1948⟩,⟨(R u62 Z2774 62),Z7769,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4845 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1353,Z5748,Z1353,Z1353⟩,⟨Z2166,Z6895,Z2166,Z2166⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z599,Z4981,Z599,Z599⟩,⟨Z1580,(R Z6064 u28 28),Z1580,Z1580⟩,⟨Z2282,Z7169,Z2282,Z2282⟩,Z3376⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5276 u63 63) u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1759,Z6440,Z1759,Z1759⟩,⟨(R u57 Z2512 57),(R Z7568 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4738 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1172 71),Z5632,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),(R Z6808 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2813 126),Z7822,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4865 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,(R (R Z5788 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2198,Z6928,Z2198,Z2198⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z654,(R (R Z5011 u63 63) u127 127),Z654,Z654⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6152 u104 104),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 (R u45 Z2354 45) 62),Z7274,(R u62 (R u45 Z2354 45) 62),(R u62 (R u45 Z2354 45) 62)⟩,Z3427⟩,⟨⟨(R u20 Z919 20),(R (R Z5430 u63 63) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u115 Z1808 115),Z6524,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7623 u104 104),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4775 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1206,Z5665,Z1206,Z1206⟩,⟨(R Z2024 u104 104),(R Z6842 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u115 Z2858 115)⟩,⟨⟨(R u65 Z428 65),(R (R Z4892 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1455,(R (R Z5871 u63 63) u127 127),Z1455,Z1455⟩,⟨Z2230,Z7006,Z2230,Z2230⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5209,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u1 Z1674 1),(R Z6236 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2401,Z7392,Z2401,Z2401⟩,Z3503⟩,⟨⟨(R Z1049 u5 5),(R (R Z5493 u63 63) u127 127),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u116 Z1852 116),Z6600,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u115 Z2655 115),(R Z7694 u28 28),(R u115 Z2655 115),(R u115 Z2655 115)⟩,Z3756⟩⟩,⟨⟨⟨Z288,(R (R Z4822 u12 12) u76 76),Z288,Z288⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5708,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 (R u45 Z2095 45) 57),Z6866,(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z488 u76 76),(R (R Z4936 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u62 Z1509 62),Z6000,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2250,(R Z7078 u80 80),Z2250,Z2250⟩,Z3321⟩,⟨⟨(R u71 Z742 71),(R (R Z5246 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R (R Z6312 u28 28) u80 80),Z1729,Z1729⟩,⟨Z2461,(R (R (R Z7448 u28 28) u80 80) u104 104),Z2461,Z2461⟩,Z3603⟩,⟨⟨Z1084,Z5536,Z1084,Z1084⟩,⟨Z1900,(R Z6688 u104 104),Z1900,Z1900⟩,⟨Z2723,(R Z7742 u28 28),Z2723,Z2723⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3868,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1143 7),Z5602,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,(R Z6759 u104 104),Z1957,Z1957⟩,⟨(R u62 Z2783 62),Z7778,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4849 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z5754,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2173,Z6900,Z2173,Z2173⟩,(R u57 Z3021 57)⟩,⟨⟨(R u45 Z618 45),Z4987,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1585,(R Z6084 u104 104),Z1585,Z1585⟩,⟨(R Z2291 u76 76),(R Z7198 u80 80),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3384⟩,⟨⟨(R u65 Z853 65),(R (R Z5297 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z6460,Z1763,Z1763⟩,⟨(R u121 Z2541 121),(R Z7588 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4742 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,Z5640,Z1182,Z1182⟩,⟨(R u7 Z1990 7),Z6814,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2821,(R Z7834 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4870 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R (R Z5815 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2210,(R Z6939 u80 80),Z2210,Z2210⟩,(R u116 Z3114 116)⟩,⟨⟨Z660,Z5018,Z660,Z660⟩,⟨Z1639,(R Z6176 u80 80),Z1639,Z1639⟩,⟨(R u62 Z2362 62),(R Z7298 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3443⟩,⟨⟨(R u115 Z961 115),(R (R Z5442 u63 63) u127 127),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1820,(R Z6548 u28 28),Z1820,Z1820⟩,⟨(R u116 (R u82 Z2599 82) 116),(R (R Z7647 u28 28) u104 104),(R u116 (R u82 Z2599 82) 116),(R u116 (R u82 Z2599 82) 116)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4782 u12 12) u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1222,Z5673,Z1222,Z1222⟩,⟨Z2044,(R Z6847 u28 28),Z2044,Z2044⟩,Z2878⟩,⟨⟨Z440,(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127),Z440,Z440⟩,⟨(R Z1469 u61 61),Z5930,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2236,Z7050,Z2236,Z2236⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5224,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1694 65),(R Z6256 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2408,(R Z7417 u80 80),Z2408,Z2408⟩,Z3517⟩,⟨⟨Z1056,(R (R Z5508 u63 63) u127 127),Z1056,Z1056⟩,⟨Z1859,Z6620,Z1859,Z1859⟩,⟨(R u116 (R u115 Z2693 115) 116),(R Z7707 u104 104),(R u116 (R u115 Z2693 115) 116),(R u116 (R u115 Z2693 115) 116)⟩,Z3760⟩⟩,⟨⟨⟨Z292,(R (R Z4826 u12 12) u76 76),Z292,Z292⟩,⟨(R u121 Z1274 121),Z5714,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z6878,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z4960,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u62 Z1520 62),Z6016,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2259,Z7124,Z2259,Z2259⟩,Z3328⟩,⟨⟨(R u71 Z749 71),Z5254,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1739,(R (R Z6332 u80 80) u104 104),Z1739,Z1739⟩,⟨(R Z2475 u64 64),(R Z7457 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3613⟩,⟨⟨(R Z1102 u18 18),Z5547,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R (R Z1921 u69 69) u109 109),(R Z6716 u80 80),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,⟨Z2738,(R Z7748 u28 28),Z2738,Z2738⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1149 7),Z5610,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,(R Z6782 u80 80),Z1969,Z1969⟩,⟨(R u62 Z2790 62),(R Z7798 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4855 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,Z5772,Z1373,Z1373⟩,⟨(R Z2183 u122 122),(R Z6912 u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z3047 121)⟩,⟨⟨Z637,Z4998,Z637,Z637⟩,⟨(R Z1601 u127 127),Z6108,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u45 Z2299 45),(R Z7238 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3390⟩,⟨⟨(R u82 Z897 82),Z5307,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1787 u3 3),(R Z6476 u104 104),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R (R Z7592 u28 28) u104 104),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4748 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1191,(R (R Z5649 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u7 Z1996 7),(R Z6829 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2848 u51 51)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4875 u12 12) u63 63) u76 76) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R (R Z5851 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2220,Z6967,Z2220,Z2220⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z666,Z5043,Z666,Z666⟩,⟨(R Z1654 u94 94),(R Z6196 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2368 62),(R Z7303 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3452⟩,⟨⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),Z5454,(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52)⟩,⟨Z1827,(R Z6560 u28 28),Z1827,Z1827⟩,⟨(R u116 (R u115 Z2643 115) 116),Z7657,(R u116 (R u115 Z2643 115) 116),(R u116 (R u115 Z2643 115) 116)⟩,Z3729⟩⟩,⟨⟨⟨Z259,(R (R Z4807 u12 12) u76 76),Z259,Z259⟩,⟨(R Z1229 u84 84),(R (R Z5692 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2052,Z6852,Z2052,Z2052⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4925,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1485,Z5964,Z1485,Z1485⟩,⟨Z2240,Z7061,Z2240,Z2240⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z713 7),(R (R Z5234 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z6272,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z7434 u28 28) u80 80),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3525⟩,⟨⟨(R Z1070 u69 69),Z5514,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1871,Z6640,Z1871,Z1871⟩,⟨(R u116 (R u115 Z2698 115) 116),(R Z7723 u104 104),(R u116 (R u115 Z2698 115) 116),(R u116 (R u115 Z2698 115) 116)⟩,Z3775⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4834 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1280 121),(R (R Z5724 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,(R Z6886 u80 80),Z2147,Z2147⟩,(R u121 Z2957 121)⟩,⟨⟨Z532,Z4969,Z532,Z532⟩,⟨Z1555,Z6032,Z1555,Z1555⟩,⟨Z2269,Z7145,Z2269,Z2269⟩,Z3351⟩,⟨⟨(R Z779 u12 12),Z5258,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1749,Z6408,Z1749,Z1749⟩,⟨Z2486,(R Z7464 u80 80),Z2486,Z2486⟩,Z3620⟩,⟨⟨(R u82 Z1109 82),(R (R Z5571 u63 63) u127 127),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1925,(R Z6726 u104 104),Z1925,Z1925⟩,⟨Z2757,(R Z7756 u28 28),Z2757,Z2757⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u71 Z1165 71),Z5615,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u104 104),(R Z6787 u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 Z2806 126),(R Z7809 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4859 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1377,Z5783,Z1377,Z1377⟩,⟨(R Z2188 u122 122),Z6923,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5005,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R Z1605 u127 127),Z6128,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R u45 Z2318 45) u61 61),Z7266,(R (R u45 Z2318 45) u61 61),(R (R u45 Z2318 45) u61 61)⟩,Z3417⟩,⟨⟨(R u82 Z909 82),(R (R Z5312 u63 63) u127 127),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1793,Z6500,Z1793,Z1793⟩,⟨Z2566,Z7605,Z2566,Z2566⟩,Z3691⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4771 u12 12) u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1197,Z5656,Z1197,Z1197⟩,⟨(R u71 Z2019 71),Z6835,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u115 Z2852 115)⟩,⟨⟨(R u65 Z421 65),(R (R Z4887 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1433 90),(R (R Z5859 u63 63) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2224,(R Z6993 u28 28),Z2224,Z2224⟩,(R u62 Z3193 62)⟩,⟨⟨Z677,(R (R Z5053 u63 63) u127 127),Z677,Z677⟩,⟨Z1659,Z6212,Z1659,Z1659⟩,⟨(R u126 Z2391 126),Z7349,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3472⟩,⟨⟨Z1038,Z5474,Z1038,Z1038⟩,⟨Z1836,Z6580,Z1836,Z1836⟩,⟨(R u116 (R u115 Z2647 115) 116),(R Z7690 u28 28),(R u116 (R u115 Z2647 115) 116),(R u116 (R u115 Z2647 115) 116)⟩,Z3737⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4815 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1233 u84 84),Z5703,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2056,Z6859,Z2056,Z2056⟩,(R u116 Z2911 116)⟩,⟨⟨(R u90 Z483 90),Z4931,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1496 u94 94),Z5984,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2244,(R Z7073 u80 80),Z2244,Z2244⟩,Z3317⟩,⟨⟨(R u7 Z720 7),Z5240,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z6300 u80 80),Z1712,Z1712⟩,⟨(R Z2452 u127 127),(R (R Z7444 u28 28) u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3550⟩,⟨⟨(R Z1075 u69 69),(R (R Z5520 u63 63) u127 127),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u45 Z1885 45),Z6664,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u116 Z2706 116),(R (R Z7736 u28 28) u104 104),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4839 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5740,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2161,(R Z6891 u28 28),Z2161,Z2161⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4977,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1574,Z6052,Z1574,Z1574⟩,⟨Z2274,(R Z7158 u104 104),Z2274,Z2274⟩,Z3359⟩,⟨⟨Z811,Z5265,Z811,Z811⟩,⟨Z1753,Z6420,Z1753,Z1753⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z7479 u80 80) u104 104),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3641⟩,⟨⟨(R u82 Z1121 82),(R (R Z5586 u63 63) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1936,Z6740,Z1936,Z1936⟩,⟨Z2767,(R (R Z7762 u28 28) u104 104),Z2767,Z2767⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1137 7),Z5598,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1949,(R Z6749 u80 80),Z1949,Z1949⟩,⟨(R u62 Z2777 62),(R Z7771 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4846 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R (R Z5749 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2167,(R Z6896 u104 104),Z2167,Z2167⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u45 Z606 45),Z4982,(R u45 Z606 45),(R u45 Z606 45)⟩,⟨Z1581,Z6068,Z1581,Z1581⟩,⟨Z2285,Z7185,Z2285,Z2285⟩,Z3378⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5284 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1760,Z6448,Z1760,Z1760⟩,⟨(R u57 Z2515 57),Z7572,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4739 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),Z5636,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z6810,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),(R Z7823 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4866 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z5800,Z1386,Z1386⟩,⟨Z2204,(R (R Z6936 u28 28) u80 80),Z2204,Z2204⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨Z655,Z5012,Z655,Z655⟩,⟨(R (R Z1629 u28 28) u64 64),Z6160,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 (R u45 Z2356 45) 62),(R Z7278 u104 104),(R u62 (R u45 Z2356 45) 62),(R u62 (R u45 Z2356 45) 62)⟩,Z3428⟩,⟨⟨(R u20 Z922 20),Z5432,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1813 u67 67),Z6532,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u116 Z2589 116),Z7627,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3708⟩⟩,⟨⟨⟨Z180,(R (R Z4777 u12 12) u76 76),Z180,Z180⟩,⟨Z1210,Z5666,Z1210,Z1210⟩,⟨Z2038,(R (R Z6843 u28 28) u104 104),Z2038,Z2038⟩,(R u115 Z2863 115)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1459,(R (R Z5872 u63 63) u127 127),Z1459,Z1459⟩,⟨Z2232,Z7024,Z2232,Z2232⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5215,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u1 Z1675 1),Z6244,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u45 Z2402 45),(R Z7411 u80 80),(R u45 Z2402 45),(R u45 Z2402 45)⟩,Z3505⟩,⟨⟨Z1051,(R (R Z5498 u63 63) u127 127),Z1051,Z1051⟩,⟨Z1853,Z6604,Z1853,Z1853⟩,⟨(R u115 Z2656 115),(R Z7696 u28 28),(R u115 Z2656 115),(R u115 Z2656 115)⟩,Z3757⟩⟩,⟨⟨⟨Z289,(R (R Z4823 u12 12) u76 76),Z289,Z289⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5710,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2112 121),(R Z6869 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2940 57)⟩,⟨⟨Z493,Z4952,Z493,Z493⟩,⟨(R u62 Z1510 62),Z6004,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2253,(R Z7097 u28 28),Z2253,Z2253⟩,Z3322⟩,⟨⟨(R u71 Z745 71),Z5247,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R Z6316 u80 80),Z1734,Z1734⟩,⟨Z2463,(R (R Z7449 u28 28) u80 80),Z2463,Z2463⟩,Z3609⟩,⟨⟨(R Z1098 u18 18),Z5539,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1903,Z6708,Z1903,Z1903⟩,⟨Z2729,(R (R Z7743 u28 28) u104 104),Z2729,Z2729⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1145 7),Z5604,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1959,Z6760,Z1959,Z1959⟩,⟨(R u62 Z2786 62),(R Z7787 u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4850 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,Z5757,Z1369,Z1369⟩,⟨Z2175,(R Z6907 u28 28),Z2175,Z2175⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z620 u5 5),(R (R Z4990 u63 63) u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1590,Z6092,Z1590,Z1590⟩,⟨(R Z2292 u76 76),(R Z7199 u80 80),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3385⟩,⟨⟨(R u65 Z854 65),Z5299,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1764,Z6464,Z1764,Z1764⟩,⟨(R u121 Z2542 121),(R Z7589 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4744 u12 12) u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1184,(R (R Z5642 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u7 Z1992 7),Z6818,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z7837,Z2825,Z2825⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4872 u12 12) u76 76),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1390,(R (R Z5816 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2216,(R (R Z6941 u80 80) u104 104),Z2216,Z2216⟩,(R u116 Z3115 116)⟩,⟨⟨Z663,(R (R Z5020 u63 63) u127 127),Z663,Z663⟩,⟨Z1641,Z6184,Z1641,Z1641⟩,⟨(R u62 Z2364 62),(R Z7299 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3445⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5445,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1822,(R (R Z6549 u28 28) u104 104),Z1822,Z1822⟩,⟨(R u116 (R u82 Z2602 82) 116),(R Z7649 u28 28),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,Z3716⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1223,Z5678,Z1223,Z1223⟩,⟨Z2047,Z6848,Z2047,Z2047⟩,Z2881⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1470 u61 61),Z5950,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2237,(R Z7058 u28 28),Z2237,Z2237⟩,(R u126 Z3301 126)⟩,⟨⟨Z705,Z5225,Z705,Z705⟩,⟨(R u65 Z1695 65),Z6260,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2426 u63 63),(R (R Z7418 u80 80) u104 104),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3519⟩,⟨⟨Z1058,Z5510,Z1058,Z1058⟩,⟨(R u116 Z1860 116),Z6628,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u115 Z2694 115) 116),Z7708,(R u116 (R u115 Z2694 115) 116),(R u116 (R u115 Z2694 115) 116)⟩,Z3761⟩⟩,⟨⟨⟨Z293,(R (R Z4828 u12 12) u76 76),Z293,Z293⟩,⟨(R u121 Z1276 121),Z5715,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z6880,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2954 121)⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4965 u63 63) u127 127),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R Z1521 u26 26),Z6020,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2264 u12 12),(R (R Z7132 u28 28) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3333⟩,⟨⟨(R u71 Z751 71),Z5255,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,(R Z6340 u80 80),Z1740,Z1740⟩,⟨(R Z2477 u64 64),(R Z7458 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3615⟩,⟨⟨(R u82 Z1103 82),(R (R Z5550 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1922 u69 69) u109 109),Z6723,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R Z2740 u61 61),(R (R Z7749 u28 28) u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1158 71),Z5611,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1971 u104 104),(R (R Z6783 u28 28) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2792 62),Z7799,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4856 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1374,(R (R Z5773 u63 63) u127 127),Z1374,Z1374⟩,⟨(R Z2185 u122 122),Z6913,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z646 u69 69),Z5000,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1602 u127 127),(R Z6112 u80 80),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u45 Z2308 45),(R (R Z7252 u28 28) u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3412⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5308,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R (R Z1788 u3 3) u51 51),Z6484,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u121 Z2550 121),(R Z7593 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4749 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1193 20),(R (R Z5651 u63 63) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1997 7),Z6831,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2849 u63 63)⟩,⟨⟨(R u1 Z398 1),(R (R Z4883 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1421 90),(R (R Z5852 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2221,(R Z6982 u28 28),Z2221,Z2221⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z667,Z5045,Z667,Z667⟩,⟨(R (R Z1655 u80 80) u94 94),Z6200,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u126 Z2386 126),(R Z7304 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3469⟩,⟨⟨Z1023,(R (R Z5463 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1829,(R Z6568 u28 28),Z1829,Z1829⟩,⟨(R u116 (R u115 Z2644 115) 116),Z7682,(R u116 (R u115 Z2644 115) 116),(R u116 (R u115 Z2644 115) 116)⟩,Z3732⟩⟩,⟨⟨⟨Z267,(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127),Z267,Z267⟩,⟨(R Z1230 u84 84),Z5694,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2053,Z6856,Z2053,Z2053⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨(R u90 Z472 90),Z4926,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1487,Z5968,Z1487,Z1487⟩,⟨Z2241,(R Z7063 u104 104),Z2241,Z2241⟩,(R u126 Z3305 126)⟩,⟨⟨(R u7 Z714 7),Z5235,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z6276 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u109 109),(R Z7436 u80 80),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3528⟩,⟨⟨(R Z1072 u69 69),Z5515,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u45 Z1876 45),Z6644,(R u45 Z1876 45),(R u45 Z1876 45)⟩,⟨(R u116 (R u115 Z2700 115) 116),Z7727,(R u116 (R u115 Z2700 115) 116),(R u116 (R u115 Z2700 115) 116)⟩,Z3776⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z4836 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5734,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2151,Z6888,Z2151,Z2151⟩,(R u121 Z2958 121)⟩,⟨⟨Z535,Z4970,Z535,Z535⟩,⟨Z1556,Z6036,Z1556,Z1556⟩,⟨Z2270,(R Z7147 u104 104),Z2270,Z2270⟩,Z3352⟩,⟨⟨(R Z780 u12 12),Z5261,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1750,(R Z6409 u28 28),Z1750,Z1750⟩,⟨(R Z2501 u104 104),(R (R Z7469 u80 80) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3632⟩,⟨⟨(R u82 Z1114 82),(R (R Z5576 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1928,Z6727,Z1928,Z1928⟩,⟨Z2758,(R Z7758 u28 28),Z2758,Z2758⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4734 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1167 71),(R (R Z5616 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1975,(R (R Z6788 u80 80) u104 104),Z1975,Z1975⟩,⟨(R u126 Z2807 126),Z7812,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4861 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,Z5784,Z1378,Z1378⟩,⟨Z2189,Z6924,Z2189,Z2189⟩,Z3071⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5006,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨Z1606,Z6136,Z1606,Z1606⟩,⟨(R (R u45 Z2320 45) u61 61),(R Z7267 u104 104),(R (R u45 Z2320 45) u61 61),(R (R u45 Z2320 45) u61 61)⟩,Z3422⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5418,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u115 Z1794 115),Z6508,(R u115 Z1794 115),(R u115 Z1794 115)⟩,⟨(R Z2581 u52 52),(R Z7607 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3692⟩⟩,⟨⟨⟨Z141,(R (R Z4772 u12 12) u76 76),Z141,Z141⟩,⟨(R u20 Z1199 20),Z5661,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u71 Z2021 71),(R Z6839 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2854⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5861 u63 63) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2225,(R Z6995 u28 28),Z2225,Z2225⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z683,(R (R Z5055 u63 63) u127 127),Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z6216 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),(R (R Z7357 u28 28) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3475⟩,⟨⟨(R Z1044 u5 5),Z5475,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1846,(R Z6584 u104 104),Z1846,Z1846⟩,⟨(R u116 (R u115 Z2648 115) 116),(R Z7691 u28 28),(R u116 (R u115 Z2648 115) 116),(R u116 (R u115 Z2648 115) 116)⟩,Z3739⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z4816 u12 12) u76 76),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R Z1234 u84 84),(R (R Z5704 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2083,Z6860,Z2083,Z2083⟩,(R u116 Z2917 116)⟩,⟨⟨Z484,Z4933,Z484,Z484⟩,⟨(R Z1497 u94 94),Z5988,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2245,(R Z7074 u80 80),Z2245,Z2245⟩,Z3318⟩,⟨⟨(R u7 Z722 7),Z5241,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R Z6304 u80 80),Z1723,Z1723⟩,⟨(R (R Z2453 u109 109) u127 127),(R (R Z7445 u28 28) u80 80),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3572⟩,⟨⟨Z1076,Z5528,Z1076,Z1076⟩,⟨(R u45 Z1888 45),Z6672,(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨(R u116 Z2709 116),(R Z7737 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4840 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5741,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2162,Z6892,Z2162,Z2162⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4978 u63 63) u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1577 u63 63),Z6056,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2276,Z7160,Z2276,Z2276⟩,Z3372⟩,⟨⟨(R u1 Z823 1),(R (R Z5267 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,Z6424,Z1755,Z1755⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z7482 u80 80) u104 104),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3642⟩,⟨⟨(R Z1126 u94 94),Z5588,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1937,Z6741,Z1937,Z1937⟩,⟨Z2770,(R Z7763 u28 28),Z2770,Z2770⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39025 ok39025)
