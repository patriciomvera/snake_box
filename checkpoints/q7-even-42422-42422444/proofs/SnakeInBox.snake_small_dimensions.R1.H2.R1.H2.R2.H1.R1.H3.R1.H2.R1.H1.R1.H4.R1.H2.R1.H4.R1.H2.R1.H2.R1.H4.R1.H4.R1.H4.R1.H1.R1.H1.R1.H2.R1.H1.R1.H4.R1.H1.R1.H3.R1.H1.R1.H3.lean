import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s37288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 8191237149027105013768) (lf 57349)) (node (lf 15100780689) (lf 123154631229498) (lf 15100780689) (lf 15100780689)) (node (lf 114912455598217) (lf 128656283091016) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369789603) (lf 1026937269984591948) (lf 15369789603) (lf 15369789603))) (node (node (lf 900799099506311300) (lf 3490135) (lf 7453232284685629177876) (lf 900799099506311300)) (node (lf 26941055082509) (lf 981901276328181844) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 8412580083304722071596) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9224435015574619766954) (lf 8486529217773582450784) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1712273) (lf 3539327) (lf 828755800930730020) (lf 1712273)) (node (lf 105015777091763) (lf 10469457948) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 8265096208204882935862) (lf 1777753) (lf 1777753)) (node (lf 958547) (lf 1130514568150859812) (lf 958547) (lf 958547))) (node (node (lf 14563844233) (lf 15704342539) (lf 8781623053369664536624) (lf 14563844233)) (node (lf 5570650179) (lf 9150566931048665137180) (lf 5570650179) (lf 5570650179)) (node (lf 6510321741) (lf 1116998268757835840) (lf 6510321741) (lf 6510321741)) (node (lf 210014640652382) (lf 6124985639985762959368) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597573) (lf 3408183) (lf 855766401967898636) (lf 1597573)) (node (lf 11476983971) (lf 963875882702389312) (lf 11476983971) (lf 11476983971)) (node (lf 129207314800843) (lf 126458065109076) (lf 129207314800843) (lf 129207314800843)) (node (lf 129757741858980) (lf 1035953265466703948) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 828753600967917590) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 1008923970718318603) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1080958476085723180) (lf 6107603027) (lf 6107603027)) (node (lf 16175177957) (lf 137997836664840) (lf 16175177957) (lf 16175177957))) (node (node (lf 1243008891726479364) (lf 963856087935844363) (lf 104465954029606) (lf 1243008891726479364)) (node (lf 9076653868811560468630) (lf 774704902915325980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 900825483422728250) (lf 136903762043093) (lf 136903762043093)) (node (lf 1859795) (lf 1130514568553513002) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 954857684640038923) (lf 936859785516154954) (lf 120407060603027)) (node (lf 97926681079912863791333380) (lf 125355869110316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338127) (lf 9150593972437638709312) (lf 6510338127) (lf 6510338127)) (node (lf 3293443) (lf 7674521149379438624776) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 7453232280287582666764) (lf 4630585349)) (node (lf 56628540203047) (lf 963880280480464968) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162573) (lf 136354072559706) (lf 59928820162573) (lf 59928820162573)) (node (lf 1108016365720846502) (lf 8855419056655101018196) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385035) (lf 3375473) (lf 972859988790263830) (lf 385035)) (node (lf 132504104607917) (lf 1035947770391609434) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734814781461) (lf 8855464070661142249516) (lf 46734814781461) (lf 46734814781461)) (node (lf 131407411994831) (lf 1130517865075179532) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14295474325) (lf 11543830572) (lf 1071947978161831974) (lf 14295474325)) (node (lf 11584825526706189451290) (lf 7896071240443822080028) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16711950553) (lf 126450682921018) (lf 16711950553) (lf 16711950553)) (node (lf 7986798647) (lf 16845832262) (lf 7986798647) (lf 7986798647))) (node (node (lf 10478164998020038557708) (lf 864791193341919286) (lf 972888582937837642) (lf 10478164998020038557708)) (node (lf 56630151028807) (lf 131953610063926) (lf 56630151028807) (lf 56630151028807)) (node (lf 1008928926440472734) (lf 1117002666804346952) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162383) (lf 855775197792616456) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3293515) (lf 909831587729326092) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 119852807847947) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 819749694074175532) (lf 7449862223) (lf 7449862223)) (node (lf 61030076604459) (lf 9150593984532266614870) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 927828394321723526) (lf 3539321) (lf 8191147086930162090010) (lf 927828394321723526)) (node (lf 12416606373) (lf 1117015861950873696) (lf 12416606373) (lf 12416606373)) (node (lf 52232775721031) (lf 8412580088802280210486) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510795824) (lf 1130500273828397082) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782210711) (lf 14228217940) (lf 1071961176328224810) (lf 118209782210711)) (node (lf 175926223011888) (lf 1026906483658948636) (lf 175926223011888) (lf 175926223011888)) (node (lf 121510733373595) (lf 1053968763756265530) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315055288) (lf 138002668585030) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10671579287) (lf 1080963973643681803) (lf 8781623070961850581072) (lf 10671579287)) (node (lf 5436416071) (lf 116561118134336) (lf 5436416071) (lf 5436416071)) (node (lf 123709890961617) (lf 8412724213885960978504) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162395) (lf 101164197134344) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548869) (lf 3309867) (lf 972852292208869384) (lf 548869)) (node (lf 1843393) (lf 128649974464523) (lf 1843393) (lf 1843393)) (node (lf 118760746287240) (lf 14362001484) (lf 118760746287240) (lf 118760746287240)) (node (lf 15772442819) (lf 1117009263874179148) (lf 15772442819) (lf 15772442819))) (node (node (lf 352267) (lf 3391835) (lf 101165002440724) (lf 352267)) (node (lf 90673421238057828838834188) (lf 1026937272601968724) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353737) (lf 7822320301741961707564) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315742821) (lf 9150666049822886068324) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812111379) (lf 10470121500) (lf 909828290805055524) (lf 1812111379)) (node (lf 101717107859607) (lf 116558702215196) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348809) (lf 8265105215404137693238) (lf 53332287348809) (lf 53332287348809)) (node (lf 974899) (lf 138001058676774) (lf 974899) (lf 974899))) (node (node (lf 1777849) (lf 16644104312) (lf 111063426596938) (lf 1777849)) (node (lf 14161584323) (lf 8634103132980131954716) (lf 14161584323) (lf 14161584323)) (node (lf 6241755165) (lf 8634031095177303195712) (lf 6241755165) (lf 6241755165)) (node (lf 17249018081) (lf 7453151213295266594824) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597575) (lf 3391803) (lf 6493947545257412608012) (lf 1597575)) (node (lf 15235113123) (lf 1008911878976176192) (lf 15235113123) (lf 15235113123)) (node (lf 1053955576127045770) (lf 119861129461846) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1892455) (lf 1053968763756265548) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3457381) (lf 104465953898518) (lf 95118293049477)) (node (lf 7449485359) (lf 1035945571368353878) (lf 7449485359) (lf 7449485359)) (node (lf 6107586627) (lf 8634031084182186917932) (lf 6107586627) (lf 6107586627)) (node (lf 62129856929895) (lf 1130525561388253192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295408787) (lf 1008892084880637963) (lf 936849888703545382) (lf 14295408787)) (node (lf 12953526455) (lf 9150359765465805717532) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 1116998268757737530) (lf 15101272279) (lf 15101272279)) (node (lf 991349) (lf 138001058758704) (lf 991349) (lf 991349))) (node (node (lf 981871590655615114) (lf 981879286095626284) (lf 999917876880851032) (lf 981871590655615114)) (node (lf 125908377182403) (lf 136350985551916) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087583) (lf 9150611986836148224064) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 6125012661583527231496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 7453250294686092181516) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1026930675263766600) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939107644646129676) (lf 131956428636256) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121098343) (lf 9150593983432754987092) (lf 8121098343) (lf 8121098343))) (node (node (lf 647199) (lf 3359091) (lf 747682205236772890) (lf 647199)) (node (lf 131954281685164) (lf 1080983766665396314) (lf 131954281685164) (lf 131954281685164)) (node (lf 102762974726246480931749908) (lf 8855491092258906521644) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 131957436235982) (lf 1130488178931875862) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10256777031044682629126) (lf 475147) (lf 8781650069469870669862) (lf 10256777031044682629126)) (node (lf 4094124061) (lf 900805692481929244) (lf 4094124061) (lf 4094124061)) (node (lf 51133398212635) (lf 1008922871206674490) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130743) (lf 122058139672670) (lf 16712130743) (lf 16712130743))) (node (node (lf 86322065875085) (lf 100064886882358) (lf 1071978769856446558) (lf 86322065875085)) (node (lf 56630687948871) (lf 622650) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690018385) (lf 8412670170690432434248) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293455) (lf 7969741112153366380552) (lf 3293455) (lf 3293455)))) (node (node (node (lf 581639) (lf 3457357) (lf 1071961174314958860) (lf 581639)) (node (lf 129204227498147) (lf 125351037075467) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 8855256905078282829868) (lf 16040730831) (lf 16040730831)) (node (lf 13355929156955920744490) (lf 9150639020528540401750) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 5435957261) (lf 3391869) (lf 936849887898239002) (lf 5435957261)) (node (lf 12349489300) (lf 1053967666459263076) (lf 12349489300) (lf 12349489300)) (node (lf 52232641372183) (lf 7896107283534492270646) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419363505) (lf 137999044624410) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416376981) (lf 14630469643) (lf 104465954111536) (lf 12416376981)) (node (lf 106115691389105) (lf 7896161312436369653788) (lf 106115691389105) (lf 106115691389105)) (node (lf 120410684874907) (lf 7822320312737077985344) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056411) (lf 1130522267282505802) (lf 2056411) (lf 2056411))) (node (node (lf 14966579351) (lf 105562444922938) (lf 14966579351) (lf 14966579351)) (node (lf 4899528713) (lf 125357211287616) (lf 4899528713) (lf 4899528713)) (node (lf 15101272273) (lf 9150593976835685220424) (lf 15101272273) (lf 15101272273)) (node (lf 3375389) (lf 999900281473581064) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548875) (lf 3440941) (lf 8191264170624869285896) (lf 548875)) (node (lf 2617548835) (lf 136348502523962) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 15435874380) (lf 50032947060803) (lf 50032947060803)) (node (lf 6778806341) (lf 1026940568519524428) (lf 6778806341) (lf 6778806341))) (node (node (lf 1400971) (lf 3539291) (lf 909831588266197012) (lf 1400971)) (node (lf 95119232770189) (lf 1080980466318344203) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898670280) (lf 8855337969871575646252) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584194637) (lf 9150666053121420951658) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 85771235573788) (lf 972867685371658276) (lf 12013707411)) (node (lf 105015642742935) (lf 125354795368476) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 8412697182392592056374) (lf 66526963769429) (lf 66526963769429)) (node (lf 13651122103079349665842) (lf 1130517866820010022) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 32437539397651) (lf 819749699509993516) (lf 130854635896942) (lf 32437539397651)) (node (lf 1017928978064244931) (lf 11543199788) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101305045) (lf 8412679173491640680512) (lf 15101305045) (lf 15101305045)) (node (lf 17248821441) (lf 5682272789415183171592) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335443) (lf 3522875) (lf 7674539165976971395084) (lf 1335443)) (node (lf 125905692565667) (lf 1053947873035026443) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921925) (lf 128657222615126) (lf 44535388921925) (lf 44535388921925)) (node (lf 65428391780423) (lf 1117024657037197388) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 774704907479523466) (lf 3391851) (lf 972878684648833046) (lf 774704907479523466)) (node (lf 1450033) (lf 1080981565829988363) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 8855419034664868462636) (lf 14295916691) (lf 14295916691)) (node (lf 7449960551) (lf 1130496974353940492) (lf 7449960551) (lf 7449960551))) (node (node (lf 10537312389) (lf 1035913685262712860) (lf 104464745283622) (lf 10537312389)) (node (lf 16711688377) (lf 900805692213379100) (lf 16711688377) (lf 16711688377)) (node (lf 123709622493385) (lf 981894675969933370) (lf 123709622493385) (lf 123709622493385)) (node (lf 991351) (lf 1130514568956166192) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 1026915282369413164) (lf 909834889619652676) (lf 15944730714125)) (node (lf 125908377182341) (lf 12214435894) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025162959) (lf 8855491103254022799424) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227913) (lf 693629114103578632) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 7453277316283856453644) (lf 11074084997)) (node (lf 1035927981061849222) (lf 1053952271081603083) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 131956697071716) (lf 5436465223) (lf 5436465223)) (node (lf 7584129097) (lf 9150666041026793046100) (lf 7584129097) (lf 7584129097))) (node (node (lf 1187975) (lf 3506547) (lf 855777398023864346) (lf 1187975)) (node (lf 1466419) (lf 1026943867054456843) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 900819985864540214) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946225) (lf 138001461198870) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 12886040640) (lf 7969786166841337839658) (lf 10671546515)) (node (lf 106115691372703) (lf 8265042150715703230492) (lf 106115691372703) (lf 106115691372703)) (node (lf 12765570287955625001034) (lf 1117010363385823290) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 1117028512710705334) (lf 16845881414) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302559) (lf 981884780365135883) (lf 7969930296323065118788) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 15033172026) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1585320401323098192) (lf 8043744296414825070664) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227925) (lf 7231889363602151653384) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3211601) (lf 7969903243938975268876) (lf 1122313)) (node (lf 128654337392778) (lf 128652189450316) (lf 128654337392778) (lf 128654337392778)) (node (lf 1071978771065200842) (lf 954857684640153644) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 130307900137643) (lf 9150593986731289870426) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 9731940489) (lf 3506557) (lf 936853186433122330) (lf 9731940489)) (node (lf 1499191) (lf 1053968765970890854) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 8486403093894271664182) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153054011731837136) (lf 1130517866014703642) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1777815) (lf 15033524320) (lf 972881984928546864) (lf 1777815)) (node (lf 12953526449) (lf 8486457122796149047324) (lf 12953526449) (lf 12953526449)) (node (lf 9224362949183415074970) (lf 8412616123096857378880) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105595) (lf 1130534363252768862) (lf 2105595) (lf 2105595))) (node (node (lf 15100797085) (lf 9328754746) (lf 15100797085) (lf 15100797085)) (node (lf 5973286981) (lf 136352327729216) (lf 5973286981) (lf 5973286981)) (node (lf 1859683) (lf 8634112164368642523208) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 936853185225162760) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 828743704692031500) (lf 1106053)) (node (lf 11208532131) (lf 105562445021248) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 117661971955796) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 107598678076771388835266596) (lf 1035951066443415628) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 42333143932933) (lf 3318163) (lf 972858889278636052) (lf 42333143932933)) (node (lf 130303739076749) (lf 981902375571374166) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609906933904) (lf 1008900880974053420) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7315497005) (lf 1130496974085505032) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013756563) (lf 954848891969896476) (lf 8781415882289246978086) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 136349911810076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601495457864) (lf 8855464076158700388406) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2023603) (lf 138001058709546) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 864785695783780396) (lf 114361557975110) (lf 50031738740763)) (node (lf 55530505183301) (lf 116559775957036) (lf 55530505183301) (lf 55530505183301)) (node (lf 1826911) (lf 8634058116775067467840) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 855766401699463176) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3440961) (lf 6272640659568023879692) (lf 1089541)) (node (lf 125905692565637) (lf 1116998270033264704) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132458688525) (lf 125358956118106) (lf 51132458688525) (lf 51132458688525)) (node (lf 1108016365720846502) (lf 8634040113371674230868) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385041) (lf 3162479) (lf 936853186164686870) (lf 385041)) (node (lf 11216124826914795126800) (lf 1008926172627337306) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 8855446056262632734764) (lf 14698569923) (lf 14698569923)) (node (lf 110620845065368920025317422) (lf 104463000838156) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408773) (lf 1080949681804935196) (lf 909818389160575014) (lf 14295408773)) (node (lf 32439015923739) (lf 1026906483658801180) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368585) (lf 1117002666804314170) (lf 14564368585) (lf 14564368585)) (node (lf 974951) (lf 1130525564072607792) (lf 974951) (lf 974951))) (node (node (lf 10478020865789331144716) (lf 1080958477897957420) (lf 118760007204934) (lf 10478020865789331144716)) (node (lf 8412670170696942895236) (lf 123157516910646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1008928926708973774) (lf 963880277192048712) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195149) (lf 738665110377365512) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 909828289194442764) (lf 13221601413)) (node (lf 58826892337187) (lf 116553870311435) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989323) (lf 136354877866086) (lf 6375989323) (lf 6375989323)) (node (lf 1925227) (lf 8412724221582542372950) (lf 1925227) (lf 1925227))) (node (node (lf 1695883) (lf 3408249) (lf 8191120065332397817882) (lf 1695883)) (node (lf 1466531) (lf 1053965465221333003) (lf 1466531) (lf 1466531)) (node (lf 972894631594852500) (lf 864791189114060854) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7584194641) (lf 1130525562327777302) (lf 7584194641) (lf 7584194641))) (node (node (lf 14429708439) (lf 622603) (lf 909831589742592042) (lf 14429708439)) (node (lf 105565935550622) (lf 9150485866255372320796) (lf 105565935550622) (lf 105565935550622)) (node (lf 12765570287405265141786) (lf 1035953265466703930) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 141303956299993) (lf 118760007442520) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1302683) (lf 1026920777309929483) (lf 999917870841004102) (lf 1302683)) (node (lf 48933166964805) (lf 16107044922) (lf 48933166964805) (lf 48933166964805)) (node (lf 15101321433) (lf 9150548940839411433544) (lf 15101321433) (lf 15101321433)) (node (lf 3227927) (lf 855780695350837256) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1188989884648439812) (lf 3391829) (lf 855766402504769556) (lf 1188989884648439812)) (node (lf 26941055131661) (lf 136348770959436) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 7379562415175108132908) (lf 62128917192781) (lf 62128917192781)) (node (lf 129207851638955) (lf 9150612001129799385178) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187977) (lf 3408255) (lf 8781587012478017601562) (lf 1187977)) (node (lf 1396180759362289702) (lf 1080992562758418538) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9076798002144061571222) (lf 1026920777310109750) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153054011731607728) (lf 1130494776941264932) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1220745) (lf 15301959780) (lf 936845484885590064) (lf 1220745)) (node (lf 4765294659) (lf 9150548916650155622428) (lf 4765294659) (lf 4765294659)) (node (lf 6241869909) (lf 981890277923455040) (lf 6241869909) (lf 6241869909)) (node (lf 2105565) (lf 630578719320277000) (lf 2105565) (lf 2105565))) (node (node (lf 1286289) (lf 117656804573242) (lf 1286289) (lf 1286289)) (node (lf 48933703852041) (lf 119860189937736) (lf 48933703852041) (lf 48933703852041)) (node (lf 6913024067) (lf 9150666034429723279432) (lf 6913024067) (lf 6913024067)) (node (lf 3211559) (lf 882780298453483528) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 8781532959386884407304) (lf 90117)) (node (lf 15101075613) (lf 125351036928011) (lf 15101075613) (lf 15101075613)) (node (lf 119310502109321) (lf 131954818023496) (lf 119310502109321) (lf 119310502109321)) (node (lf 15772475619) (lf 1035944469373550668) (lf 15772475619) (lf 15772475619))) (node (node (lf 1138699) (lf 3178841) (lf 7453250299084138692628) (lf 1138699)) (node (lf 33538393350157) (lf 1008922873824018516) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573321) (lf 8633941012189639344172) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224444022773874507946) (lf 8855464099248444571744) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14027202705) (lf 136348770959367) (lf 7453250307880231714852) (lf 14027202705)) (node (lf 101717107957927) (lf 105563585773596) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 8412670160794827784246) (lf 53332287348821) (lf 53332287348821)) (node (lf 958515) (lf 1130496976098770982) (lf 958515) (lf 958515))) (node (node (lf 14564139157) (lf 15704612970) (lf 8781650074967428808752) (lf 14564139157)) (node (lf 6644392003) (lf 8412724189696705167388) (lf 6644392003) (lf 6644392003)) (node (lf 6510321693) (lf 7896161332227578953792) (lf 6510321693) (lf 6510321693)) (node (lf 25636552814) (lf 828743704423596040) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1138823) (lf 3424567) (lf 7453160222693544607756) (lf 1138823)) (node (lf 12013854883) (lf 981890277923356683) (lf 12013854883) (lf 12013854883)) (node (lf 129207314768067) (lf 128657088397396) (lf 129207314768067) (lf 129207314768067)) (node (lf 125909249589412) (lf 1053967664244621388) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 81000834017453136398098442) (lf 3514795) (lf 7453232285785140805654) (lf 81000834017453136398098442)) (node (lf 1062946280693858444) (lf 1008923973604081750) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5704933443) (lf 1116987273641558060) (lf 5704933443) (lf 5704933443)) (node (lf 16175177901) (lf 1130514566271811592) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182981046450943836164) (lf 963856091493089308) (lf 882806693175001126) (lf 10182981046450943836164)) (node (lf 12953526455) (lf 7822194192156302082076) (lf 12953526455) (lf 12953526455)) (node (lf 14564384981) (lf 954868679756480570) (lf 14564384981) (lf 14564384981)) (node (lf 1859763) (lf 1130517867088445482) (lf 1859763) (lf 1859763))) (node (node (lf 120407194820755) (lf 954857688331354156) (lf 972888582535184458) (lf 120407194820755)) (node (lf 97926681115941660810297348) (lf 126455380754476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338079) (lf 8486529200181396406336) (lf 6510338079) (lf 6510338079)) (node (lf 3318163) (lf 7969669054559328321544) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3457347) (lf 828755799320117260) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 963880280748900424) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928551661581) (lf 125359358771296) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584145509) (lf 8412724220483030745172) (lf 7584145509) (lf 7584145509))) (node (node (lf 647179) (lf 3408241) (lf 7969930271034297679894) (lf 647179)) (node (lf 132503030833297) (lf 1053962166686400523) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 9150611975841031946284) (lf 48933972254741) (lf 48933972254741)) (node (lf 131957436268774) (lf 1130525561656688652) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14295408773) (lf 11543863340) (lf 7969903258232626429990) (lf 14295408773)) (node (lf 1414162721943142426) (lf 8265006121918684200988) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711885001) (lf 128649974612026) (lf 16711885001) (lf 16711885001)) (node (lf 7986667575) (lf 111063023394890) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361557) (lf 900819990092513334) (lf 972891881472720976) (lf 10537361557)) (node (lf 47834057990211) (lf 136351656640566) (lf 47834057990211) (lf 47834057990211)) (node (lf 1004422578034032798) (lf 7896161336625625464904) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211535) (lf 7231871349203642138632) (lf 3211535) (lf 3211535)))) (node (node (node (lf 73735) (lf 3342667) (lf 936853185493598220) (lf 73735)) (node (lf 90068884478223274941366282) (lf 119856096297036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465414) (lf 7084369473998944649260) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13355938164705535475786) (lf 8486529212276024311894) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1187857) (lf 3187075) (lf 104465953931290) (lf 1187857)) (node (lf 12013838485) (lf 1117015862219309152) (lf 12013838485) (lf 12013838485)) (node (lf 52232775720983) (lf 9150449851752004452406) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192107217) (lf 138001058578458) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551422750854) (lf 14362402902) (lf 909820588183830570) (lf 7896026205551422750854)) (node (lf 21475369020) (lf 1035913683047907356) (lf 21475369020) (lf 21475369020)) (node (lf 122610245066955) (lf 1080990361923141690) (lf 122610245066955) (lf 122610245066955)) (node (lf 136905708208312) (lf 138003608223814) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12819095707) (lf 1080963975456096310) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 117660629778496) (lf 44535120453641) (lf 44535120453641)) (node (lf 15101305049) (lf 8486511190180933402696) (lf 15101305049) (lf 15101305049)) (node (lf 3195163) (lf 909828288926007304) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548871) (lf 3326251) (lf 999873890375745544) (lf 548871)) (node (lf 15101075601) (lf 128652189450298) (lf 15101075601) (lf 15101075601)) (node (lf 118761216090248) (lf 14630469708) (lf 118761216090248) (lf 118761216090248)) (node (lf 15772442787) (lf 1008923970718318668) (lf 15772442787) (lf 15772442787))) (node (node (lf 614411) (lf 3440987) (lf 909828289731313684) (lf 614411)) (node (lf 90673421238059478307602444) (lf 1035944471856726100) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085524113) (lf 7896107278036934131756) (lf 123709085524113) (lf 123709085524113)) (node (lf 7315742797) (lf 8855491124144743727206) (lf 7315742797) (lf 7315742797))) (node (node (lf 1812127763) (lf 774704907143184412) (lf 909831589339938852) (lf 1812127763)) (node (lf 135802102669463) (lf 117658213859356) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769431) (lf 8412679167994082541622) (lf 66526963769431) (lf 66526963769431)) (node (lf 811091) (lf 138001461329958) (lf 811091) (lf 811091))) (node (node (lf 972878684649324680) (lf 16643981323) (lf 114361961480272) (lf 972878684649324680)) (node (lf 15235326147) (lf 8855464061865049227292) (lf 15235326147) (lf 15235326147)) (node (lf 15101305051) (lf 9150539929242110165056) (lf 15101305051) (lf 15101305051)) (node (lf 17249018049) (lf 7674512142180183867400) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204363) (lf 3440955) (lf 828747003226963980) (lf 1204363)) (node (lf 1351717) (lf 1026926274868150283) (lf 1351717) (lf 1351717)) (node (lf 1053962173398212746) (lf 123159664394326) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7449927751) (lf 1080990361923141708) (lf 7449927751) (lf 7449927751))) (node (node (lf 6346382602072256233604) (lf 3506533) (lf 101165136658454) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1053959967663112203) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 9150539918246993887276) (lf 14430150867) (lf 14430150867)) (node (lf 7584211051) (lf 1130488178260787212) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537312403) (lf 1008892087766876188) (lf 972878685722574886) (lf 10537312403)) (node (lf 136902151184567) (lf 7379517370382741323804) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762043081) (lf 109956263641146) (lf 136903762043081) (lf 136903762043081)) (node (lf 958565) (lf 104465416757296) (lf 958565) (lf 958565))) (node (node (lf 981870491076804746) (lf 1008900880973791243) (lf 1071975470918910040) (lf 981870491076804746)) (node (lf 125908377215173) (lf 12214288438) (lf 125908377215173) (lf 125908377215173)) (node (lf 105784551419033653416149022) (lf 8634112159970596012096) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3383707) (lf 6272586614173472079880) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 7969759128750899150860) (lf 4630683653)) (node (lf 127005875298467) (lf 1026930672914726923) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114897932) (lf 136354475212896) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584145481) (lf 8855464092651374805076) (lf 7584145481) (lf 7584145481))) (node (node (lf 647215) (lf 3391859) (lf 7453232287984164061210) (lf 647215)) (node (lf 131953275011216) (lf 1117012563415990362) (lf 131953275011216) (lf 131953275011216)) (node (lf 102762974726248130400518164) (lf 9150638997438796218412) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131407344877774) (lf 1130496975025029142) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10256777044238822162438) (lf 1138746) (lf 828759099868315690) (lf 10256777044238822162438)) (node (lf 4362575917) (lf 7822320292945868685340) (lf 4362575917) (lf 4362575917)) (node (lf 52232909905947) (lf 1080980466318344250) (lf 52232909905947) (lf 52232909905947)) (node (lf 16577781975) (lf 138003608961118) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312397) (lf 954863185889493046) (lf 936856480001867844) (lf 10537312397)) (node (lf 98530627489893313900199942) (lf 14227767354) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944728738600517712) (lf 8486457146985404858440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326223) (lf 8191102041038283653128) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122439) (lf 3490125) (lf 7674728317161321299980) (lf 1122439)) (node (lf 94569476931722) (lf 125353654517836) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972619) (lf 9150404810258172526636) (lf 14966972619) (lf 14966972619)) (node (lf 13355938164155175485482) (lf 9150666042126304673878) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 3288473609) (lf 3416479) (lf 972878684917268506) (lf 3288473609)) (node (lf 101167016476820) (lf 1080989262411497483) (lf 101167016476820) (lf 101167016476820)) (node (lf 103367511432038939215151174) (lf 8043681236124437119030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507191877809) (lf 909811794976522266) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563860629) (lf 14630871130) (lf 909828291610361904) (lf 14563860629)) (node (lf 12953575609) (lf 8043735265026314502172) (lf 12953575609) (lf 12953575609)) (node (lf 9224371956933029675210) (lf 7896107289032050409536) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 892989) (lf 1130525565817438282) (lf 892989) (lf 892989))) (node (node (lf 14966841503) (lf 109960223064122) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852101) (lf 126456722931776) (lf 48933703852101) (lf 48933703852101)) (node (lf 17248821465) (lf 8486529204579442917448) (lf 17248821465) (lf 17248821465)) (node (lf 3391773) (lf 882809989696618504) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 7969930263337716285448) (lf 548883)) (node (lf 2885984291) (lf 136348770959418) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 15704342604) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693637) (lf 1080983764853276748) (lf 7315693637) (lf 7315693637))) (node (node (lf 1663115) (lf 3211615) (lf 882786895523250196) (lf 1663115)) (node (lf 130303739125901) (lf 1080980468130512980) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322158224) (lf 9150485875051465343020) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584194605) (lf 16845881461) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161191059) (lf 864776894657298443) (lf 828755801064947750) (lf 14161191059)) (node (lf 135802505322647) (lf 126454307012636) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426865737) (lf 8412724203990356328502) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056439) (lf 1130522264866586662) (lf 2056439) (lf 2056439))) (node (node (lf 50029725442067) (lf 94561892663307) (lf 107764488126532) (lf 50029725442067)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 15101304989) (lf 9150548936441364922432) (lf 15101304989) (lf 15101304989)) (node (lf 1157561459784024256) (lf 6272568599774962565128) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8191048000041778364428) (lf 1597587)) (node (lf 15369281699) (lf 1053947875249963072) (lf 15369281699) (lf 15369281699)) (node (lf 59928820162635) (lf 131955757547606) (lf 59928820162635) (lf 59928820162635)) (node (lf 61029808136231) (lf 8043744303011894837332) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 774704907278172292) (lf 3457387) (lf 999900282413105174) (lf 774704907278172292)) (node (lf 62126769446957) (lf 1117010364392734806) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 9150566939844758159404) (lf 14698602707) (lf 14698602707)) (node (lf 7449960527) (lf 792710508083281932) (lf 7449960527) (lf 7449960527))) (node (node (lf 1286293) (lf 1053928081825431563) (lf 909831589474156582) (lf 1286293)) (node (lf 2039993) (lf 963856087936090140) (lf 2039993) (lf 2039993)) (node (lf 136904298930389) (lf 1008916274136809530) (lf 136904298930389) (lf 136904298930389)) (node (lf 8121147495) (lf 936845487368699952) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129237069845) (lf 1035922481624170540) (lf 972885284402954308) (lf 51129237069845)) (node (lf 1026937276696404162) (lf 116560447045686) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 123710025162911) (lf 9150639008433912496192) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260681) (lf 7453178234893030866952) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 7969786150348663422988) (lf 13221568645)) (node (lf 126456052375686) (lf 1080973870792310856) (lf 126456052375686) (lf 126456052375686)) (node (lf 6376005711) (lf 136354743648356) (lf 6376005711) (lf 6376005711)) (node (lf 8121000009) (lf 8412697199984778100822) (lf 8121000009) (lf 8121000009))) (node (node (lf 1302673) (lf 3539315) (lf 7453250302382673575962) (lf 1302673)) (node (lf 3959873587) (lf 1026943869671735392) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 1026920777309962294) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211025) (lf 137998776188950) (lf 7584211025) (lf 7584211025))) (node (node (lf 12282159251) (lf 13422878792) (lf 104465954062378) (lf 12282159251)) (node (lf 105565935550622) (lf 8412616103305648078876) (lf 105565935550622) (lf 105565935550622)) (node (lf 12765570287955625000986) (lf 1008926169741606970) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2039929) (lf 111063426048074) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 981884783653765174) (lf 972888576092618822) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 15301640250) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212113) (lf 8265105225299742343240) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277077) (lf 765686708141637640) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188959098322862084) (lf 3244369) (lf 8781559983183671934988) (lf 1188959098322862084)) (node (lf 1417261) (lf 131948912148491) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1008900880973905964) (lf 1712209) (lf 1712209)) (node (lf 131407411962059) (lf 8486529214475047567450) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187981) (lf 3539325) (lf 909811792090808346) (lf 1187981)) (node (lf 30239992635415) (lf 1080990363735162982) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068439) (lf 8633977046484216512566) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153054011731837104) (lf 999883787524096026) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416376969) (lf 15301640199) (lf 999903582692818992) (lf 12416376969)) (node (lf 17248559281) (lf 8855392004271011168284) (lf 17248559281) (lf 17248559281)) (node (lf 9224371956382669815962) (lf 8486403099391829803072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056429) (lf 5534653800828964536328) (lf 2056429) (lf 2056429))) (node (node (lf 1581215) (lf 116557292929082) (lf 1581215) (lf 1581215)) (node (lf 48933166948361) (lf 13422395464) (lf 48933166948361) (lf 48933166948361)) (node (lf 6913040483) (lf 9150620998433449492552) (lf 6913040483) (lf 6913040483)) (node (lf 3178789) (lf 972881982244192264) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 855765302456254476) (lf 1138821)) (node (lf 11476967587) (lf 954868679756480523) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 119860995244116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 125909316706469) (lf 1053965465221333068) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 42334217805837) (lf 3342687) (lf 999880487445512212) (lf 42334217805837)) (node (lf 792728653582860428) (lf 981902372551442443) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898621072) (lf 1026915279751970860) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175177963) (lf 1130500272620437512) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161240211) (lf 954848888546885643) (lf 828759099599880230) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 774704901707366428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987498056) (lf 9150611981338590085174) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056419) (lf 104465014104106) (lf 2056419) (lf 2056419))) (node (node (lf 85232590831888008332066826) (lf 900814492534374444) (lf 118759604551750) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 117659287601196) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690034775) (lf 9150566950839874437184) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227907) (lf 7231799291609604079624) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3473729) (lf 828753600296828940) (lf 872488965)) (node (lf 15369281669) (lf 109956263641099) (lf 15369281669) (lf 15369281669)) (node (lf 59928551710733) (lf 126458467762266) (lf 59928551710733) (lf 59928551710733)) (node (lf 130857387704486) (lf 8855401042256591503444) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 647185) (lf 3285391) (lf 972881983183716374) (lf 647185)) (node (lf 91882494649641645491191824) (lf 1026940568519524363) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569875) (lf 9150593961442522431532) (lf 14698569875) (lf 14698569875)) (node (lf 132507192090855) (lf 138001461116940) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1745045) (lf 1116978478555529244) (lf 936839987327451174) (lf 1745045)) (node (lf 1414163272303001642) (lf 1116978477548388380) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 16711885013) (lf 119852807847994) (lf 16711885013) (lf 16711885013)) (node (lf 974935) (lf 1130534360165761072) (lf 974935) (lf 974935))) (node (node (lf 10478164998020038606868) (lf 1116987274916986924) (lf 122058542137414) (lf 10478164998020038606868)) (node (lf 1026937276495052932) (lf 125356540198966) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8265145767599913156766) (lf 981894675969966152) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244301) (lf 7453223270889304653832) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 936849886958714892) (lf 11074183301)) (node (lf 58827831877675) (lf 116557561364556) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 131957099724906) (lf 7449731147) (lf 7449731147)) (node (lf 61030211084331) (lf 8486511197877514797142) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302663) (lf 3424633) (lf 8781415875692177211418) (lf 1302663)) (node (lf 1466515) (lf 1053965467436007520) (lf 1466515) (lf 1466515)) (node (lf 990909030104334484) (lf 7822284278442500816950) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7584194609) (lf 1130494776270176282) (lf 7584194609) (lf 7584194609))) (node (node (lf 14429905047) (lf 1138764) (lf 936853187506864170) (lf 14429905047)) (node (lf 12819284126) (lf 954848888547278876) (lf 12819284126) (lf 12819284126)) (node (lf 122610379350219) (lf 1053967664244621370) (lf 122610379350219) (lf 122610379350219)) (node (lf 141303956054201) (lf 138003609010270) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1302679) (lf 1026920779927552054) (lf 1071978764487606342) (lf 1302679)) (node (lf 4899528773) (lf 16643981370) (lf 4899528773) (lf 4899528773)) (node (lf 141302345490641) (lf 8265123239698251857992) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277079) (lf 7453277314084833198088) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188989885118226438) (lf 3424597) (lf 7453178241490100633620) (lf 1188989885118226438)) (node (lf 59926672416811) (lf 963886877550231636) (lf 59926672416811) (lf 59926672416811)) (node (lf 62128917192777) (lf 864785691555921964) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224444023324234498250) (lf 8634112174264247173210) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 11879456905) (lf 3441023) (lf 8781650062872800903194) (lf 11879456905)) (node (lf 1396180759362289686) (lf 1117021359777448042) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1108004270019068054) (lf 1035927976699068470) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153054011597390000) (lf 1130500274499485732) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1515669) (lf 15436144742) (lf 972874282441424944) (lf 1515669)) (node (lf 5033730115) (lf 8265123215508996046876) (lf 5033730115) (lf 5033730115)) (node (lf 6241869901) (lf 1008911876090331200) (lf 6241869901) (lf 6241869901)) (node (lf 1941725) (lf 7453115184498247565320) (lf 1941725) (lf 1941725))) (node (node (lf 1581213) (lf 117657073008698) (lf 1581213) (lf 1581213)) (node (lf 5436416009) (lf 123158724870216) (lf 5436416009) (lf 5436416009)) (node (lf 15504023779) (lf 963886874261880908) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 7453367386077380771848) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 909801896486158344) (lf 155653)) (node (lf 1581201) (lf 125353654517818) (lf 1581201) (lf 1581201)) (node (lf 118761216090308) (lf 136352864600136) (lf 118761216090308) (lf 118761216090308)) (node (lf 15504007363) (lf 1053958868151468108) (lf 15504007363) (lf 15504007363))) (node (node (lf 106507) (lf 3277145) (lf 7453277320681902964756) (lf 106507)) (node (lf 90673421238059478307651620) (lf 1008922874092453972) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178595529) (lf 9150449846254446313516) (lf 132505178595529) (lf 132505178595529)) (node (lf 1941613) (lf 9150666047623862812768) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 10470088732) (lf 7969759141945038684196) (lf 1204243)) (node (lf 105015777091751) (lf 109961632350236) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 8486457137089800208438) (lf 48934106603593) (lf 48934106603593)) (node (lf 974947) (lf 1130500274633703462) (lf 974947) (lf 974947))) (node (node (lf 1515657) (lf 16107233392) (lf 107764891713604) (lf 1515657)) (node (lf 97322144410151951708749891) (lf 8855446047466539712540) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6241820749) (lf 8265096213702441074752) (lf 6241820749) (lf 6241820749)) (node (lf 25636552798) (lf 7231790284410349322248) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 1204359) (lf 3522871) (lf 6125012663782550487052) (lf 1204359)) (node (lf 15235080355) (lf 981890281211904064) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173398212802) (lf 131955623329876) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1062975421309026468) (lf 1080989262411497548) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000834017453136196747268) (lf 3391845) (lf 7453250300183650320406) (lf 81000834017453136196747268)) (node (lf 3288719403) (lf 1026938371845161046) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 7896161321232462676012) (lf 5704933395) (lf 5704933395)) (node (lf 15906676909) (lf 1130517864806744072) (lf 15906676909) (lf 15906676909))) (node (node (lf 1243039678052057092) (lf 981870486713761803) (lf 101166210400294) (lf 1243039678052057092)) (node (lf 1515703) (lf 8412490002516081475612) (lf 1515703) (lf 1515703)) (node (lf 123709622509769) (lf 1008911876090232890) (lf 123709622509769) (lf 123709622509769)) (node (lf 1728691) (lf 1130525563669954602) (lf 1728691) (lf 1728691))) (node (node (lf 711654513434574986) (lf 963864887586111532) (lf 1071967774337515594) (lf 711654513434574986)) (node (lf 117111478853827) (lf 128654404042796) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376087639) (lf 8634103152771341254720) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 8191029983444245594120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 855777397084340236) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1008916276754251848) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114947140) (lf 126458870415456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8121016421) (lf 8634085149367948017748) (lf 8121016421) (lf 8121016421))) (node (node (lf 253959) (lf 3457393) (lf 7453223280784909303834) (lf 253959)) (node (lf 132504104607889) (lf 1053962168901124186) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762974726248130400632900) (lf 8634112148975479734316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1080995317913796814) (lf 1130500273425743892) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1237015) (lf 12214919222) (lf 8781559997477323096102) (lf 1237015)) (node (lf 4362575931) (lf 8412580074508629049372) (lf 4362575931) (lf 4362575931)) (node (lf 9150593986187843240136) (lf 131948912148538) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 16712130791) (lf 138002266783818) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361549) (lf 900819990360948790) (lf 999917877283504216) (lf 10537361549)) (node (lf 56630151012419) (lf 12885426234) (lf 56630151012419) (lf 56630151012419)) (node (lf 1843297) (lf 8043735289215570313288) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 747672309632122888) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3375437) (lf 972881982512627724) (lf 188423)) (node (lf 90068884532267570048622602) (lf 123151745384459) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 7379517379178834346028) (lf 14027448523) (lf 14027448523)) (node (lf 13355938164705535475754) (lf 8855464093750886432854) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1140957193) (lf 3219847) (lf 882806692369694746) (lf 1140957193)) (node (lf 12416491669) (lf 1035953267949748324) (lf 12416491669) (lf 12416491669)) (node (lf 48934106488855) (lf 900819986133090358) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107185) (lf 138001461231642) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237141) (lf 14362001419) (lf 1071950177185087530) (lf 1237141)) (node (lf 21475369008) (lf 1080949679992700956) (lf 21475369008) (lf 21475369008)) (node (lf 122610245066907) (lf 1080992560946430010) (lf 122610245066907) (lf 122610245066907)) (node (lf 140754200232120) (lf 138004682096710) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 14966579355) (lf 1116992772206690358) (lf 14966579355) (lf 14966579355)) (node (lf 5973286983) (lf 119859653066816) (lf 5973286983) (lf 5973286983)) (node (lf 15101305041) (lf 8634085142770878251080) (lf 15101305041) (lf 15101305041)) (node (lf 3277083) (lf 936849886690279432) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3375405) (lf 1071931485487415304) (lf 155659)) (node (lf 1008911880251736208) (lf 131948912001035) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 972891882211803272) (lf 15033172044) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1876069) (lf 1117010363385823308) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3473755) (lf 936849887495585812) (lf 1155211)) (node (lf 97318390292645) (lf 1053958868151468043) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178546321) (lf 8265042159511796252716) (lf 132505178546321) (lf 132505178546321)) (node (lf 7315742765) (lf 9150639029324633423974) (lf 7315742765) (lf 7315742765))) (node (node (lf 10134659219) (lf 819740903416971292) (lf 7453367401470543560740) (lf 10134659219)) (node (lf 105015642841239) (lf 119857237147676) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882121) (lf 8855401025763917086774) (lf 66526426882121) (lf 66526426882121)) (node (lf 811059) (lf 137999849930790) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 16644137080) (lf 118760007991384) (lf 1269787)) (node (lf 14161633475) (lf 9150611967044938924060) (lf 14161633475) (lf 14161633475)) (node (lf 14832853205) (lf 8043744292016778559552) (lf 14832853205) (lf 14832853205)) (node (lf 17248952545) (lf 7969660047360073564168) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335435) (lf 3473723) (lf 855768600991186956) (lf 1335435)) (node (lf 1315075282931302404) (lf 1026926277485690944) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1053962173196812426) (lf 125358687682646) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927719) (lf 1080992560946430028) (lf 7449927719) (lf 7449927719))) (node (node (lf 702640716170477700) (lf 3342697) (lf 909828289865531414) (lf 702640716170477700)) (node (lf 7449468971) (lf 1053959969877868630) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 9150548925446248644652) (lf 14698586323) (lf 14698586323)) (node (lf 7584211047) (lf 1130493675819008012) (lf 7584211047) (lf 7584211047))) (node (node (lf 117108525670547) (lf 1026906483658555403) (lf 999900283486847014) (lf 117108525670547)) (node (lf 16711622839) (lf 8412535038512355262492) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 954873077803057210) (lf 14564384969) (lf 14564384969)) (node (lf 958549) (lf 138001461411888) (lf 958549) (lf 958549))) (node (node (lf 981871590588432522) (lf 1008900883859898412) (lf 1071978769453793374) (lf 981871590588432522)) (node (lf 117111478853765) (lf 105565330604086) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025195735) (lf 8855473088855513284672) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178761) (lf 855768600722751496) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 8781415867995595816972) (lf 9463472261)) (node (lf 100066766635142) (lf 1035937874518523976) (lf 100066766635142) (lf 100066766635142)) (node (lf 1695823) (lf 126459138850916) (lf 1695823) (lf 1695823)) (node (lf 8121016393) (lf 9150611997831264501844) (lf 8121016393) (lf 8121016393))) (node (node (lf 81605370723245044590002182) (lf 3424627) (lf 6494019610548032061466) (lf 81605370723245044590002182)) (node (lf 1080969475564863632) (lf 1117012563684425818) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311307530437) (lf 9150666019036560490540) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 1130500273559961622) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044239291965446) (lf 12886007872) (lf 855780697632538666) (lf 10256777044239291965446)) (node (lf 4362575901) (lf 7896107269240841109532) (lf 4362575901) (lf 4362575901)) (node (lf 52232909840411) (lf 1117009263874179130) (lf 52232909840411) (lf 52232909840411)) (node (lf 16577781943) (lf 138004682702958) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345229) (lf 963870384875814966) (lf 972885277557702724) (lf 14832345229)) (node (lf 98531217785703672605851654) (lf 14362001466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401457348696) (lf 8634031099575349706824) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178773) (lf 8781397851398063046664) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1237127) (lf 3457359) (lf 7969876222341210996748) (lf 1237127)) (node (lf 128654404575370) (lf 126453166161996) (lf 128654404575370) (lf 128654404575370)) (node (lf 16040714443) (lf 864785690750566444) (lf 16040714443) (lf 16040714443)) (node (lf 131407546245347) (lf 8412724223781565628506) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 5435957257) (lf 3441021) (lf 999900282681540634) (lf 5435957257)) (node (lf 11946721428) (lf 1080989264223535204) (lf 11946721428) (lf 11946721428)) (node (lf 135804653084887) (lf 8265042165009354391606) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507057660081) (lf 1130514567479771162) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237129) (lf 15033491552) (lf 936849889374634032) (lf 1237129)) (node (lf 12953575601) (lf 8265096193911231774748) (lf 12953575601) (lf 12953575601)) (node (lf 9224371956933029675162) (lf 8043681241621995257920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 761917) (lf 1130534361910591562) (lf 761917) (lf 761917))) (node (node (lf 1302685) (lf 109955995090955) (lf 1302685) (lf 1302685)) (node (lf 5436416069) (lf 128655746220096) (lf 5436416069) (lf 5436416069)) (node (lf 17248821457) (lf 8634103157169387765832) (lf 17248821457) (lf 17248821457)) (node (lf 3473693) (lf 104462732017672) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548899) (lf 3522861) (lf 8191327221019652587528) (lf 548899)) (node (lf 2886000675) (lf 900825487650652224) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 16107044940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693605) (lf 1117012562409111628) (lf 7315693605) (lf 7315693605))) (node (node (lf 1155085) (lf 3244383) (lf 909808493555925012) (lf 1155085)) (node (lf 97318390243469) (lf 1117009264881107028) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360086160) (lf 954857684640301100) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7315693645) (lf 1130480481410842632) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 864776899690758172) (lf 765703200816054310) (lf 10403111059)) (node (lf 135801968320663) (lf 128653330300956) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769417) (lf 9150593966940080570422) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023651) (lf 1130525563401519142) (lf 2023651) (lf 2023651))) (node (node (lf 50031738724379) (lf 94567328596012) (lf 936856486981271620) (lf 50031738724379)) (node (lf 46734412128323) (lf 109962706092076) (lf 46734412128323) (lf 46734412128323)) (node (lf 14832803997) (lf 8265123235300205346880) (lf 14832803997) (lf 14832803997)) (node (lf 3162371) (lf 6493929528659879837704) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3375425) (lf 8781343810401557757964) (lf 1597603)) (node (lf 11611185285) (lf 1080969471201902603) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 136353804124246) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526567) (lf 8265105231896812109908) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 139275) (lf 3506539) (lf 104463671541782) (lf 139275)) (node (lf 11215908654132681342992) (lf 1117010364661170262) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134467) (lf 8412724198492798189612) (lf 14430134467) (lf 14430134467)) (node (lf 7449927759) (lf 1130500272888872972) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295474325) (lf 1053928084040663068) (lf 972881984257458214) (lf 14295474325)) (node (lf 16711688377) (lf 981870486714007580) (lf 16711688377) (lf 16711688377)) (node (lf 15101272277) (lf 1026930672914726970) (lf 15101272277) (lf 15101272277)) (node (lf 8121147479) (lf 1130517867491098672) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025421) (lf 1053936877918584843) (lf 111063425695814) (lf 33537051025421)) (node (lf 954873085387358340) (lf 117659958689846) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 122610245099727) (lf 9150666030031676768320) (lf 122610245099727) (lf 122610245099727)) (node (lf 3326217) (lf 7969687068957837836296) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 104465953816588) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1117002667811340360) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 128658296356966) (lf 7449747535) (lf 7449747535)) (node (lf 8121098313) (lf 8634058128869695373398) (lf 8121098313) (lf 8121098313))) (node (node (lf 1695889) (lf 3252619) (lf 7674611231267590848538) (lf 1695889)) (node (lf 3691405331) (lf 1035951068658057312) (lf 3691405331) (lf 3691405331)) (node (lf 990910679573217476) (lf 1080963973643714614) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 7584210993) (lf 1130514567211335702) (lf 7584210993) (lf 7584210993))) (node (node (lf 14429642899) (lf 13422911560) (lf 909828291207708714) (lf 14429642899)) (node (lf 12886466742) (lf 8486403079600620503068) (lf 12886466742) (lf 12886466742)) (node (lf 12765570287955624935450) (lf 1026943867054456890) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 8121147481) (lf 138002266832970) (lf 8121147481) (lf 8121147481))) (node (node (lf 6375596059) (lf 1008906378532012043) (lf 1071967769371164742) (lf 6375596059)) (node (lf 1646665) (lf 15435874362) (lf 1646665) (lf 1646665)) (node (lf 15101321437) (lf 8412679177889687191624) (lf 15101321437) (lf 15101321437)) (node (lf 3162391) (lf 7453250292487068925960) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9740205138888510980100) (lf 3342673) (lf 8781587004781436207116) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 131950724382796) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1026915279751823404) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407411962027) (lf 8634103167064992415834) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456909) (lf 3359103) (lf 7674755346455666966554) (lf 11879456909)) (node (lf 65424633159703) (lf 1117019160754192486) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568621101266) (lf 8855337975369133785142) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1085498367919390896) (lf 1130525562596212762) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563860617) (lf 15301927012) (lf 1071961176730878000) (lf 14563860617)) (node (lf 1153027620231119024) (lf 9150539909450900865052) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810525) (lf 9150485886046581620800) (lf 1810525) (lf 1810525)) (node (lf 2056413) (lf 855760904141242376) (lf 2056413) (lf 2056413))) (node (node (lf 1843359) (lf 116553870163979) (lf 1843359) (lf 1843359)) (node (lf 4899512329) (lf 116561655005256) (lf 4899512329) (lf 4899512329)) (node (lf 7181475939) (lf 8855491107652069310536) (lf 7181475939) (lf 7181475939)) (node (lf 3227941) (lf 999903580008464392) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 7453151215494289850380) (lf 1204357)) (node (lf 12013838499) (lf 954868683447631936) (lf 12013838499) (lf 12013838499)) (node (lf 120410416439491) (lf 123159530176596) (lf 120410416439491) (lf 120410416439491)) (node (lf 130307497435301) (lf 1080987063388209228) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 7969903248337021779988) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 981902375839809622) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1035922479140929580) (lf 1728595) (lf 1728595)) (node (lf 15906726117) (lf 138001058430984) (lf 15906726117) (lf 15906726117))) (node (node (lf 7748434236364146507923) (lf 954848892238331932) (lf 792724798580326438) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 7084324429206577840156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 9150620988537844842550) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056403) (lf 138001461362730) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897410068490) (lf 94563100622859) (lf 122058139484230) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 119858310889516) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338139) (lf 8412724209487914467392) (lf 6510338139) (lf 6510338139)) (node (lf 3252619) (lf 675614715594063880) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 855775198061051916) (lf 1409359877)) (node (lf 1026915284114751620) (lf 109960491532360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 128657491050586) (lf 44535388872717) (lf 44535388872717)) (node (lf 135255434215590) (lf 9150548947436481200212) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 90119) (lf 3309935) (lf 999903580947988502) (lf 90119)) (node (lf 11216124835161333678096) (lf 1026940571136852058) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8043744303020015894674) (lf 8486529189186280128556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192090831) (lf 137998105100300) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10537312389) (lf 1116978478823964700) (lf 972868784883286054) (lf 10537312389)) (node (lf 1414163272303001626) (lf 7379562406379015110684) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 136904298930377) (lf 123151745384506) (lf 136904298930377) (lf 136904298930377)) (node (lf 974903) (lf 12752191605) (lf 974903) (lf 974903))) (node (node (lf 10478164998020038606860) (lf 100059450884107) (lf 130854635290694) (lf 10478164998020038606860)) (node (lf 1026937276696404100) (lf 126456051843126) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1008928926708973726) (lf 1008916274136842312) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293453) (lf 6272640657369000624136) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 972878683977744396) (lf 13221666949)) (node (lf 58827831894059) (lf 117653516156939) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 136355146301546) (lf 6375989319) (lf 6375989319)) (node (lf 59930565173291) (lf 8634085150467459645526) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1695879) (lf 3449251) (lf 7453277323980437848090) (lf 1695879)) (node (lf 12282388643) (lf 1080987063388209163) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573102740) (lf 7896071254737473241142) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 62129722499121) (lf 765696606900404250) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118208171532435) (lf 14228185172) (lf 972881984525893674) (lf 118208171532435)) (node (lf 1581121) (lf 981870486714155036) (lf 1581121) (lf 1581121)) (node (lf 122610379350171) (lf 1080989262411497530) (lf 122610379350171) (lf 122610379350171)) (node (lf 140754200477912) (lf 138004682752110) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1564831) (lf 1035927979182309430) (lf 8781650089261079969866) (lf 1564831)) (node (lf 40136939708425) (lf 109964048269376) (lf 40136939708425) (lf 40136939708425)) (node (lf 15101321425) (lf 8412697192288196706376) (lf 15101321425) (lf 15101321425)) (node (lf 3293463) (lf 104465953783816) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13490004101) (lf 3473749) (lf 7453223277486374420500) (lf 13490004101)) (node (lf 24741897609229) (lf 963886877818667092) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 7822284272944942678060) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224444023324234498218) (lf 8855473103149164445786) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14026940553) (lf 3473791) (lf 828753601907441700) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 94568469331996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568621101206) (lf 1116992771199696950) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 974965) (lf 138001461313572) (lf 974965) (lf 974965))) (node (node (lf 1777813) (lf 15435874315) (lf 7969930285327948841008) (lf 1777813)) (node (lf 5033746499) (lf 8412697168098940895260) (lf 5033746499) (lf 5033746499)) (node (lf 6241869853) (lf 1035933474257207360) (lf 6241869853) (lf 6241869853)) (node (lf 140754267504860) (lf 7969624018563054534664) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1843357) (lf 119852807700491) (lf 1843357) (lf 1843357)) (node (lf 5973286921) (lf 125357748158536) (lf 5973286921) (lf 5973286921)) (node (lf 15772459235) (lf 981901273039798348) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 7674728314962298044424) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 936823494653034504) (lf 286725)) (node (lf 1843345) (lf 126453166161978) (lf 1843345) (lf 1843345)) (node (lf 114362699776136) (lf 14227767372) (lf 114362699776136) (lf 114362699776136)) (node (lf 15504007331) (lf 1080980466318344268) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 3359067) (lf 104465953882132) (lf 221195)) (node (lf 90673421238059478307651596) (lf 1026937269984591883) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132506252353743) (lf 900814488574951468) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194667) (lf 8855491123045232099428) (lf 7584194667) (lf 7584194667))) (node (node (lf 1543675923) (lf 10469212171) (lf 7969786163542802956324) (lf 1543675923)) (node (lf 105015777091735) (lf 10469605404) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 9150539923744552026166) (lf 66526426882133) (lf 66526426882133)) (node (lf 974931) (lf 101166210785318) (lf 974931) (lf 974931))) (node (node (lf 1777801) (lf 16107266160) (lf 12752191558) (lf 1777801)) (node (lf 13624713411) (lf 9150593952646429409308) (lf 13624713411) (lf 13624713411)) (node (lf 6241820701) (lf 8412670166292385923136) (lf 6241820701) (lf 6241820701)) (node (lf 17249018097) (lf 666607516339306504) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335431) (lf 3359035) (lf 6272586616372495335436) (lf 1335431)) (node (lf 12013887651) (lf 1008911876090232843) (lf 12013887651) (lf 12013887651)) (node (lf 981897982089117834) (lf 136353669906516) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 129757741613220) (lf 1117018059967332428) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 95118293082253) (lf 3424613) (lf 855780696290361366) (lf 95118293082253)) (node (lf 3288719399) (lf 1026938372113596502) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 8265096202707324796972) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 1130522262853320712) (lf 1957999) (lf 1957999))) (node (node (lf 1220755) (lf 981870490002604060) (lf 909828290939273254) (lf 1220755)) (node (lf 16711622839) (lf 8633850931400998748188) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 1026926274868150330) (lf 136904298930391) (lf 136904298930391)) (node (lf 1126035161941164210) (lf 1130534359763107882) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 8043492070650799079562) (lf 981879282806915083) (lf 972891881070067792) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 131952938975276) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376087631) (lf 8855464081656258527296) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 8781325793804024987656) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 765688907164893196) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 1008916274136809483) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 100344827939109294114947084) (lf 128657893703776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 6913040457) (lf 8855446078252865290324) (lf 6913040457) (lf 6913040457))) (node (node (lf 385055) (lf 3482023) (lf 828753601236353050) (lf 385055)) (node (lf 105564995944592) (lf 1080983764853276683) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974726248130400632852) (lf 9150620983040286703660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131957436268750) (lf 138001461182484) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 10256632915856606773254) (lf 12214951990) (lf 8191327237512327004198) (lf 10256632915856606773254)) (node (lf 4094124077) (lf 9150449837458353291292) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 136347495530554) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 138002669437008) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832345243) (lf 100060658843659) (lf 1071975471321563224) (lf 14832345243)) (node (lf 56630687883331) (lf 13422362682) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690051161) (lf 8265096218100487585864) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260687) (lf 7453232278088559411208) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3391821) (lf 999903580276899852) (lf 319495)) (node (lf 90068884532267569981440010) (lf 123154631229516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 8412535047308448284716) (lf 14966989007) (lf 14966989007)) (node (lf 13355938164705535279146) (lf 9150621006130030886998) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 3288473613) (lf 3375485) (lf 909828290133966874) (lf 3288473613)) (node (lf 12349489316) (lf 1053967664244621323) (lf 12349489316) (lf 12349489316)) (node (lf 52232641470487) (lf 7822320307239519846454) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303419363537) (lf 1130511268944838682) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10134659209) (lf 14362435670) (lf 7674755355251759988778) (lf 10134659209)) (node (lf 175926223011888) (lf 1116978477548535836) (lf 175926223011888) (lf 175926223011888)) (node (lf 122610245001371) (lf 900825483691229248) (lf 122610245001371) (lf 122610245001371)) (node (lf 2056427) (lf 1130517869235929162) (lf 2056427) (lf 2056427))) (node (node (lf 12819095703) (lf 105557411708939) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 123158187999296) (lf 48933166964745) (lf 48933166964745)) (node (lf 141302345441489) (lf 8855446071655795523656) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293467) (lf 972878683709308936) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286731) (lf 3391789) (lf 7969903241739952013320) (lf 286731)) (node (lf 1335331) (lf 131950724382778) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 15301640268) (lf 1663051) (lf 1663051)) (node (lf 7315693667) (lf 1008926169741606988) (lf 7315693667) (lf 7315693667))) (node (node (lf 1269899) (lf 3490139) (lf 972878684514615316) (lf 1269899)) (node (lf 97318390292621) (lf 1053958870366240852) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 8633977040986658373676) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194661) (lf 9150666050922397696102) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 85765799510027) (lf 909817289648947236) (lf 10403094675)) (node (lf 100617327796375) (lf 123155772080156) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 9150548930943806783542) (lf 53332287332425) (lf 53332287332425)) (node (lf 679987) (lf 1130514568285077542) (lf 679987) (lf 679987))) (node (node (lf 32437673631771) (lf 819749693805658123) (lf 122058542874718) (lf 32437673631771)) (node (lf 15235375299) (lf 100067101294636) (lf 15235375299) (lf 15235375299)) (node (lf 14832853149) (lf 8265105220901695832128) (lf 14832853149) (lf 14832853149)) (node (lf 17248952513) (lf 8191020976244990836744) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3506491) (lf 7453178237092054122508) (lf 1597579)) (node (lf 11611185315) (lf 1035933476740448320) (lf 11611185315) (lf 11611185315)) (node (lf 8634058124478159274122) (lf 126458199326806) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 6912794663) (lf 1117021358502264908) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 3359083) (lf 936849887629803542) (lf 774698310208405636)) (node (lf 7449468967) (lf 1080981567373705302) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 8412697176895033917484) (lf 14295916739) (lf 14295916739)) (node (lf 7584210991) (lf 1130494775330652172) (lf 7584210991) (lf 7584210991))) (node (node (lf 14295408787) (lf 1026906486276390940) (lf 1071957877524906022) (lf 14295408787)) (node (lf 1581241) (lf 864776894657544220) (lf 1581241) (lf 1581241)) (node (lf 16711885015) (lf 963880277192015930) (lf 16711885015) (lf 16711885015)) (node (lf 2023543) (lf 138000521019440) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1026915279751708683) (lf 107764890779716) (lf 1286173)) (node (lf 125907571875973) (lf 109963377180726) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025195727) (lf 9150620994035402981440) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211529) (lf 7231817306008113594376) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 855780695619272716) (lf 10000343173)) (node (lf 126455045701766) (lf 1035937874786959432) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 128658162139236) (lf 5436465227) (lf 5436465227)) (node (lf 8121098341) (lf 9150639019429028773972) (lf 8121098341) (lf 8121098341))) (node (node (lf 1187979) (lf 3473779) (lf 828755800259641370) (lf 1187979)) (node (lf 131954281685136) (lf 1026943869403299936) (lf 131954281685136) (lf 131954281685136)) (node (lf 121510599237829) (lf 864791188308705334) (lf 121510599237829) (lf 121510599237829)) (node (lf 7584211053) (lf 138001058545686) (lf 7584211053) (lf 7584211053))) (node (node (lf 84023517546408279781031942) (lf 12885426187) (lf 7453277332776530870314) (lf 84023517546408279781031942)) (node (lf 4094009373) (lf 8043681221830785957916) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 981902372551442490) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577650871) (lf 138001864179780) (lf 16577650871) (lf 16577650871))) (node (node (lf 990878240020267148) (lf 963870385144250422) (lf 7969903274725300846660) (lf 990878240020267148)) (node (lf 98531217821732469624815622) (lf 14630469690) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457348688) (lf 9150539933640156676168) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195157) (lf 855777396815904776) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 3178833) (lf 909804095509413900) (lf 1368199)) (node (lf 1053936882281627786) (lf 128649974611979) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040845519) (lf 900814488306401324) (lf 16040845519) (lf 16040845519)) (node (lf 131407546245323) (lf 8855446081551400173658) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5436219409) (lf 3473789) (lf 909831588668850202) (lf 5436219409)) (node (lf 12349374612) (lf 1117018061242564708) (lf 12349374612) (lf 12349374612)) (node (lf 122610110881943) (lf 8412616117599299239990) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419117745) (lf 936833392740794394) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1515671) (lf 15033171979) (lf 909831590145245232) (lf 1515671)) (node (lf 17248559295) (lf 8412670146501176623132) (lf 17248559295) (lf 17248559295)) (node (lf 9224371956933029609626) (lf 8265042170506912530496) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711431637323710524) (lf 1130525566220091472) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12953313437) (lf 5100748811) (lf 12953313437) (lf 12953313437)) (node (lf 44535120437257) (lf 131954281152576) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397716005191888) (lf 9150611991234194735176) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490077) (lf 909831587460890632) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 8781650052977196253192) (lf 77978150488493595035746308)) (node (lf 3422904355) (lf 105558217064459) (lf 3422904355) (lf 3422904355)) (node (lf 99740291179273090748661770) (lf 16643981388) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6778560549) (lf 1026943867054456908) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559941) (lf 3277151) (lf 936830091722801172) (lf 15944059559941)) (node (lf 130304007577741) (lf 1117009265149542484) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670224) (lf 981879282807177260) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7315693613) (lf 1130485978969063432) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 85771235721244) (lf 7453250308979743342630) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 131951865233436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565960) (lf 8486529194683838267446) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023635) (lf 1130500274902138922) (lf 2023635) (lf 2023635))) (node (node (lf 32437673615379) (lf 864785690750451723) (lf 972885284000301124) (lf 32437673615379)) (node (lf 46734412161093) (lf 11543347244) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008927827197329564) (lf 8412697187890150195264) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3187075) (lf 828744803935240200) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7969732107153134878732) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 1080969473014235200) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 123159932829786) (lf 42336231399437) (lf 42336231399437)) (node (lf 135255904018658) (lf 8412679184486756958292) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 253969) (lf 3539307) (lf 909831588400414742) (lf 253969)) (node (lf 11216124835161333678124) (lf 1008926169741606923) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 8634085127377715462188) (lf 14430134419) (lf 14430134419)) (node (lf 7449927727) (lf 138001058463756) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220741) (lf 1080949681536499740) (lf 999903582021730342) (lf 1220741)) (node (lf 33539064422427) (lf 1008892084880883740) (lf 33539064422427) (lf 33539064422427)) (node (lf 136903762026697) (lf 1080973869248479290) (lf 136903762026697) (lf 136903762026697)) (node (lf 8121147447) (lf 1130522265537675312) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537050976269) (lf 1053936880133685292) (lf 114361960628294) (lf 33537050976269)) (node (lf 1026930679425286276) (lf 119858981978166) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 122610245099679) (lf 954873077803089992) (lf 122610245099679) (lf 122610245099679)) (node (lf 3178765) (lf 8781343808202534502408) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 882806691430170636) (lf 11074117765)) (node (lf 1400875) (lf 1117002668079775816) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 131956831289446) (lf 5302214727) (lf 5302214727)) (node (lf 1621361844068057160) (lf 9150566962934502342742) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 1302667) (lf 3375481) (lf 7969759136447480545306) (lf 1302667)) (node (lf 1499315) (lf 1035951068926492768) (lf 1499315) (lf 1499315)) (node (lf 990910679573217428) (lf 7379562420672666271798) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856716849) (lf 1130517865746268182) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282224791) (lf 1105996) (lf 936849888971980842) (lf 12282224791)) (node (lf 12886466718) (lf 8855337961075482624028) (lf 12886466718) (lf 12886466718)) (node (lf 12765561280206010400794) (lf 1117015860944044090) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1693419988264583256) (lf 138002669486160) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 6375596055) (lf 1008906381418037302) (lf 972891874627551302) (lf 6375596055)) (node (lf 44535120453701) (lf 15704342586) (lf 44535120453701) (lf 44535120453701)) (node (lf 123710025179345) (lf 8634040106774604464200) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211543) (lf 8191120055436793167880) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9740205138888510980100) (lf 3375445) (lf 8781623033578455236620) (lf 9740205138888510980100)) (node (lf 33538393350187) (lf 136348502523980) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843418185) (lf 1116987273641410604) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407411765419) (lf 8855464095949909688410) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940557) (lf 3383707) (lf 8191291202118238208026) (lf 14026940557)) (node (lf 1396146124410372118) (lf 1080992560946429963) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 999917878962176150) (lf 9150485880549023481910) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9445818464107209818288) (lf 1130534358689366042) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14564139159) (lf 15301640203) (lf 909823886718713904) (lf 14564139159)) (node (lf 1597507) (lf 8412679153700431380508) (lf 1597507) (lf 1597507)) (node (lf 6510321755) (lf 954868679756578880) (lf 6510321755) (lf 6510321755)) (node (lf 2105581) (lf 7231754255613330292744) (lf 2105581) (lf 2105581))) (node (node (lf 15101075615) (lf 116557561364538) (lf 15101075615) (lf 15101075615)) (node (lf 5973352521) (lf 117661166649416) (lf 5973352521) (lf 5973352521)) (node (lf 7181492323) (lf 9150639012831959007304) (lf 7181492323) (lf 7181492323)) (node (lf 3162407) (lf 1071961174046523400) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 828744804203675660) (lf 1335429)) (node (lf 15235063971) (lf 963875879145439243) (lf 15235063971) (lf 15235063971)) (node (lf 129206509461699) (lf 125358553464916) (lf 129206509461699) (lf 129206509461699)) (node (lf 129757741859012) (lf 1117015860944044108) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 828747003898052630) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 1008923973335646294) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 1053936877918847020) (lf 5839167571) (lf 5839167571)) (node (lf 15906726061) (lf 138001461084168) (lf 15906726061) (lf 15906726061))) (node (node (lf 1220629) (lf 963856091224653852) (lf 7453277330577507614758) (lf 1220629)) (node (lf 9076653869361651826838) (lf 7379472334386467536924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764553) (lf 8855491097756464660534) (lf 119311441764553) (lf 119311441764553)) (node (lf 2056371) (lf 138000118366250) (lf 2056371) (lf 2056371))) (node (node (lf 120407194837147) (lf 94567328743468) (lf 130854232637510) (lf 120407194837147)) (node (lf 97926090784102505085681668) (lf 123156845821996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338135) (lf 8634085138372831739968) (lf 6510338135) (lf 6510338135)) (node (lf 3260675) (lf 7453160220494521352200) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 747674508655378444) (lf 2483101701)) (node (lf 1368103) (lf 954873077803057163) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 131956025983066) (lf 51132727140365) (lf 51132727140365)) (node (lf 135255904018598) (lf 8265123246295321624660) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 253963) (lf 3342703) (lf 7969876227838769135638) (lf 253963)) (node (lf 11216124835161333661712) (lf 1035947770123173978) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1744981) (lf 8634103141776224976940) (lf 1744981) (lf 1744981)) (node (lf 132507192058063) (lf 1130514566540247052) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108525670533) (lf 11543085063) (lf 999890383050162214) (lf 117108525670533)) (node (lf 1414163272302936090) (lf 7822284264148849655836) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 15101272265) (lf 125351037075514) (lf 15101272265) (lf 15101272265)) (node (lf 7986798679) (lf 16845881528) (lf 7986798679) (lf 7986798679))) (node (node (lf 85837127663780156267462668) (lf 864791188308672523) (lf 936859785918808138) (lf 85837127663780156267462668)) (node (lf 43435608825923) (lf 128655075131446) (lf 43435608825923) (lf 43435608825923)) (node (lf 1008928926708908190) (lf 1053952271081635912) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326221) (lf 828753600028393480) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221798021) (lf 3260747) (lf 104463000453132) (lf 13221798021)) (node (lf 58827831861283) (lf 117657073008716) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 136355548954736) (lf 7449731143) (lf 7449731143)) (node (lf 61030076801067) (lf 8855446079352376918102) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695903) (lf 3506553) (lf 7674638252865355120666) (lf 1695903)) (node (lf 12282388627) (lf 1080987065200279648) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 8265006136212335362102) (lf 1761367) (lf 1761367)) (node (lf 7583965233) (lf 1130496975293464602) (lf 7583965233) (lf 7583965233))) (node (node (lf 118209782145171) (lf 14227767307) (lf 999903582290165802) (lf 118209782145171)) (node (lf 175926223011888) (lf 1008892084881031196) (lf 175926223011888) (lf 175926223011888)) (node (lf 121510733439179) (lf 1117018059967332410) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754200477880) (lf 138002265882694) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1826975) (lf 1053942377691824182) (lf 8191327260602071187536) (lf 1826975)) (node (lf 48933703852103) (lf 12885524544) (lf 48933703852103) (lf 48933703852103)) (node (lf 17248821471) (lf 9150566955237920948296) (lf 17248821471) (lf 17248821471)) (node (lf 3326231) (lf 882806691161735176) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13490069641) (lf 3490133) (lf 828753600833699860) (lf 13490069641)) (node (lf 59926403964941) (lf 981901273039798283) (lf 59926403964941) (lf 59926403964941)) (node (lf 101553901283135817486237712) (lf 8265006130714777223212) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9224444023324234301610) (lf 8855491117547673960538) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1450129) (lf 3506559) (lf 7453232293481722200100) (lf 1450129)) (node (lf 1396180759362191382) (lf 100066027552796) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1108007568553951382) (lf 7896161326730020814902) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958563) (lf 137999715713060) (lf 958563) (lf 958563))) (node (node (lf 12416360585) (lf 15436177510) (lf 8191291214212866113584) (lf 12416360585)) (node (lf 5570617411) (lf 8855419025868775440412) (lf 5570617411) (lf 5570617411)) (node (lf 6510321749) (lf 1053947873035124800) (lf 6510321749) (lf 6510321749)) (node (lf 7986864223) (lf 5534689829625983565832) (lf 7986864223) (lf 7986864223))) (node (node (lf 12953297041) (lf 119856096297018) (lf 12953297041) (lf 12953297041)) (node (lf 119311039013061) (lf 126457259802696) (lf 119311039013061) (lf 119311039013061)) (node (lf 15369789635) (lf 1008922871206674508) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 7969876220142187741192) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p37288 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c443b7920b11914cf63e08803019a0664133533ba66e1e1299cc72925124cde3b7920b11e94cd602b80aaa667022403382152632098c3fc933191ca2012980d3010ff54cbe0339318a65b0164057532b8ece1aac6b05329809a013c0e7531788ca4c5a981c45b08be3d7a3d2c857019a1e943e547a38fee1ffc3cb87a30f5a215498153278f3a4c963e280cc9d4b3a94154876925fa3b7c78f8f231d32117c36b8e7d1ac60664991c0cd0f821f143cb879d0f5a2144981d30300ed4c8606683cd0f8a4c7e46a8850848f079c955835706b60d7417882bd102e1e5c3e087f7019a091c98f531d81120aa43b48767263a115436b8e8b1cfa358c12d82b9102e1e5c3e087f7019a4c6498fc1991db54c763b48f111ec24c6422f87ff0f4621541e683d106fa137c7b3846b0b854c6e9598f4aa63308541225317811a1da43b3842aa62b0df427483d2a62700c4138531180ce1d9c12192ad041e09c478b52ef8cc20df42a6841aa557023c9554ed3811209e40738ed285774bbc96c92bf25920aec78c4eb7820a042c3fe8ede85774c347a692ef25924b640ee835706b60bc418882bb1d6d32c662d825b17b1207640e80cc85773b3c037931103a6042c03280e704f20d741568089262632c4070844d019a1f043e287970f3a205c3ec82bb029e1b5c7a384671e9613a47a04cb18ee61dc43b480d50202082c37b8f470b7e1b5c7a58cb10b3a32e2989c767012626dc3308f44a6231c7c77192cf03860ba2987c8e510314c369648f28a617024c984c46501c136c646a87d89b5b1d9c6d886b11b594c1e3ec930191aa1f12977d30125dd20763e482bb0f462072764d3051dea075c764530583a6075476c530380120f32980c21900de1c6c3898637049d4bfe3308c3c9da70aa4954806500d23b4a97ec08701123b7a752c0ef01d63a92950c08d03964a8297ac8e30fa94bbe977806f0e3e4bd412652fb80e60334951d2a30f594be6274814ea5ef01bc182824c8fcb22ec3f252ef8e3e4bbc97ac30505cd4bce12d86b117a94bc63b38ba50d622e8a977c01f0ee60234976829d253602ba976c767044209c2975c62907a54ba61b4830506a94b9e178835d25bd4b961538067019a4aa43e2835d0f3a0d543fd82f104854b0e96187f6a5c7074c0a352e1838a4b3a96fc2b52492090a96ec8e30fed4b6e47287e2a5b31dcc3b3829f05464b5e048821b04e14b56471884ca5a723943e152d183ba0db41ab52cf8ed24b3604781a8a53b1c7c389806d00de0c7494e52cb81a60b1a964c1dd258f0dac1ab47fd83c64a5a3edc7db11761ff2962c7d52587238c3d652c191ca1f3a7a6d2c1065e3d32960c355064a3d3295fc767257b024413652bb8f461ffa95cc8f9256f23ac45852b58ffe03343d187c8a5571da495552b3860e0dac1aa52b18f761e743e88120a55f023c95540c5818e0314956c21504854aae08a81aca5530ad4953c0cd254b205c951c8e30f814a8602a80aaa53f11747b2529d81b60d6a94dc0d306b54a66037821904992316193875e8f4f1e9c462521980a6486294bc769252b023c0d652938ece1b2c412c0df06ad1ea63d48824a52314843b0422584460894393528f906a0d8a946c15b06394a2e0ca81baa5131cc43c2525fa4be209a943c101041949ae16b82e88b9f1dbc2e7926b11d14a163a483270ec14a0e41e8362a5031e1c3ae527f82b613ea93ed239006d1eae3d58834a4f7086c02b823ca4f31cf43c252778956499a93ac36305f649ce41a881f91ee207a938c33305d149be2e5926d90f249ae475889ca4d312ac29192678b2a04d426b5265865e04ec17447578e521d5a931c7470a5e1e2c1988760919b2334388487b91ba21ea930c88f114620ba443c8f7110d497e47b88d6a4bb03fc163525b858a038292cc5330f121d72460c8f511ee230292bc5cb0937236c46e889e8923124406a849aa4ab187c3bd84d4a4a71cf417c52518e5a141424f84c4a49f007401983b4a497492c80983e1201149363c48764a4970fdc1f29006a4931fdc923c8e3102d491606980d50b7d00060048005000211441ef84e507960524921c853248322ec3ed523f83be16fa91ec0d901ba00da91dc76f114e23744765239843a087c39352378e8e16e291ac6f1246711bc07052318e2a1c8427c522f88ce48b60ef85baa4571e2c3b252298e8a1d8a913c38907160b8c393522581a2036c10652238a7a1d92910c4670931487e03580fb0101487642688e310dd486e093822f006d13f627e871709ed17b62f685e50ef9484e2ed85d30ef916f60498387242516e62de80df0b71486603580fd0802020290bc1df0bba485623385bea427119421352118ede0d8447488eb106d483e11d8233006d48362bd84130d1615443b78887241723dc4735209844209aa903c68b0826199a452c8eb1149481614292038ede204c46388eea40315ec2098556891715dc2a944838906122c07051ff8f0647f646b91fb91ee23d28fcc789065a47de2a087609c8f1c8438b824d0c7938ee71d8e470a0e397a71dc50b0a2238ea8fac7290e6e1d5a8f9c4af096200da8f8d1f10d1a316a8f8c237174d47be16991ed868a0cea8e4d1c9237618cc89b51eb8d22160422251e9a3d2142c2868d6ea3d335ac28a8d8ea3cf364c6d085091ae9479615986930509478e23b847b1c3d) (ReplayFast.packedGroup 6 0x37c3b386cb0c52074403183e9260607740ed8ed102161dfa981c1df03ba3d6a3d2d2e91e951e869a8887284ab00e40ec81d101be018c3b382551dc23cb40f381eb05763b3479c86cb021618a479783e908ba1dfe274814924860f421c0c3e907010e0e9a48f5e8703018c991425583be095401c80df0ece1b2c31481d9275a4bf40e8806303b607747688d991ea23d6c1f484e908ba1e941e8425583b200e49d692fd03a2018c15d8d9903be3b947498f5d1e3a3d6c0ed93031da2033408587c304aa2394330854d0fc6201442d819d0336106420d8339066e16243bf801507060e043d08262a607118422f81df1ec51e8613d88c884ab07443d080cd0f8a2354428825505e23d4495ac4e9269d4a969818f6508ae3db2923cf5b03d23b42769c7c1019936ae98b8f549b334ee478e47dd8fba03323f3d2fd1dbe085417947dda54a0af23d0c45d1ea10bd67ae82af1e1500e60ed803885e74ad4122403980724d147684039a7924f140a281df278e00e479f82f305ea3d7406f835f8ece1b2c38d87130c790bd60ec8ee5010e491c0e880630ed21d9c157846105ea3cb41af82450ffe22643e48855019a1e840728f551d7615349d993b71b310d7e3198f5085eb0abc03180eb019a1f043e288e311aa205c3fd82bd048a1b3435486291b550bce0ec8ee5010e491c0e880d301ae018c3b381ef06e23cb407582a705e63d7423092a904e609b478e8ed304ea3aec99a8efc85e70a9c06f87670d961b1c31486cd048a492415e4039828a07640ef8039268a3b9201cc145278e4f1406f80d70ed21c7c389876727920c8401c82a705560abc7968f1d1eba09c49d986c7006a3aec375842f1eae3d5421a854d181500e63ee82f505e6491c085806306be09143ff889910aa1e847aa84590a9a00e23d0c0df01ae1da43b3842f1ea20ddc274845d07a50d7e06f87670c521b2c3168f5c80733a4c04381d100c61f243d087e7019a066c07581af069a00e41af8017106e0e041c188cb91d6232c38847dda48e074403193cb0fba090a9e5c0df01ae1da43b382a705560abc7968f1d1eba09c49d986c7006a3aec375842f1eae3d5421a8bb0a79305149a247dd8ffe22643ee93a0a78f4d147ad53c5828a4d1478553c38c7a1b2a9ddc06327754f069a8881a8073034c06b8039007602b475d524781ae1d9c1078215248d4efe031807aa77b137c2e285b8a77700fc03953b9854a3cb2975c3250635095606f80db01ae1da43b38f55085e3d4401a837709d24bac12a53b78cc23c729dac629049d4a7e230929ea5a7005c06692d30f31202644c88089df71d9c77d92d71e2d4dde1839376a753086c9d448579066215a9d9c08d0ece0a3c13653b18f8603329d7c7cf02414eb604892eca75703d416353a98ece4e9e048828d04dd4bde10c92f6a74b018c072809d00ea4e8e9a887baa743042c0a3539f8aee129c2cd8552a73b078c1ab4261811209829cdc6bf27331c6c3898636a72f0c941745395868a0d829c9c1d725120cf49c8c8f9105323ac414538f90ea20cc3df538d81ea0a54163538b811a03d414a9334a7134b44770538791b620e29c2c8990f414e0e3b788d911d623a29c0c4ff02e213d2951c0cd254601d29bfc6eb0d8d4df624d85cca6ef0da41aa47fd8e3e1ff29b7c32f05cd4a3e47c888991d622225f6cdb1100d06a63b38bd703522fb41a2936f177e209e978882711ee4a3a9b7c76717ae06a45f6834526ee051438f871326fa4dbc18d537da6fa07640d48356a6df0d8c41b88eb10524dba9bec1a91dca4dee0ee8356835306a4772836b1dc506a63b48767130607640fd81a891b7237446d5377a6ee3b3a9bcc7c901994dde96493759dca4aac7684ecf9d9e4dce9558ee290f323ac43c537182660ba29b7c76717ae4bc41928bbea48f09c478e48039006491c15a536d86d23b8a3d5c3610f56209a9b5c6cd0d854da639d859f0f094d9e047876704d94d7e0f1835aa5570784955535d811e1da401d803d1d763b1c08781c903554bc6169833ca54303cc95048f591ee23d494447cf8f9e23943d7424785621c6c38982471e9a0aec31c92f08ffb1ff4174493f9dbe19847764247a57e4d7c389871f06b64b249ae831d25564bf49ac835706ba4a743b4876717222e744a1893f26ce1b2c36380e10c521b3407181ff0416091c57e85bf0b4e065477a5367889a11b4234846f0b524aa40778f6f1ece153477845a9833216a477a535da6be0d6c964831105624d749b2c76926c71dc43b98767242e11bc9b0c6fb0d8d4d763b48b9d0e261c7427f935d17354d7e96487690e261c740f381eb09fe3d2c5ce85a517354d762d28f4aa6b711a40705359854a0a9c78152f988de16fa75bc0651e4a3c7c75b81d725f14d5e22e8f0c8ffb043c3fe481d8ece1b0c36586cd089a20729aac263019a4b4c402479d91c6200a3cbc067055203343e2879d0ff61f043cb881726324ab4178835506ba1ab415e52e581221d9c136827104e6083c9725301a6024ab29a9c8d50ff54d4646a87b0a68f019c9a3534f80ca0334983814ea69b23dc413534b81be0d6a9a4c7690ece36b6049842a9b571d9c6d586ad1b594c3e402930f05714d1e01e8072a68b1c7c38981dd25920c741ad53439e1e18cc7af534191ca1ee2953d2a705714cfe17892aca4173b6c3198ee89193)) (q (ReplayFast.packedGroup 6 0x3c720c9c1d108de1dfc23580d900721c6c38986410326350c3f98eaf27664b4478e4eafa5a23aea3f9c4350fe5350e3b38f2126863d54136932b06ae0b046b147f38ece350c3588d40832707442268087007206640ca8f270fe6064c9d98f1d06ae0da478c419383a211bc3bf846b089a3ac40c98eae9e4f0744237877f08d611347908f0f03270abc0c947f380760df421a809f0f761ee446a88e510a221c43f94f1388ce3d82780c06f01c13bfe3b492171e693b0e1f7847c9d7b0f9c1f18f690bae3d9a756c5c5090122c645888eb1b5723e43c047f380c61da41f183cb277a11f22d4d3d30796137c2dc85c50d5a1202208c08700c6033420885a88f2f3c4c2eb8f108b5302443e088e30fe61d9c136827104e6083c10d8ef9007e08b2208c09100c61d9c3198271041e0bca0c9c091010e018c066876727524ecc136827104e6083c0c98f5f0f8623943cc87c111c61edc04380631dfe3af401f84108327021c03180cd0f8623943cc87c111c61edc2d4803f0f2e3c3c757837d03251e5e0318f268b531f0c47287990f82238c3db808700c63c04756837d0076064e0c9809c856b1dc43b987670d8e4edc37d41d183a236ac2d48f63056a3b0c7ad879726364c123cbcf710f2e0ab422f808700c60854793c63305e53b0e07280ed1d853b663b887730ece11cc36b86f70d62359215ac1d11b563dc47928ed9056a3d6a76cd3c70b5336ac2d480eb1e724b447ad47a58c5635822d4c1d11b563dc47b5845b1eb60ad479286610b521e5e78a87a5057516a60e88dab1ee20ad47928087031a1d9c76c8f390f2e16a45eb4ed980724e841ab42b58072018c3b3809125da4afc78a827106b60d5c13982af041e0bc41ae82430fee238c40b82b5279110469f0809d0822064e0c980169b5707449f18ed901ca03b49938daa9db33c9c0e88ed927c61dfc1568093253e075404380630ed21d9c06687c511aa21449f782bb1ea24f9c2158f56a7df074494f808703aa3c9c76c93e30efe0ab403180cd0f8a2354428803927964fd47ab92e91e8d4fa606a82cea7c73b649f480eb01ca03b46d592d127c54fa679381d10efe0ab476c929f03aa021c03180cd0f8a23549f793f70ff6214404987690ece4f9c9f4842b88ca10aa9fbc77f1ea23c343cb8f2ea7df074494f808703aa3c9c3bf82ad00c603343e288d50ff6214476c803927964fbc9fac03927ce4fce7a8835727e30da47a053efa7d23d829f6c03927bb3c2c9ee8356a7d70bc41ad53cb81261da43b393caa7d30ab401c80631e223d5c10a863306b60bc412453cb88ca040c9e5842ea7cf018c1f180930ed21d9c2d283cb06ee10b2793c1d11e4e4eb478e9327a5a20aea793cf27264e3b629eec3691e114c9e3b4876701264f72793ced903a24a7c0ea808700c63c9c7818f1d055e4f1c99387d900720d6c1788eb71d964acc78c53e58c1a08f29f1ceb5262e3cd29e3c09300721d9c07180eb01ca03b49e38271004e03842328f3527663b029f0c03b01414f76138803508593b660e8854d1eda4f7479082ad253e075404380631db203340758f3127bf4b447aa4ed983a215347b693dd1e420ab40ea803900c61f1446a87d90ff63d541ad82f127b63b6478753dd83a215347b6929f03aa021c9ee80eb01ca3cc49d98ebea7bb018c3b3809125da09c4787820f055e4d0c17953db80c64ab29ecd351100d4f5e2369348a4930af492492aca7a7113c031837d27a54f5603193d387c60f329e8d2ad0fee1e8c9e6c8e30c52205c9e686c2a7430da47a54ed986224e8476c532d84e64cb275ac0eb01ca3ad29e7c86f08fd4ede3b3809104e2009c3b98767012209b413880e104364eda0e8c1d11eb64b247a553cd8d9a0af29e5c02901c107463b4876703a215347aa92c91e894f269688f38a78736b47aa53b781ee0a8a9a7c0910ece09c401a876908da10ba755c4690e361c4c3b3809125da4f0a0e8c09308da10aa01cc76701be07640e880eb01ca03b401c8ee11d563bc498b937f276d00e60ee80391ea14c0e3b386c71e5e1bac7b04f5d8bd2124a01cc1df03ba076c0e880ed01ca00e49d6934f27923c7438e871309fe1da43b38f5b1da23d747ab8ebb09d24c5c9818e54a793077c0ee81d101da03946d54ec39d864c5c7b74dab9eb63d5c75d854d1b554f1e7928eb11e46153498b8f20a69f07740e880ed01d6037c3b386c71eae1bac7965323801201d297ed2e91e31491e3e580cc83a307440ee8f509db33b642a68ed484ab4eb478e41d183b200e49d692fd03a2018c12a9323248e3bdc76f93c7055a0332981c6611ea9491e923825500724eb43b487130ece1c740ee81df26063c747ae934f1da213fc2748f550cc2153472a52ef9e3a0ab47ae5247a64609540ec8039275a4bf40e88063028a079c9238f1d1eba0ab406687c311ca216c9a792ef1ea94d3e0ec8039275a4bf499181d100c609547ae8f1d055a033406f80db01ae1da43b3842f269e0e1c7a753c7a646095401c81d901be036c06b87690ece4edc217934f070e3b9a9e2c4e91da94ede01c93ad03b224fe0d4893f1ded4ed6330841aa69f1f1446a885106ee00d403183dd276a0f3299ac2f104994c8e12a845f0eff3d347ae425584aa037c06b87690ece1b1c375877f08ae11442158f668eff095401c81d90efe3b949748ee28eff) (q (ReplayFast.packedGroup 6 0x3d541be8ea510ba235442883089ecb1f2c9d68f4525de064c0438063019a3d943e188e510b63d6c3bf846b1eaa0df47524f6587c63d143e58193010e00e403180cd0f8a2354428877f1eca0c261848f3e9ecb16643b487130ece1c7427f8ed109d2395435883d0861301bc184824d04a600c4314816309be0f427a2cf451ea13d7e0ea8f5a9e8b3cfc23780d50f9601bc0c987130e3a0dc416786bf04a60c2427f8f5b0ed23b442748c289b5b1f1446a885127a63d523e5d2d10f952afe15592ac8f97064c01c87cb1eae040c6d6844d157d36b63e58f570206064c01c8dad1eb6119c55f4dad8f963d5c0818193007207546d68abf9e4e3d443bf8f0b0ed21c6c38986330c822afc56080e09e4f1d9c9bf4dad8f963d5c785808700c611942348f551ea20bd43bf837d0c6603343e288d510a20fa41e64d638ed211343b38dad25491f2e3e5844d08a211541af8f648f973c2c3e5819300721da479385c30b7e0d7c26f85c50efe3d443b4871b0e261d9c1f18d630c6619044268e7b11c61aac43784809e4f064c043846f08d63d443bf8f550c660df49e98ea51e33213c789c8e510b53bfe04880e09ac7018c1f18d629db3018c06687c111c61eb403b800705e53ac616180e08f971f2c7a84ea5a76a105478e843527663aea3e5c193010e018c3b4871b0e261d9c22883e30f960d7c17a86411eb63c2c3bf81d50c66033473d87c10f8a1aac47188d510de2144240859f1ac70f2c1e8837706fa3ab49a18f6c8f970f8c2288193010e018c3b4871b0e261d9c7ad8f0b03aa1f2c3bf82f50c8218cc0668e7b0f821f1435588e311aa21bc42884810b3e0f423e5c4510326021c031846d1eaa0df43e5862f27a51f2e427885111ca235442d87c5082a033421a82ab08233aec9d98f1c83a3018c3e5419383a2064c07580ed0b524b4477f4193832610443b481d1242e3d826b0c769242d064e20881931ac23a9475882bb1ac53ac69688d629d4b11cc01c87710ee61d9c3638f5106ae4fc437d4d61882235843bf8d6325a218c623987710ee61bdc38d87130ece18c47974d6388223d423cbc0cd260e0522212c7710ee61d9c9b0441183a2104421287971ac60aec2d44d63a6ca07423cbc4250822064c0e8808700c61da46b0877f08be1e5c6a1885111aa1f140668199242e1c4c38d86410ee21dcc78886f70c66358a2d4c7690b5135860c9835e8f974c8c1e545a9a42e3d5a212c4110ed2074401c81930b7e17142e184df010e018c22883e3084a4eb4758877f05763c7479682ad0dae1204439887511aa20cc42887cb07a203340cc8ed8884b0f8c22884110ed2074401c81930b7e17142e184df010e018c789877f1a8635840cc80cd0b5210926b0c7130e3619047528d609e270f8c0318eb0882307442088eae9d7b0c441ad46afa75a1da42df85c30e261c747918f1d0bae0d6c18884fa8823064c9a493df00c6064c0e887690072170c26f85bf0b8a10441f18eb10efe1144043876706fa0f2c426885111c6235443787c5090211f420986af019a066450580ff1e013ac622887670d8e1b2c36687f38c521fca208c1d108223abe3b4921725a23d5a3cbc45f0ed200e42e184df0b7e018c3cb837706fa3ab49a18ebd07a13ab63b487671acb024c21747a5a53a03823cbc45f0ed200e42e184df0b7e018c1e583d307ce18cc3cb441183260d7c3bf84110c664b44785441180c6064c0e887690072170c26f85bf0b8a0d7c3bf83e30822109422f87130e36190404387a51ac3117c99587f387a24874240442588be1da43b387c511aa21441e583d106ee10949a1441187c6064c1af877f08be1c4c38d86410ed2074401c85bf0b8a170c26f808700c60df41e5884d10a2238c46a886f0f8a120420887a58332033415793ec88231b343568d628327074438d87130ee21dcc3b3846708de1dfc0c98f511e26104479786f7057618c636b86410867315c3588c5a882300e49f9819383a211bc3bf84670e361c4c3b887730ece064c7ab84110dee0aec78886410c6631543558c56882300e40e8846703263d5c1ab83691e8d064e0e8846f0efe11ac233844d0b32021c03187710ee61d9c1f18193055a104437b87a505763d547498f2d0a92198436b8d6503320cdc06687c10f8a238c46a886f10a211fc9e984330c624cea3d2c1d108de119c3b8877308221bdc3bf8193055a0f8c235844d010e0634031871b0e261d9c32087a50cc216a406681991ac61ab46b247a58072018c7989343263916a63e288d510a21f04471886f07c6018c3b4837d27a60f2c31984df1e0a16e436b8eac8823074423584110b523d549748f448b5316a40e8846f0efe064c3b3866127321e922d4c1d108d64f7c226808703a211bc3bf8193055a018c0cc80cd0f8a235442887c111c621bc1f1876906fa16a2208c1d1032611ac01c84110fe63d541ab83691e891fce0e8846f0e261c6c320877f00721d9c3308d610c664f72208c1d108de1dfc0c982ad08d61134043803900c6066406687c511aa21443fd93ed042a18cc9e9824927d63d520c9c1d108de064c20893ad05763c72208c1d108de119c3b8877303261bdc1f1877f089a063438d87130c821fcc20881991ac63a963198ed91e09358e9958d62882310446a1c2a9055e3c123f9c06300e23c5c78186331d49064e0c993ad25fa) (ReplayFast.packedGroup 6 0xaf61848255089a109215ac44d00720af415a82f327ae3c8422c8d611e490bd67a88255089a1da43b3845727850afe6b18254856b113415a42bd9e6a4edc78b42558612095415e82bb1e9a064c3b4871b0e261d9c61e86b1057d09b6031826c857b095419b80050612064c01c876906b60bd415282bd06be11a41c1842b80de25ac08080e087071d9c12a8309000a00e41ad833705ea0a9415e835f08d21b1c366835706ba021c0318d611e2a07543ee435f85e2021c7888311084a3b5c7a28f650216074c95a42bd866e0bd4152803904aa0d6c178835706ba001404380630ece4ab43ff87f71132238c3e48817019a0af40ea86cd1eca1b1a17ac03904aa0d6c1788337000a0c2403182f308d24f5c9db82f506221abc78f83e90f950bd619b800504aa0bcc234835e85e700e41ad82f106ae0d7403187671e46024497692bf04e23c44139820f054e4b7a12acf5104aa0bd4002865f010e018c18482f3275a366406687c311ca216c0c987690ece3d5c3bf8ed11eaa0e06049842a84ab095417942f5800a197c043830905e64eb46cc87671eae11a4365862907023d42179cf51000a197c043806307060bd406687c511aa1fec1798f0b0efe18cc98c42f38e260e0c38d864105ea001432f83370326021c03187690ece3c2c78e877f012218cc73d82f3041e1aac1378273254d0e0e002865f07063d4232fc5a91ebd0e0e1c183092772021c03180cd1e161f1446a87fb00c618c6317931887070e0c7558f1c870700147ab433786124c3419b437f85763c1479d87690e361c4c31982bf8c8230ea002c383000a0c241bf82bf057618c47a6437f800a11cc01c82bf06b60dfc1828f4086ff0c24797842500720d6c178808700c611bc7868f63054e075497280cd26023c7a15fcf51000b11cc18481930ed21c6c38987710ee61d9c1bf86f7000a0aec7a686410cbe207478286330d5639ea002c47306121dc43b9837f0dee0afc1f181930072018c3b48f2d000a3d7c3bf85c30b7e1b5c32f84df0b8a1fca002c37f0d664eb49778193061211cc3b887730dee001479646b388e60c243b8877306fe1bdc0c9871b0e2619043bf8f2d0cbf1b5c40e437f861211cc15f8424866f0c2479642bf88e60c240c987690ee21dcc3b382bf275a1acc15d86f71e5a0cdc7af877f1e3a11ac36b8f550cc239fa19bc19306120afc9d686b3057611cc3b887730dee3cb4977800587c6021c03187690ece03343e087c30f8a238c47288d50f5a21bc3f188511e3a001419c83370efe3a4c36b8e7f090211fc32f865b0d6216049ea83d10e760dfc46440058326021c031819d000a01da359c2bf007211bc3598f5f1d7a4c12359c46d08de0afc9d683e30612064c01c80630ed21c4c3b3871d0d660d5c1ad835d05e20c1418884ff0f96206c152884d1caa09746a7481b87c60c240438063019a1f1446a88510fb23a944268f4b10364f12426cf3909d23b323e5cf251e423b2c1be8eb709d21f7c42b83ca8d6711b423783e30612021c03187670d664ee406687c11b5a238c314886f0d861b342408f5b0f8a235442883e300c63d541be859f07951ace12a82bf87c611cc18481930e361c4c3b88773057e1bdc32086b30efe207436b87cb1e5920763b487671cfe1ac473e47cb80c63c1475786330f451ace17a8d431e990afe1f183090072018c3b3846f057e031c0ea8f5f1e2a3ce41ab835b06ba0bc413693d11e4909b606c876704e209b4107827325bd0afe2378309010e00e403186b306b60bc415f8f151e720a9c06693011da90afe18482bf04ae1f2c9ac82ab1e091f2e15f80390d660d6c178835706ba11b41f18309010e018c06687c511aa21443fd87cb10364f6c787481b810e018c06687c511aa21443e188e510b61f04471886f07c6064c3b3837d27a6106c1e5862909be1b0c40e86cd04b612042e28d528f97018c798837d07963ca427492b31d990afe01c86b306ae0d7423680d907c60c2404380630ece1f2c138826d041e086c1398ed51d8a0a9c7878ef9007e01dc3d687b111c62354426881b27a60afc314936a9d8b0c2404380631e623bec1be803f00ee1eb4471884d0f2a0f2c00b84e909c204247668f3702d63b1276ac76701b20f8c01c835706ba1f2c136827300c603343e288d50ff64aa4757c03906b60bc406c93111e091f2e03187671e2e3c0c15380cd1db24f343e046b381b20f8c184808700c61d9c3598f1d04e2086c7858f2d1dfa0a9c01f92a28d6711b406a80d907c60c2404380630ece4ee406687c11b5a238c314886f0d861b3423f8f551e5a10d421892a71d764cb47a74309832600e43b4876705621f2c0378309089a0e0c76a93030efe116c757810301c21acc5624ed58706113422b8eaf27963c9c9524eafa6923d9a1c1c44d08a2113c1c1430986123b549688eaf1ebd3b569688ed51ea13d162348f609dab4b4418487cb275a064c043803900c63b547a28f271ead3d9623784691edd3b5618487cb275a064c043803900c63b547a2d2ef019a1f0c472885b1e3a3d5c3bf93cb1da23d5276ac4691ead0c2696883090f9601bc0c980390ed203fc070808d01263aec7aa843514c50c2696883089da30df49da4ea58796004c1be814f1da9354e3b48d530b3e353a184cf511e8a1f2c0c980870072018c1f18f6503a63d7c3bf8ed108d6)))) (q (q (ReplayFast.packedGroup 6 0x244138426b812209aa3ffc091241109be048826e8adb1da42b646818ece1a022b7c7690add15c63b485708ad71da42b5416380da058a056c08d015902ae04680aa81630234058467f8ece19fa341c7670d0519ee3b3867a810301ac04041a7811e069a0d2c08f034906ae04781aa8ae71da42b947fd8e8a4a023fdc051243d1fde0028ea88fe7001475347e7800a3a8a3f1c0051d411f860028e9a8fbb001474c47d9800a3a5a3e9c0051d2901de3e980768fab200c13147d382de46223e2c0eb007a04243e247b1900e23543d887b88f973e240d88f7a8f93182401b47c785ca440a3e2d3af268d1f0e46388128f830b9486247b981d64d1a3d2c52b0f371d1c3ae40778d6601da3bfc04d01e2051e04681468d6706148c446af830a455232fc18521cd01ee2ee922e80ef01dc899916f21de45647f790b72312197c0e980eb042a021c153806700f6042c0758215010e0a9c033803d268e1eb447187950fee4cf400b8245019b0f148da407ba1221abc9998263100e201446a88e50f621f0c03d80cd078246d2357c2750d5d197e08581d301d6085404382a70cbe098c40388d50f624d1c9dd90910d5f0b94885465f81e603ac043808d04e609d4950910b2122015c9a380ab0f5a06bc47187e1033518c60d781208bd7178c2f5877c8b5305ec84043bf83be170a03bd13322de43bc8ac8fef216e418403382a7010e085407581d3021600ec13c8263100e201446a88e50f361ec43e1801700ee03341df91b4885f16fc2e084b30ae110ae3bc8374884b4b440ff441182ce0ba21c1c83310c50dfe47187e083ff07fc79f435f802e4e143ff41ff800a07fa19bc03307750c260028e9c85e7076c07042bf82a6047215dc219047909b60ac84fa84ab0f8499041ff830a3a7a0d6c06b00a202020a3c273015d031e3e380cc818b040c23380e080733a7c002c25525a200e400281ff04a900e612a800500720d6c18287fd04aa001401c835b06224eb40a387691d920afc9689362800b095421280c501260d7c0a380b7018e095400280390ed21d9c76d8ee1035a3b7c1ab835b04e20d74178803504da10ba0d6c35f000a3b8476d80c51dd2051c06480b7018e09540d480630e361c4c0d68f4d0c82482c9798ba326324b643d1931707c63bc20d6c147016e031c12a80390ece11b41ab835b0d8e0d7417886cd066d03161c180c4832722ec3e940c586be051c05b80c704aa001401c80630ece3b6c77080c501224afc138827306ae0d6c10792e6818b00147768147016e031c12a80390ece0afc76f835706b60d741788337018a1b343ff86c70d862264234862910aa3bc49e98ee8828f09540a38193035a16a40ffd3d70575064e0c98254835b0e0c0a3835f04aa0014031871b0e263b6c7748ee1054e0c247a6864108be18cc3f3897d25c9051e12a81470327104496882f2828f09541bf803906ae4eb40a3819303f64b3a0c9c255000a3b7c1529388828f09541bf803906ae01bc03187690856023c96781ad020a07fc070844d028e0334044808b0325051e12a803906b60bc403187c511aa1f640a3825500720d6c18280051d9d16a69688254885709541bf803906b60c140028ee286ff095438f871306fe104495582f3273a4d7c1b4831c882303ac12a800527110dfe12a837f0822109695593448823095401c8357000a3b6c153936d1dc10dfe1bf8383a5564d1412a437f86be00147708eed1db60dfc22c844f1dea3584778437f800a3bb404582550072018c06692e50f8a3b7c46a87fb267e0d6a1afc255000a00e438f871306ae0d6c1b493730639095600280390ed21d9c772808f035a00cc12a842d1ea9095600293751dca1da40478039035a0414012803104aa0bcc0d4808b06be3c2c9d68f1d1b3219843bf838306fe075c9b18f5a86ff018c1bf80cc8707115c7a8437f80c61f1446a87d9266a051a1afc08b000a4dd47728769011e00e40d6810f1d8e4b3c0d7825505e64d749a387af11ca1ee41af81d71eb616a49708ebb086a027a1afc2551e5a00149ba8ee50ed2023c01c81ad021e3b1c17993470f5a238c3ea87c1054e022c0828063019a0524226845909be170c7ad4309800a00e4031846d269e3ab40198387252e3b9c7708ee91db63b7c02083dd01d601dc3d688e30fee18c217ac4890df50bce01c92e11d690ad62098bf884ab00140d4803900c61da43b382b51dca4dd43bf808f035a4d74019825501120ab43308f55085e3d44226846508d60bcc7ab8f5b07c6075c95142bf800a24fa15ac00500721da415a82f31dca3d5c04781ad004a0bd400293751dca4d74031844d08da11bc7aa8f5b1ea20df415f42f581fe0382179c005007203940768ec125c23bc215fc3e309d201d41e582bda5aa1eb215ac4691e4d095600280390ed21d9c7728f1d0197023c0654193800a00e43b487671dda3c84065d3130359001601c8193000a038c07580ed0196095475a8f35011a0ad41bf8f2e856b11a496487a484ab4b44065c2550326001407280ed01963d5c3b487671d761dfc98b92ff1ea9095600280eb1e5a001407284108197001407580cb08d23c9c79640cb800a03b47ab4005857e0bd412a844d000a0c240c980390ed21d9c1ab835b0d8e0d7417886cd056a0af49eb842b01963584179833726ae3c5219bc06324910bce79884591e71) (q (ReplayFast.packedGroup 6 0x39c131880726a206147d9803b00e516a603b8147209206147ea80e70b5205bc85245a9807601cc3d792c1021616a40bd90828b5306c40904277a19616a488b4077830a01dc88f8fdb229e05ec842803d04ed0f1e0a49241002d09de155827700f21eb496e87cb265d09de1f4917680ef061403b8277222e434c7ea82a7010e03ac475908302d242940e9810b0f8e019c10893bb007e1eb43d7879925ea4b740a48245078e458a475c03d21a603ac0ee836b02de42943fa88ec91d3034c1ab48b9a69a210a13bc07704ee034c96347f9806a0eda13bc7f9030a051c13b47c1a47208f213bcfb304ee41ec47487c084ef0854152803d0f7223a43d687af218a4b743ce92c100ae090c997826304ce1d04139827705a602ac19e81af10560484411810705f520660a492f50f991fe62d490ca8f9718bc8bb47c591464f3a3dec4c302451ec60ee8352856f05ec82c41b3842a4b746a94147828e06cc07585a9042a0a9415b817b20b21dfe13c803b11ed0ade0a381b30b521dfc0b78189056e09e480e902320e204243dc81d30f5a4bd40a484e520dd0ade10a82a504c6201c9a882b68eff08541529059211609e43dc93d904c51b4619c88c8828f06cc2d4814700ed08b69a88074828f08b402b814708c7072c07980ac828f051c116805701e6118a318c0eb07f223aa231c215054a422c08487b9007a1eb43d7879d2582098c13986310155051e116805701e60854152836b08c61fe4998814704c5118e0ee8215054a354a15bc0eb0f724efc84e83e7212908b6474910911d203cc10a8067011205ec15b822d20fa06bc13981090f7200f405587ad0f2a01648868379221d0ade11682750f8a41f2116c0eb042a0a9449f82630f6241f20d9c1b301ce08b47bd80e7030a4162116c1b301c616a415b822d00ae051c2d482b7016e08541528263100e36c47f1817b1f1204240b781891f3e403c0a484e5200908b610a822d1b323e22116c2a51f7609d41168262856f1dfc035807703ba023407185a9042a0a94131880726624d4c40c824305e2061423182b706ba0d621e4c69f053906ce2d486d1042a019c152808903663dec13c88b904c6201c4048db10f7a1f2c0b28f9f03a6042c0a49379079240123e5cf7b0f9636b47c447d5907e1dba0d9c179030a08540b6818720b209e46b1821500ce0a9404482630faa201c99888091b621ef48459059036636b6021809c9b3305ec7f14d63854a4c3c1314d618d1e2132368c5a900ee1b447f180f31ac209cc13a8fbb00ae02ba6b0c36b03ba08541528263100e4d4c6a9c2430feb0bc41ac422d900e1fd411646d18efe1b4241dd23b0c311b7607980ae8da301dc2d48215054a098c99888190572061403580f303ba0234231422d809208b2231c6df0daa46849ad91a483670d34152808906c63d0c84590ad234620dc41d81090366074c0a4884d2762138c27286d10dba118a6a7c7cd0241350e958809c957f03dc057493f842600fc47bc26327b201ca2d4c5a9208209e407388e71f8e00ec893816f02f6062485190812286074c08581b1013a231c3dd87d11b62048c282814891e70bc41838805214523c63b788ef907e0d8a1c5c38b07121c9a14cc057053202ba476c073258a20122d4c5a9224d23ae36b845508fd16a64738fc701d623a42d490ff00ae03cc47581af015923ae01e81090d6523a6152803f04ea084c13188070fea08b2473c185224d23963c3876491c7214445085ca91bb040424946b3a75e01ca18fc6b31fdd0c5e18b8719063d23560bd91268fab0a943ea48d383a64e4a3d1c0690f45234609b921a919f03b476148cd88b24c52463c085274922fe07f82ce917b47a48f348bb810a4f8245cc2ab266501ce031807280f3018c03c407580c601d230cc72b0c31090e03382428143021405040a5810a0292131c08904c5066e043819a833b021c0ce43cf80d20f3a1e6c06907990276042809c882f022c20b43cb80d20f2a1e9c06907a50f4603483d08493019c124424580ce09120a7c065029d05260328148829701940a5414d80ca053220ac08b082910660458418813f021404f40a3810a028a459c47923d5132e39684ca89931cb426444c78e5a131a133c08904cd106e045841a898b1cb4262426581120992457c34b23c922b646e88cc9047237441148a791ba229a426c8eb1099219e4758866901f23ac40747eb91d61faa3fac8d50fe91f4646a87d09147238c769479591c61e5242cc8e3117121064718858907f210441f4831908220c240ac84110291fc642087f09143228c450488f9146223a440c8a3110121fe451887e90d7228c43547ef91461fba231c8c708c50e1646383849153231c4594869918e21a244dc8c71151226647b88ae906720cc45f4897906622b2442c833113521d64198874909720cc425486d913222f2431c8bb112d216e45d88848f3323943cc484791ca211a3b7c8f30edd2146478876e909b23a43b7484391ce1dba40ec8ef0edd206e476876e8e23234c388481791a21c423cfc8cf0e21118e4368462870b210c1c240178f3e005a3ccc799002d1e563ca80169027019c55f48058216019497148038e8e4a42213c093084d02ce04680b2815f0234057424d80de0932214c093085110b6049842c8cfb1d9c33e425180de0942127c06f049d094e037825284e3) (ReplayFast.packedGroup 6 0x3dbe259856c9edb043c0d24f6b8d561e0a7b4c71924e13cfe34a8f3e9ecf1354390861e9ecb12b426a4f638a663d027b0c345067d3d7e34d877c9eb7119407b84969eaf1e1c3be4f559e8a132a7a9c6a10df50ef6787844887670ecc01083bc9e9f01647a6c38707693d2e39186249e8b21fc4284f438f121df27a0c58d095a135a760c6891d813cfe1ce84489e7716942ac46678d0e199a79cc23705d93cde19782ee9e6b08dc3104f3182b63cbe3a784fe9e5b1d3c18d4f2989561362793c3ab09b93c9640e88a90cd13c8e39086210c3e017c1c483b49e4312ac26b4f1f85ae0baa406c89910193c763a7815b0635199e35586669e2f1e343be4f158bfa19ea788c5ff0c3d3c3e44c88649e1b21e42cf8f0b913a172a782c74f02b6148c27c449b89361d5a781c3ab24a93bf62ce85549df721fc46f87569df321ec2634ef58e621d5a778c78f0ef9227e44e889f10f23b9e46d84c70e0e1d5a772c4791dc71a442234ee18c0217fc01b4ebb8b063aea76cc89910853b5e256856a9d4715e47514201a70e0d8a0f8c20103e2038276ac22b1da705041764ed185660a1a767c7c310593b362ba877c9d970b0437d4ec9911e155a763c5fd0c413b1629b92809d87086c1374ebd8116021475e4ec1811602247554ebd88f2111a75dc087010a3ade1a681bc9d6b4e7c445c88b1d5f236c3ab4eab8bea19a2754c7910ef90d0e16983429d4712842ab4ea18116116c4514e9d811a03cc0704e9980b202b274ac1011d39354e9a0884e927f075c85348f786fa0fa4409414f80ca13a44669243029d23b6301867a91ab01041ee8813879a0af403a47f5a0e618cc83747c98b6a12cc2b5479f83c204540d2477f8c061b1a388c11903491bbe915924d04191ace07582ab042a1dfa357c4b30b1616b42b5465f821e07640e181a48bf308f416c82e8870b1a7447b431f8bce1df215bc1eb0b8106ce30587c8817302340e740778b2a1df201fc07711aa00fc07180b903660adc7ea80ed01ca459c82483851e420c7c881938b00ae03341e0431fa10600f4108916307d218bc03c92c304890ade35781b3807e02e407188d500ee0c7c07282b7205e06cc83d838580aa072c05641b3807a43bc1b681dd036643cc3d683e900f10ade01f831f01ca02e446a8077070a0adc80e906103ba0db401e81b30f5a01e482c83fd031241c21c2c38508c70154231438580ee4b441c244a987160ed21c2c03f063e235403b838523110f060e683c106e70dcc3be438581da46fc8488109007a0dc400280b5070a01648d8821500ce0fd403c87ad0f2a0de48da438581c603341c283c1839a1df437782ce870b038c05640cd852e02ba01fc077019a0f041c2803f22a90f160698352807f0da486984a9210605a4852803f209200ec1e2403fa10605a48528369271a440c01f83c48953434c01e836902de42941e2c8ed03ba1fd21e1c0f51d29090e10893bb2586090a1e0c0cd0d5e3f521cac2d705cd0e168ac80cd80ee4b44066433980da079c07040cda1de01dc07f80cc832f00ec1f7843d00ea063e9d1809e819b0c7c46a82ab042a02240338077078605140668f530782418401d80730f5a1ebc96e879d26824b04409932f04ce1d0419c818f032e059404f8795212217e409184a3072a1e7c317838487833d4c15582150112019c32f92a12122042401e80730f5a1ebc96e879d0f2a4b04409932f04ce17e43a08339031e048c25187110f520bea066c07711aa0c7c1e182ab042a022403380cd0782099c19c8f5320c200ec03987ad0f5e4b7445193412582204c9978741078a059484843c586fe0f121e0c2ab0112019c403933126a24d4c9d88073277e4cbc01d83c120dd033603b88d5063e0aac32f82ab042a022403392a12122042401e80730f5a4b744518795019a4cba1e2c10903621e540cd809f024617e41e284a9072a354a1e1d0b71d32462408583c322163a5483086b305ca42421e1c2ab042a0224033803f27761eb497a88a30f2a05241e191b48cbf09cc14a893f22150c7e46a8077063e3a8432f8fb29d433a8406980fb06ae0da47f14ea19d463a847cf93771fc53a9e34d8ea58bfa187a751c16d1d4206148564ea183ba0db4155821506a60bc440287d7058e4cc4139826285e701b41794e9983a642da473c04d0159235603b88e71d32410446a913291e71bbc376877c91ab432c7e388d501ca07741b680ff00760b1c139809d0f7636c41a988f3224d3a7e07f8493092a1bb42f648d5836223548404e9d8bba083274ac0571d293a6e02a80ac9d33449c74d88e71f8e432c03b8e9903964204084803d1a9e432c1b892f52266077447983529d3706bc8938e9980ee432c4738fc7271643fc01f816f0312428c8a181d302163a6403c91390f5a139497a81489d330ff40c491429d2f1a8c1504e95852a02ba749c1eb246539fe36486c71cfb180c3404e7b86f20f2a0a3c6bd01c101de03b814722d5395641988009b5b017c1da4d9983ce01b49ad414780ee051c8aa431387160ee2186c313061a1c9a6b1c2a70c5a1b5435c4d53870a1e7a47bc5fd0d0123ae301863c84ef1a6c340414780ee051c873407780ee09dc86e9051030a3f6c359817b21091ace0d881090076039435947cb821204823e3c43d013d16a6317906e84ef09dc15380770b52434c817821504f2))) (q (ReplayFast.packedGroup 6 0x4ba60fd92e924354bfe06c80d7012602443bb878f06b639fc49c867f210224d2974c91d0afe144439b83470e524ba448b521b83f624324a3c991068e1ca42c189472436487c4e5876f25ba1fc44e981950b064bbe4e4809b0379486e4a385830b8a26441a38729065e486c34b876f109a20c446c92ef23ea142c53e92ff243a065497852ff8126023c259922f0ae54bbe21d832f1322251c97787290b060d1c90d8697108647ec3b7883105a61cdc19e819525ba4bfc9b48a9ca5ff4b742e280d901ae024c04885230b7e48c497f53178d021a0c34d86c8a5df1ca42c1834724361a5c3b7883105a606bc97792dd262a4a7c19e531585a64a92977d2a5151d486e39b85830b8a0d1c3948093011a024404789c5109a23643ab92ef24360e1454492dd157a0654535809b20554bbe16985832549486e0d7808d011e486c96e905da53e4bbc81549c58d324a8a4a3c58313220d1c394832f012602442888947138a1cdc3ab88d911ae21348fd86850d1a1a5c574929d0cfd271628885830e520234047921f13b6213477388d9023e1d5c82e87350ca6273c29689c4a627024c04893130d361a04301897ea627024c0488af30c064bfe341929d8d4e1e0a871c09b1391251e2c18511068e1ca4871884d11b247d44a350e3812602441c2868d1305267e1a3872911be21448fa921e93230cbc4c890e313464bfc485873713460d242c393150e52267c986884d11b24a72872c093011a00bc00d808f2056439c21b843521ca43a424483b4a53b161c1a4873726261d5c0ca8507253a269298ac7290a221d5c46c884d26234c344cf52ff8e6e080c4d692ff09424c442c789a8a5ff14442bf8093011a1d5c46c88df10f2228426285d1133e10f42189058a1c72644197808d011e4b744d49315262e4bfc06b808f032a0d6c8715317a5ba26a416987290b2a242c4cf8349032a4c3491dd23b0edd4c562be85771216080c4d652ffa5fe242a989c72924a94c46049808f093a12842b889a8a4ab49543b7530d81260244986530f913e1732986c6950d1626c41c289b6a60f16242be8a62a563023404886a525614c1629884d4a607023404882c1258d4c06046808f0b2a4bfe0a081cea5fb1d2c27d52f38b22147479052ef813629c2976c9790c8a25fa4efc575068e1ca44ef929f0e6e16342c5921b14e24ba634c92e79d5e206a972c0d901ae024c047920b0b8215ba971c0d706b607fa94fd29f12693b9e2bf87290a22214440d887f1dcd4a8e04980910d1a1a5c95152dd8126023c2c692dca5c3104c8ac52df8bea096c2098668a5bb12b42b852cf90464b260a282faa58f1a8c14f52c38d1a096c1a08665256b22a441652b3819e0b3a47bc45711ed4ac611b82a0a10f096c76cced90cc910ee21d908712114ab673f867ea5574cdc3c152a5868e4692843c0d706b6421a3d3c81d0f4e1b82951ca71070a29aa94fc19515894a7604989a90d5e26b294bc72305d94a469488af90d2626da948c6870d1a26e2843c16502de02340479086a51f193c4c35275a4ea1a3c3448af8a4eb2ba43438aeca4931cdc924525590624bc2924c2fb0eae1ea4470523b90620cf2919c87f11be47d290fc09301221a3434b921f13bd48be2cc9338a417024c0479189896615c2514c03b00ea4e8c45d443b929600ac06b8163028a0234047817102de10ec905922f14521de48c4522f81ae07ec1a9521f870a276a90eca810a222ae290dca8f0a222b6a514c1fb1451482e046808f0ef646260b281ce9453024c0ff9269012204cc174877d03fa1c8c2c78681241628e45148a19144a46245194a39868a28e2905c0931396275c4e489d313be14448c4c413238128a650e8511145128e639b82d324e910ee01580d702e2058c934894b0126023404781fb02ca05bc1a981cf0ef215d49048a79152e28e4396834520aa46241b1843b0fa948263a38760a3d70bec16882e8a3cf22b447d4ef99df2206a7a2cf45098943ae3a3852f0f161d82847c59d13fd421e87190550362421a82ed08f21d606c482e51e581fe45dc10c824d0e9a0b1c1b682d705d2059418d51bf80b202ba8dacc1f180e0e645fa51b18d1a1ac442688f922cd4696346825b10864d3419d51a38ee2468611382290e4d45de10c824ea2df17642e048a38206125a22cc08b08b2228a8b5c13705dd459e39c8782a2c703fc8a1c1dd01c144ce07f911f83be038288bc28d221f086c13548f591ea235a886c34b06c5442e03684fca21317d430c51038e523a868fa834b270520ce1a582b324210bfe947855285ef0bdc38482fe84cf10d404f41999066202a005c45b0cc20ab40748435013e1edc3ce8841082e106400580151d42066413350ff8f4211fa879d3a3013943764508850a1a7177424947bd80961ef2865c58f039d1f3e1f984c300ea1f3c09150c582324a523cbc0650f2d42de02f8036a15b1814852c74d0e4d428e06a86c6a13b0a94109827504c5425622f862b079942460f0811502c5422e44788ff111a22a435586630e0a1e02842c51d0a4a0ed214bc297210703d4057508184b61aac8b0507da3ea47f43c2507b8a064632838c76d201d41462a0924ca01f127c80750238b9a407645088fea01f140c9b484c71fb721ec47d4fc786664dc27ddc78b06621d927d9c5910ef93e262c88ea89ef71d247b8c7870ebd) (q (ReplayFast.packedGroup 6 0x4ea61be8414a74b00a400c83b4a74716343be53a18d3610a29cfd3871fc14e4e03583e11f0d49b62bf85cc902749b42654015802a001c409538d8d42187a1d0c04100ea0e8442387aea71315dc99d538787c60fbc8c94d539aa6027a195c7490656275a9c2c6a50ef94dfe24f84c4a6931d24193934891ab0de446a537980de01ac1ef83f91f890ae69e082b8a6e701b425584fa8eff18f43bf863ea1670ccc9b9937900da13f48d4919d216613944b1537981ba036c03685c10b7e1d1c25984faa6ef03740688492a293476c89f862b2291476e317862d23b546b68ce863323594dce199937301b6037429785c126ea0d648c7537593ae1c640be9270a6e7036c037806d062e1d244eb8356a6db49e49b5c36126cb20fc48053638b2a0ed29b0c28d058d4d762c7877ca6b31a9411b93579e960b9a9a4c06f00da0b5c18e53478d4a189a9a1c06f267f17ec31e41d18f66214c1f181d0a67b19dc33c86368f471e8c122533586f20f641e542af84220abc122533388fa08b61168872a65b0354365532b870e109a993c1090362066a991c2a901ce4c922b2c56525294c86112824ca63b0e3c39342498556092237cc05d076e0eec268840a8deb1bd43bb86f8a6370bc41ad8ff0a63303c4040531588da19cc1c78428a62722a444652ff831a0cf2977c74f0e4d4b7e25783b6a5470c94935529f895a17742f4856d0cbe3d0277fc1dd1dfd422e343859d21161c2c38388b19162198a845c59d0d0e422c2a844c18e16130430c500f8afe403a90fc34f243d48ee2fd861e9e9b188430f805f1e99487e34c809b21db2074434844aa1d70b6c09782ec8aa315dc2ce8550a1cb1aa42fb8662a1c70e9c1d78036866f007419b506b8a6a3d0282ec059016539f604980911cf92a767df912307ba4492406c03f26060cbc54e880d13ae261c4b8898c901b00fc9818987153a20344b8c64912fd203654e832f01b226344bf878b0e8e297c32589670d9625543569223101a25c254ec03f26060cbc06b8a9d0e8a0d6c4c3898d01b2024c048864f12f20e144c186c70d56464254ec03f2606261c01f8a9d0c9e4ac44bc4a9d865e275c4c64a438e8a275e3c5875e93971e2c29d8760807f00fc4a549358e5214542c192e6901b036406b84df0b3e17048d6403f865e20343c8803f126a15043b08a5f136e196406c80d70e8a26cc365835b0d62464249ac32f0f22080c06b809113ae2a7449a825b1395275e197879104fe036406b808f13ae151c0ca85410ec2297c2e190ed1486096c2d28aac9487024404790ce93af0cbc3c889d704b6290c54ed1f714bf036404980910e2a1d1498b4a438126023c562858b0ae21c5c8fb49d781ae02444e5c35b22a5251e2bf872d262900fe01f898c9257188439182e692470a04821480d807e248c4c642858c3e189c2f8822b0cca2034142492383f6275c4a3832f0f1624ac96e88031396248a495c947065e24ac87589229257275c4a3832f125643ac4e5c0d901ae023c54e85bb139524ae197808d005e006c931890d134a29f44958a4314be026c1cb83b520ad275e4a3832f01b2033c046802f003616644eb92dd24c624344e789a51546248c53e892b076a124c52f8a4301360e5c23a906a93af251c197905d21d6275a82ed0eb153929c634592de93af167455149cf8126023c2c7856e933f1d143af494789be0cbc06c80d7128e16ec1ad899f231d272e0ca90ec933f167c2d28ab8932300b4126494789be1e2c197890d0ebd24ae3c585430ec1243606c80d70126023c38b85c10ae5153e39282e884ff149c904403f865e024c047872913220d1c4a381fb007e487c48689d704fe272c2c3854f13a6162c357856f0ae2273c2cc849d0e2e1c8439a8507133e210c44091fb09d61e0431586a70c6e27722a7c9cb0b0e487c1a38729032a1dbc3f892ee84ff4b744e98195011a023c871902a807f4b8c1978991128e07ec01f92dd0a9e24ac13f8f89157109fe394808d0122023c2be819505a60d1c867902b04fe48ea495c99103f600fc2a782d3068e1ca4342892b0afa065491d492b928e00fc96e82091571153e96e8927065e024c04889170a9e24bc1c2931d1269153e98c83470e5215ec421889923f61cdc32792df0c8a4c4c49a403f932207ec01f854f0e5224ac538931514b7162452d4a7185a6161c39492a4925726444a3832f03f600fc2a7820914ce2a14049809115b60e14569808d005e006c04d93208a9f4b8c97f891d122e0b4c39485852636024c0488385125e1df434d864f127100fe4c8803f05a61ca42ba92a4807f26444a3832f03f624ac2c585750ef60b4c39b83470e52153c01f905d14e24a7c872505d865e024c00d8091005a0e1434089df8e4608f4173454f8126024498c891d124e24d425086810be2232201fc2d3068e0234047905d0e6e1ca4049808d012200b404783850d0217c43018251007e277c34c809b119240ac2a78ac90c9e2af24efd2a314b623242508a6292570cbc4958a6701362a14049808d005e006c048808f208640ac12d89df070a2b4c990c3bb073a415a98ec25b0826455240bc81710fe1312974c58525cd486e350877c928f07ec4c88947065e486c974801b005a4c7409d823d05dd4c7696e89270aee1ca4169809301220e1498dd2a512694c6604980910d1a1a5c49a8385125d) (ReplayFast.packedGroup 6 0x1ac3ec85eca02b01b403583e51f453fa60e280ac9f7305243eb92c102493ed62bc84a109893e7643c889d0ba13e3e3c091fd0ead3e1686e85d09f031aec31d4f7d8ace069a012c0250bc306242f045e7897a1c9a012c5e70049174e03684fd01ba036c7a085be804b00941f28060804b018401285d28487036c1ac402587aa0374068824300c200942494f5d914220f2012c10701b603440358025003217142ee910b202a075c22e84e9063e1f7c0fe8885123e16ac2a381a71f6a06c40568f7c8bc3179c03580610bc20f847f245e787d201822f0c3d501ba03447ae806b0486047c2efc06d031511662f385e10ef90c7e0eb84e90291018622c831f00c20f5406e80d107f63d748cc4459848601b4030806b023e062a030c31f0bbe06247c781891f02090c18f8f85023e0f545678f9d07fa03ac06e80d100de018489e91d3054e1ee43d690d308b247627cec02900323e1e2de8f41076911660eb84589f0b01b47f44f81863e062431f4f7985660d2c1b34e9f87ea0fec8e545df80d61f8c1ea80dd03123a7c567431f80d6090c7f0831f0bbd29de04482150f31177e03585df277920663a783208bbf01ac1ea80290032177c25f84c3076a3fe22efc06b023e036c0128a7710323de42ef8fb1038a069a2efc06b023e29dc40c8f7901a20064056806b00da3e7408381d302921f5c96092db10323de406e81af0246066c02580491ff23ee499590050a9a402c068829900d61f8c06e80db039a1df42ef85be903301ac0368f9d020e3e047d881d310323e127c0c0db004a4a5253bc50100da3d0453d84fd0b3216b48598a830a2a2a5218fc24300d601b47ce83d509be3e04803831f2012138c1f5900b14ee3fe27c2c0430362048a53bc11f01ba036c53b93a4863f0c7c29a8f8107aa00a400c83b5227d3e0618f806b00da3e742ee85e92016138c804431f80d63f840368f9d277a138c284850d21662b82121c06b1f02090c18f90971f0a060c7c35097863e090c0359096a27f01ac860cf8b1ff20fb48034f8580d60f6c0c18f84a12f4f0c7f0509380de1d2c31e4f8b87c24f3a18fc3f5063d3e0e14080a0863f0fa41218f812326060c84942439f02090c18f83e900d60f540148019076a134406e80d100da3dfc9c984e91f16124c8428962863f0c7c7c1909700d60fec7c34f839f06060c7c050b184b647ba844c06d0e421c5427f431f9f020f549e485e100d61f8c18f4f8387aa00a400c8f8307690c7e2ed831e9f0701ac7c084d11f060fa4844509b8e4a1c6427f5099a1323f841f99192a1330f9c1ec8fde9f1b1cd43ab4f819f020fa47c0806d1f1a3fa61fe90c09f1f0ff48bd4f8d84863e3c2cc910b1f1a05ec84c4f8f9f02090c2cc910b00da3e3c8cd90b109d2258a7c7c2430b32442c03683e721563e3627189629f0301ac7c08fe107ca3f9a7c0c17b00d63e1c1f28f8c93cb0f8c8d3479187f2466231fc3f507fa47322e9c3e900d6492a121cfe907d227947c78fe90486174c1fc817b2331174e0bd919a8487279431f8f8f1fd2426c121800507aa174c7c083f50f224732888c2ab265d3e061fe8fe88f231df42edc0dd01a24edc24a42438f221e3412183e91f02176c84dc3fd23b13e069e3917907f245ea121c78d07aa0374068824307c60f9c2ef849523bd090e037909b048644fc2ed8f80a137466c8ce83f90bb64662121c24307fa0b948884243854e03ac1fd879101b6426c1ac82f10485426e8db85db23753fa67c7806b249618fc7c78fe926f20f5406e80d100d6125484d83e507e23fe49db9212a13703441ea80dd092a4de42e985db00d640241ea877d276e426a9e6c6a30ef94de606e80db00da1c74389876909f6170a7f4c06b20160f9480a4f8f8c7e279403593791f1e175c0c18fe8a78f03441674f8f93ca18fc9bc8f8f07aa01ac9e383d7030614d49d28fdea78f4de403593c713c93e3e9bc8f8f13c94de631f89e527a20f741f7839326f2175c9e653d18c7e27941ea93d10bae060c29a93a5270e46529e8c3e9279b060c8ce53c387b63f7a9bcc1832799426e1ed8ffe9f1f01ac0c18fe08c7f18fc4b64f8180de44f49bc913a959f0fec1fe91d693cb01ac4f28f87159e0fec84b4ad590f2132a567c63f13ca01ac7c3909b01ba036c1fe90990bae42cc570864d0ca62b5456793c30b8127961f489e494ef3d042e149e580d6279453b90b30a4e3e341ec93d11f0929de4f2806b00de3e047c7863f14ee2b84317865315aa4f0c5674a7780d629da9e8c3d50052006497983b494ef17642ee8f8d07be3e2a4f2c06b1f1e01b47bf8f830c7e06247c683df09ca3e2c2ee8a9e8c7f0f5406e80d100d6171453b863f13ca124c7c549e58b8a27929e7c3db1ff94dce2fd8620a6371c8438a84fa93cb18fc9e48a772166036c03593cf202614542878509152a2acc9b9874f263627929e7c06b14ee4f1e0c18fe48c7f18fc9e38a7707d2060c1fe83d501ba034424991d68c7f0fa453b83d501ba03449e7463b8c7e1c5431d53cf8926425a9e6d19927970f748ca53c794ee0f541f493c6a7930f549bb53c7a6ee466253bc06b07c229dc9e2c3fb1fc14f0e3a59342a7831cc43c04a7787f611d485993c10a2a29da9e0c3e100d64ef60c49008a777137c2e053b98ace16fa9dbc02900321a841db53b58a460ed29d9cf190829))))) (q (q (q (ReplayFast.packedGroup 6 0x528ea51868b0d1a328aa51cccb0d3238baa12c59f0a1650949e054a18b2a04d429c84dca93f167c6c6536ba6d61e0aa4ec6ab0cc61c143c152298a8648a2716c38f0c3d332623a916e993f327c71686991991526e1c3842c993f1a443498c9ea9331a9c37954978b0606ea593cb890d2e2c9aa10c59d284152562c085771c21524ea49857b0aee387aa49ce710b023852a48c74d0c0e1c9aa47c5a50b3a3982a46c65317b9522e9348dd4a9130fdc1f883e52395521e9be87569cb3143472c54858b1a12b426a8f41070e01741db54838d4248eaa40c74b0e4d51fe344868d16494a0e3f79282a8fb51f45b38581170d51f62c485831c3d51ee29c84d68b8f4f6c2e3947986c64d9493c544fa89e16042c18b60a8ef1624587544f9c2e16245c152b98d62513c95c9166a1e71a8c8795419a83213d2464c697109921b643688548c23184446454758d2a0e747a254738d621ce43c0547189423d12a37c5790b0a15fc707546d88da1bc2a1cc5430ec922aea1c88aaa58716141a592c2a8d718ec303824ca8d3161440e5467858e1bd2a32c6a728b122069b5941289d72284440887f0e7613aaa31c51116a113ae24f859f09d551863a6831c8f3714bc3cd53df8b3e4f7a7a2c72d1e89517e23986a70ded517602b80b2a8b711cca2cc2b10de9515e3539412a5870e74345872d10a2206c961886b114e112413e90e4a63b0e3498e5455903a22a4a275453a6e618ec9259298a8a3141c2888e58a88f1a24a23544581aa5112a27c5f70d62198aa26c103058d512e94e86f0a89312243784e23914e439265fccbf0d2e1a5464f4cbf997e1a6471154478d1a1a2c64d5445858e50daa21d20305112db604d885110d611225add443288a2d6c2c08b6ca88b160c2c48dfea88716142bf858716bd510602b80aca87f2dd42c48e08a87b0ac414e543b88ca17baa1cc87f09953e767ce84caa86f119423686f6a86b1304262543388ca10a2a18c74b0c6d50be2028053081523be4778900a85b1cec99d542b8c9a3132a14c19516a5509e39d85a52675509680e85caa847037c1ac54218b3e394aa0fc7311d5d29560128a54942b009450a541da4c20d02911c7352445359606f8d64a8371ac473954198e4218daa0bc4b5006d3aae3448eaaa82b056c9dc54138e7a1e0aa08c1ed01c1503e3a584f4a79f49847515313a79e1bfc38086692626155a9e7c8431e4a221c9e7540d871e0e1c30f42298452086c3104d6584e200d46b2488b8e6214444458550a81712dc01b54098a22144c6f254078a22144c6f354058e421c5427a540382021262a00c50725cd4ffe45085d0a7fb17ec9fa53fb90fe13229fcc05105454fde3a3852b09e94fd63a286369c6716742cf8e329b87142c28a8dc28aa312842a844eb898a13ac1eb85caa7e712dc39353f182aa13fa9f7d1fb26d147262ce91c8a7db47ec93c53eb8b4a463a3e2c0ef0f894f9e3448d9ca7c7144426553e1804e09c247ac8f50ead19ae2fb86b10cd54f7e9b4901d24d94f7628785031bad4f6e10091f4a7b308e431253d78d5a459a879c2c121e54f0e28785111bdd4eb639592c2a69f142471c53338a1e14442818dd8a64707641065305a7221e0a961c6890bea3c9294fc73125cd488e28592e6a43f03b4999516f8b12487a83ec73d20f9434e23690d283a303b40e8513f810a4c8a884c3472585053e0eb814e86e303fc1b850e58d1244227c1c349227d01160228f8294ef019c53b4f8b87d23e2a31fc3e90c7d422e355908aa1bb164494f47c781d21f1a84bc1df22dd3cee2538f3a9dfb15dc77e493f927e45ca75ec6911d790bd63c682f4832f03a40cb48cd80d22332463c03b118d3df62c893049def113c86e4eed83ca425a4e5c1e51ef9174e97985d2921b1d1c4864335866a272a774c68721c93a560ef8e949d8f1a8476340cd81ee033245dc0e511753b7e3c492229db7021c0458eed1dd2022476f93ad1db64d3c77b871b0e264f0a9eac769259a078c0ff534580da01bc9a281fe9e2b1a7478a411b83ca046a13fc78904fd4c3634c930ca7a704cc9515319809a4c629e4c67105264f2405793d1803e09ba9e7c70b0aad4f2606a826f006a10a29e1c6330c8225f24dac4790b9526be9e189af0d3a26d29e1c6a50d3e2b9a525c5310bdd28fe29e853314960e7451f53bd8a3e13529dcc52d09f90dc61b8820ca76f17f434e8620a74b1c9418e43cf86f20f3a3d1c0f70161005600a87a2a72711bc9bcc1eb0b7d092610a824896830d141a48b40a65f15e49974d598c9e19246ac5109873a4422743d3791d0e1a443478e229d0f4de474386951c594de6343868b0d123892997c5870b0a2d72945c59109ad474e32891d2a4971d342fd8636a42730143248bfe959f2b3c92551df81f60b3a567c3e9159d47665fe91d38caa314a861c39d07362fca2b2c03b2185046e08d856491cf03c4473519d843608f28bdc4ad0ad945e60f28f6ca27f15f4945513d8e4e0e2c885c607006d43ce3c786f6a1bb0dec2188414a1a719dc21450c381ca43cc03950bf823615a494a509788d64ee280ac787153f0ccc3af4a838b2617863c693cc8bb7079c1ac406180c22a0c2858a7a80c314442838a9e804b0374068806d07aa018401285e1202a0f9c1f190c309261784012806107aa40541f3806d07c6430c1ee90bf0bb6) (ReplayFast.packedGroup 6 0x55dc2ca83a909a21334238956b237e034406980d501ea1bd437d86a70d761dc4a5286dd031a507c01b956d03421c9c852872f23fe321463b8cbb294632cca498c6b068a540aa0fc031043a4a54a0f95632b0155ee3a6955b0e4d55e611b9372aaef420c2a2874b0bf61a849b9823327a6093431e549fa7561bea8edc12b05d1420eabc827300b2420cabc8273011a0164ab591db0c3608ccabb8f4f293d55deab58059011a16541d48141237e1b7406880d501ea00dc37a81a1265a109cabd549fab060e14abb86f4a8cf56146c551db8d421884ab985fd01a203743659466a28f527c6b991db228d56166718da11a52251c6d955838d4255d41375581895a54eaabfc5151a5955e602c8471210655e29e2c3e1278955f63a793f2aaf311c4ab58059011a1a8437a86fb0ef255e47a7838708da46fc98a932b01a218840a0920f03421b72abdc6a10bfa1a041149574aaf31a84238956b0dea0164046899b2ae608cc30d95752aef4cb4057557584d61a02ab9c6210e4617fc30082ed2ae304ac01b556f991a1444644556d85b20b6c01b529f8e524a7aaadc2dd2ab554d60379534aad7016455f5569992632ec2878caaaacf12cca9d55659976167465955638b7212b49b1556188d2124aaadc2df006d555e233849288e308dc2385293a52607fa9f0c73123fd4d8e2dc858f0ae2067c2e0846f08ce1bd27c7c7311f1d11c602c808d1d8e11c47a78387294a0374aad4e578b0211d42e84e358b3e395a719ce331c6911c602c9363014e023435093e1053a555c2ca83a924d2109447986210e42180478b8471282300944a94471806e504423885b9034215c2aafc3450f0a4e4419f53e19d8e4f8402c808d2aae55761d4955b826a556687582ed05b200daaabc0590d4255561da95538bfe1882222c68b088955460a082eea6c71a8479a9551053a1ba4310871b0bfe4d8c3be55518d4208a4138554f8e9e12dc16f8726aa9b08dc763554b976e16745dc55498b2a47cc01b812d09ad3c5e2c98f169b3721f46cd8da0aa8f073c0f6929490334e4c2df85b903d22062946c74f2519551609982ee9e633cc42a25537868a4c1419f4d159a2a341aa58d4b11aea362c2878da0a96352c428985111add38fe39c8d1c9b37366ca9b4e359c6a169471f4d9b9b3616746d055438b263d0aa8ac7312a2955063a2863caa7f077c2e0553d83f25042909d213180554ee2c7856a9e6b17f434f8f34aa733d5c2c78426aa6f36046cd8d8b1f6a35d2a9ac06d01b60d5c18b553388ee3b8aa98c4bb0ad954be2d9816109fd4ba6394850725d154b611b8624aa57164c7545529897210a2a93c34b267538e671c85130a0e375a71ccdcd0a1a38e2a92cd690a1a360aa91d1fb282554863a58638933700944cd551f85021592a8ec6450ca618f45ff551b8ca6193c601544b8e6223e4a2555199c8215ec703550b873a542a937d26f1085545e35582b326d5545639d873d1a1d544e9b28782aa231d14a87c7890a7a1d7217fc73b0b4a129c17f8780aa1b4cdc9eb550b87363702a84c59509ad541e1c98408aa0b142c71b52238e52488aa81c59d0e7a49e447c933b11121c0424555018a0247d2900c57b240153fe3a587272217181488554fda92200daa7dc4ab1e42136c28f805f076e00d411e541f8e9644f22a9c70f0aa523d639888f491f74da4a0f88fa9d6b142c75a4d4f8a3e3c823cac7951a9d53e64078836a9ef12d4302948091570e7445590e4a9eb12d485654f38c8a3112711c72b1c4553a619394e891031aac44054f18e76129c2d282ff0f0953be2bd9426a503150c94054ed8b324cea811d0230f0953ae3c388c58e922312a74c14105d11f561a587d52219539e29587628c330e4c30c54e5826a14ec26b549f8b3a527a8c1c6ab0566460aa23c0350979388e711881a997f511c65f51cf823e1404263506d872e47448e7843520d9538e06a85c0a9c304cc17651ffa3fe1d5a75ac7351d69537e06f8492a9bb12d490745bb88de16eaa6dc0df092d53668fd929c8f4f0acc1a587a6a9af0acc5f254d5865e4dc2a69c4b50e4d5346960884ea99f0c9c935526f910e154a928c13d04760bb2786c50f1e1a49427dac39708ea143c9378fb4a99b150c7dd54cb8dba01640e754c9a1c6187aa63c32d0ec553161d786229b5721346d554c388d610a2a60c39724a152fe3539430a97b17eca1854bb8bf6188aa00c735280152de3509372a8df1a84313487da8de52da222c4a10826143c1cb8475098a1114434887ca4af0e5ca384e05a4ae1d5a654ce050d321a2c6544e059c0a1a3464a46dd8dba073aa5cc01f006a0ed2a5bd4b70b0215dc6fe54b79bfe15ec71f50a58bf6429270dcdb70b02371a65bc4131115326665b868b0d1a326265bce1b0d3232daa5acc210c9a2fd2682c7370e66341268acd150a1e33daa59c16509ed52c66c285151ad14cce680851319d9398624f8f449b8739849998dc329614f8e2bf93e29cc352d4a598e60a96b38d4724850d1b8d52ce28385131ba539866f485051cc152c671e85091b9d52be23594a4a95b17dc3548664a9571ca4973508981b616fc84454a980d6034406e8497080d47762ce86b108264772a53c0d1006d02e604780b899bb1d5c39b873519b948064218887240152961c38428a117104c8454c9f993e1a2c34686871941)) (q (ReplayFast.packedGroup 6 0x11c69998d1483e311c40f88237198d38d61d8955c9c3f16049114daf895a12c494a4d9b8c0208c43104d8b8d7609c26bfd48f1c6a39c2665d20b283e00da663c6a104530a8431082290bfa291265dc6012b1932ce25a839094ab1d3ca694a4584e20a82471c59f11c5266e11d8f4e84fb086494641f1ab321a8413e85011336520c9b9805f03e208cc0a084d701721c5c9a191f283e3266c13e850103e229146e141f1a9061a849b9805f1e2e0ed49a2939b005e07c2522c74b0d424dcc119948300be17ec1da8f2309ea50c431e84fb0d7e07a42df824d0ed2285616b90ac933709f428095990d42266c0a08f2109ae1c7478b8a1514aa0094522850b1481266e13e81fb133607f4a58956902664f4c68a873d221a20e441a882323f638fc2cc9587028a05bc8f5499b83fa565413e47e1aa4a141c2898d6a8fa716b47b7427d8d4209f40fd84711e2e266c0ff88e92b2606b4123c7e1048e1f4a4cdc6a11e2e1c6c310427d84fa07ec4cd8a158d4256640a080b9142a270c6594a1589b61c8450a4cb3876255741198f4f0312552250ac9c309b61894258920e93870ea425784da933728544cd8a55004a0d2c9ed93d31385111635d867c86cb1a643468d7e84fb0d940fd959908e21a84ac5827d290611149b9472f8e964fca222c23b0bf62954a518e1f249e3c8c7a683b5005e111482987692a761664825872f05ae0b841aa918c8e5f429489e835528ce1cbc7ac9526888b387c63b8cab197632146498ca319661cb41a284752a7621342cc8f0a84fb09f4ac5836514aa56640fd84710d42187c3138f230bfe180411d9107088a56942b8808f006d111670f8d9b088a495a13ec47103f60d94ac58cc714aa566435094a31c3e493c13e8f231996186c82987692a7615c42cc81e52096362c1a58daf26c654b41aa8f592b0a38fa6d7c59905624afca2687fb26da1704567952d19ed362e6d98d8b1b5e34a4a39872d068e4cda825c545209654b4170835528ce3cf43ea4ccbaaa656a213ed24f01260e1c21483b5241e4afc02e93d105de062413e4cc798ee32ac65d8c851996331c396857f068a1ce4358878311f2528c4264e1f9c3e39242c08e089c3f15fc2c28e1e9247452c491910091ef1a6423a85811f090d96238959906ca562c9f8823304765044abf88f70e4a0b6c17180b922a2073a47bc1330d423c8c238959920960d94ac593f1047608cc0fd94112afe02e40e782e9030a454492793d30e620d548ff86a711ed45460ec929522a216649b18f8f0b6a1a9c46e86f4aaff1a847a685ff220d4fc635093f10c41454694a920f097254ea883c42d0852569491e5105812655fa829c1332a8d412e0c49370a06f1da4ad3427da06e4544829827d220d40de81b82750502412a81bd03704f24412ad3d55b25dd568e8c4856f2b3b119c2e050898afe17421b2d59903f611c4350959d2b264afcad181ff0efa23cc1b286e928a50d96ac892cb228e422479195a7257e3bd439888d711c247ec41f836500664a54a9d85990f09451e09981ce86cb56a411d8233241e0ed4a0f861f0b7e0d92844c0cf058d0d9611991770ff608ec15890890a8a2b3c1b291471add56a631086270e4649441da55a38d42568aad3c0d1058d569609581a1039d568e21485ff1e9954c60d09530a5df12cc97755a1885e15baaced5992b39567e88b867cab3b17f43b386a10efa1ba4acdcf4d1e2956662c987790d42566463581010df556660fd925ca9bf034ca6f5597a65a31aaacad4b50a22144c5fd558bab163b1aac9c8e9058d564699682c6ab1f0d2c9b5558d8d42188295fc0d5058d091e95f824704f21f723e3c0470f8d481612d9204ab171a842fe8f4d2ac556260f19294aaff0e1c01b4d49aafe34cc2898d48aaff1444abf5583820e0522238c1fb08e1559638f94d4a94f1bcc24386ca9967328c6598cab2aca529a222cc27088a3172abbc38d084d495e65d834b24ad4cce999851521055376a6e952ca4af21f470f8de91c9239c434c9256a9bb55f4a6e54a79f6a324a71fc78524f238fa438c48102424b0443854938e4215c22a5c8291196152c19e51c78266062a788c72326e13a9e127928c88e33c44a4984710d4255dc753958300ae08cc046941f294e02ba753c4711d4d23de8b891c723723fcc8d9862b008203ac47b91c0ab0b23e4426868d18b955deac280572aee524c2389483157e02bc07a932d0de9561e28084fd1b85561623886a12b0718949f8c72329c1422638a872127e24222abbcf11292611c435085fd0c4a015cabb9562ab030d141b15577815e035421355638bfa1a84340821b2ae93c4623886a11e2155861a292f0aa5b0b5c9775503868e4bc2a49d4930e4608dca70549f87b64022844d23d211200daa0fc58f283d524e35084712a59507e25d81a125ce4c66a618570a5cf163ca9d856d0852068491e51db833e15b2222cc41180a111460b508399ce33b42888cf698d71becab086f2899b30146258475182d11c6350908326e611c43c682372ad6527a238c47104e603cc8df4471a1061a849b98059011a13342388c6b075246fc06882332a913d3e907956d23b531ae7a784cd08e2420c2fd86a126e608ccac183852ad64c645678c8d18f232246478c87192631bc39685110afe1a2c398834525cd133684185fb0d424dcc02c808d0a02) (q (ReplayFast.packedGroup 6 0x283a805c093011e25542b74fb1952e2bbc049802f003629e41dd839d08263fea4aac0d9019e00bc00d858b25ba125c1dd8406860b2554aeb8fe1060a1dec73e95e915f50c161829107159a023c7d8900b2c1a3fb2182c0d70e2e1c8431e83051fd9583e06b8305860a0d6ab06c0d714260d5c0ca8203127957a60488fd301264014330900d15de03648058e7f2bd229e4b098a5707323fe2aebc08f1f6202447e98093200a1f8c06c80d70e8a0ccc3af87770ef21e243c38e7d1cfe10bc80695d70ade583a4aac97f131a58344bc864701ae25541968fed299a0d62b09c02f003629e41dd841325ba2b32af4c02f0036122420595e9080d402e57780d901ae00bc00d8ae3201616fc96e8a7907762a5c1ce8ff8a017023c7d880932016575c2cf8acd156a58462598572ac1b023c7d880911fa6024c80287e301b2035cb06875f0eee1de43c487871cfe10bc2b7900d0cfe575cb07c6611589583606c802d14be1d2436582511f8b40343168fc48e171c641734619893a1c2c30c93bc8c8317ec320560b8d463d5ab04c12902aa148c0c556078d1616244264b3f9b0a160c59f4b8796ea15fc5c356058b0615fc5b756038122024c1c253d98d4a0ec49ec5601854203d405655ff8d0e52aaa89d5132b0157f61a78583109957ee2f7877b0de157e629285ad0bdd57de981803eabeb08242a2522d8ace48b20a5c107029557ce96a8882857b0af4acc55f1857a01e2af7c5c5092d211696a884481e310240788e989aa703a4acc84351aa5519e0769466a78737849e18dc881e303dc078840aab0b012cac255ed8e7a0d24955543d868a47bc1b08257287957ae05382a2aaf30d14908422384460b9a320d5c50c8145068bc856a8ff3007c3fc513b8d4a55e288ec6a50c41414e8298036a07f11bc8994007a276450488e8007207d57a61dd8531076d579e255927f8e9e49fa9d1c769274557962ce93c09e0b12ac78255e380ba1352af0c2d3067511163018444a93b043c089856ca77b165426d533789564ef2476c6bb11d947568c3862f224123f607280748dfb1a1c37e88a90cc6527437f93368dfb23f440e86fd0f051eae3d591eea28b1cb42c3884ca273475489c862b22894756317862d23a923ae36388eb0d91577eaee8c5318be190c62c55ddabba31443248c4cabbb19143278c5692e325c44c349919322038204ec03b0139576e0858148abb3042c0cd55d7a016153480255d588d64caaae9c547034d57468d0826a802b18bc00a55cf89ca145aae6c37d08ae0f32a52c4652949572e3518c9301363702954c089010e409a13ac089054a09d4954484b90961efaae4c6a50c3d571e5a8859d169d48560f49214ab8b088412655c38576570616b832300b60ba29f4d3e90d9156fe1c785710ada52bc311486d8c560f4c43686b8aabb1a74aae42fd80ca019c17e543b8d460a722d7c5af287615aa15cc0eb057201d2aded5af2ab64a32addc44f08fd4fc63c493f0a9cf1d1ca7355b98e321c8c3af87770c4123ee28588faab6f55b401b812705d156d69b29412ab670ccca1cc787287156c61938f70ab5f181431e427d864a0b5c13e8418ab5b04ec29c84d8871f1c842b68571071e530a8f3d1e70f0956ae3b4858f1ead53a62358426a9cb0d341b154378e4a1c6427c48938b56066c96d8892a7630b5ca7453318c0618e2984d4370d7a19ea923c4230ad52186191926a90130d24426478186460e5222dc05f220910661928ea68707227447c85cb0da61e02132c50729ca3bd2130c6911825028e343868b182902860ec808f02024c22005c1d9034900261be845700d2022c0e9924727620e0c9989341082a09840ca80a2800f1984154845b086a002c13c8009000e105c131880910c1002e21a82790cc20aa4077845b001602843db879d108209940ca841885370244046829b128556a60eb84e32b05569e22e9334ab4b11442729334ab33115c1be83caab0f04544e547cf807a1f3a1b7c36f0ef956161bc83d909860e7aabfc0f708ca02b40108426aabb17f433e517b8b1a45eaaaac85324820522aa9d3652b014bfe16992feaa9346443199186923315fc2c18918936b16044da547b8b2a04d4a3d55418a723d0254cc96d0b3e167454c4a41804a167c520553187564e32a43c57f0a22521aa96d12509d244b2a93c2d305f15496351878f05821bcaa72c8d910f24dfaa69c5fb00de5502a60c6a115c30eac91d406189be018454a850315c1525e1a6949683a311440e853f18e8e4fc2222c69b0889528e2ca94e4808b039c0224ebd8b023af23e9c58b0fa5527e2c795309b371a946cd4f658b1a3d92a39c74923f10a163468284878303dc1e0546787de010403a540980a249f2464c72b119140762e5901d0f094fce296840aa7e3149c3ae53d18b0a53029cdc13b26654d8e02e83b4a6b7058c16d82e8a68704049ad53338a6a4a2a92bc5830b99488e36586f0a41750246e685151c8947fe8ff8e910d2238ba8ffc6870d1638c28f5c59d24f1454606f86c6a21b19f43ff8640a20f023c04985708c7f18fca4f8ffea203057c18e4f0d8afe3c32829d55b2af9412e35f94309eb31c5c38c811c9e9f17fc1d4861e9c37163c70d4f0baaaa189a738c57928e1332e2c78cca9c7f07ac1ab4e1baa7615c43e481e501c1345670d857f0b0a36f2663c74d0c79) (ReplayFast.packedGroup 6 0x1aac7fb4439ac0603649fe83070d421b1a20dc62f08350c1e2fd87450c7a4a649b94249931a092421c830725c6580c06c80d701260234048802d011e1ddc3bc87890f0e0a7c21786c70ade4ff412886f909e226b44d991c913511be604895d715e60c1457c44f181220acc840917315b61674562443984924b8cb0180d901ae024c0468091011e282c18387770ef21e243c3829f085e28043638a0f132a15bc8479182849309244f482492c0628cc4e082d325622664346825b068e2864049808d01223c6c8229159067610e445c4307819e006c1834249811a024401f86a5053d008e12486f9131a033c00d80230f0e0c1e040854306661d92011d2e301b2035c01180cf003602044c8854310be4fc418383330f490c1e9f880cf003602042a180d901260244a8784f111d61d743bb867f060d217e06c80d70126023c42a950f0eba1de4ad048558126023c38b890d1003162c2b847a581261c5c047857314be1d1492683078d860c1a37cc249131a0f363a480cf003602042a194c6860f0c1c1e68a6b0c8629d21e6c093079a2b7c57c91dd15910f363218ad315d2422c55e430795e62b5c5788ac1211629b2182c6b122c1095611e8780849309244bf825504920c14315898d06561d24ad880d706ae03643648ff684ab09241828307083618bc57a86f9079a2bc406b835b04a90f3631789dd0e7a2b943958093012219fc34186850eee1dec390875f0eba441c53683cd15820cbc50385a50af628bc1a2933a8df3277439e80d90d4e1b24afb8a2f2a26281a20dc02d04a2035c1ad8fc0879b18bc5728093005e006c0488aa90f4a148452783b907b619447e88ffb20060aac22b837d0cc221b2183c715005a094406b835b04aa0c1c06c809301224c5a183caf10c5e3f0212ac0d90122196436582551f9e19847fb425581263fba124c0d713be09243a6835a849309541838249028a277c314830501ae024c1e686370e42180c27f835b05e2260c20d901109d2259a20dc08f0836198480b88cd1f6d106e048808f2bd23eaa1e6c3cd09e2277cb07841a89e303643bf43cd84aa0c1c124814513be0c1406b83cd0e4213fc1ad95b10c06024c5668afb156a13a4808841314f10f3631e89df2c1e3dc44c6425593be036406b80930122023c12a856f0ae61dec38b87210c6e18f41ad8e7f2c1a0d5a12ac9df079a095496e8769060a036406b80cf01260244047842f0b821dec3bc874b1cfa13c44aa84971cfe3e2c31d8a572c1e1d7a278c0d701220d6c1ab832b26062bbc54b8a7915f6284c4dd839d04b63f421e6c093011e162c2b887170e4218dc31e960f08361e341e6441b81b2024c0488e7f0eee0f363af898c84ab4b74017801b07750926314830501260234017801b049209547b98f9f060e151c96e83cd07763e6a1e6c37d08ae0f6c21b93b307990c1e12a830501b2035c017801b0b7e170c9f8874b060e200429285d707723e2c52b43078956147427d425593be036406b802f04aa1d2c27884ef060e16fc9f88acd0836200426a8f21242e1be2400ca9715de0c14017801b077629e4204839d14ae0f947ff441b8ef6164473e8fb115f50c1e06c80cf01260234017801b011e4b748c487d30ef20eec3ae8409152e2b8c53c8a570926143c836425581b2035c049802b011e058c2e085c30622162ca498cc68493277c0498091011e09247d58fd51f263f5c2a6841a849309544ef80d704920d6c04983071fc509264ef841b060a036406b802b0492104c40081630e9a0c1c188863b198e23ac3018f7115f5200642a841b81ae0d6c06c8093011e1d3418383110c76331c47587210ae63dc45664249860a0df422b89df0c52035c015841b1002105442e931f26a60f4c1e684df07b6058c178831104923f0a400c37d08ae18a406b802b011e21540b1885f1002215c1e683db1f5e1534800485586fa115c31480d7011e137c42a83d288370c141be845713be18a406b808f083628f41ea83cd10ab215495d885f06b528f6017801b076d217e178831104923ea42a68fca88370df422b80d7005e00ac00d841510ba4c7c9a983d3079a137c1ea83e502c60ee4178831125ba09247e4853b15990956314830501260234017801b011e3e447b98fa51f3e153422e81d506fa095415682a51f4e3e5420d841510ba217c98f87e507a60f3499384e107aa0f6c7bf8fa31f3613441dc441b9f4a024c7cf808f1f2215340468f73005e006c21a84371f423e6c3758a3d076e402c566425581263e7c1be808f1f22075422e854d011a3dcc314808304aa3e84762841b082a10dc51e96131f353b160ea845d10ba217c98f87e507a64c9c2708f7f02fa3e8a51ec74501263e7c0468f7301b2033c017801b086e3e6c1db83bb2a223b1424b49df860a26344ef843b1479095603480e904a94fc606c80d70b7e4fc42e14a3d8c52024c0478fef1f5a28f47cc88cd1fe928f60498fef011a3dd43a2802f00364fd43c4951124b21d741dc85d714794fd60498fef011a3dd406c802f03fe035c067801b011e10bc2df85c10ef24b743d28493077628f67f88f8b086a28f2466c1d3021613a4aaa88cc93bf1d1406c80cf0126023400d8091005a0cac193875f0eee1e1c73f82cf27ea0a7c4ef560d80361e0498182baabd3042c0a78fd68537260c14d825b1295575e4dc8af904b6)))) (q (q (ReplayFast.packedGroup 6 0x1ca4908465d93be195a2a5c65704ba151c0028729011a02440478833088a2ba412a8a2d0d8a276c39b854b0aea451c4aa454b940a0b4c1a291a51362031c158921106c21eac9b6865d0a9620da362ca050a8e0c9416b93d3125e25540ca86c484ab006c01682548d8b035c1ab8f1d29e22a9a32bc65704ba0014b0186c5256221b450989390e524f4c0fd896690db0974002960325624a444ad857b0e5221b44218899121a033c4a582cb119a096c4a148cd84ba104c0498091240e1b548a7486da5621be63d281fb12a20d144a546c5ac0609742a380d7019e024c04792b1027627144b082cd06a624344a586f910da1b145cb890b08260654877486d922a266237cc59501711b16049809104b625c49708a7484bb097496e896a84bb023404886c504ba4ac435189df018e0a844ad8833056208ac22288a714ce1be44bf834513fe24442c7886c914f15d448e886d826602e237cc0911066111400287291036229cabc89f714164394502425d819e1be400287e510da1e94163825c90db1ca409993d303fa297c4e9886d135248747508a2484bb1be43f280050126023c48e88eb1246269412e88cd124d2696049808f119a26a2491c08f144a287450c87d314d6288212ec8eb123a1f940028093011e0974466c58b245e15ba12eca63013609723b2c3251e3d09764ff86c5123a0014394881d0f86210c9a6808d01221d9412e91ef0512274c11588cc91d71be406b80cf0419233619289228ecb580c4e046f98fca1b14002880d138a1e3c3c093d3023e08ac3d2876504122474394884d11f2024c047873126721e0c2cc86a70de61dec350869b0ade1be455e4765901a4f4c3d2891d0f0208ac4e2811f0fca001400d802d056208f44dc89e311d626a44d18765119a26924f1d3d313ee27fc3b288cd13f526e6b0193d3158a2a3c3b288cd155923ae002872924091b164b580050e52035c06786c52c064ac447582cd12c20d4c4b3890d129625444a1897184b60244159914c92cf2a4c53a8a37141e278c57c89b90b0a0d1416991a492c3033c95882cd2c060234048832527a6258453a89392bae26e404d904292c30c940488951121a28bc159894b04b6452a486d603130523ae36292b12c06327c002880d138a1e049e9811f0eca259c3d28961119b1ca424f85071df2161c48647a592fe24441a3890a8ecb0b5c3b484b3214a09f2362c01b005a2804466876504ab203436282548ecb16144b888eb000a1ca4049808f0eca206c426889d0f4a295c2888a6d0b1e29f42cc8573093a12cc7a28eaf073a1cd45534a7da4ae172c23c893894db1614049808f0ade15c42cc849d0b963d1423c839d15d91e964b888eb000a1ca4049808f0b1615bc39894ec8ecb1e941a2876494af295c0024a6b8e6a4ba2533c6950d162ba252fc08d011e432a52dca5b0a0e14445514a5b94fa142c5424a5795be193c5694a4f81222a3c2228a8a9467127c28384c6945f4ac44a14a139372575c4d68a7494030014549864f151125c64b8800493d347d492f91ee938b21844064915922a28cc5128a19138a27a24efd30312a1277612d8f24938b096c4d649c18122111441949ad81260234048808f013641248138413032a282a4c8c78d1f6525fe1a6834f069227a4362899492ab4c1c493857b122d247648e858714b5247648e890d8b0a245a481c9832c0625e2475c6851cfa49d2466c00514ea193c53548ab87564cda44bc5910a623c9a436c86d14ce15dc531486d8af6160455c485f811a024474b48558a624a2a419d2ed00091f964e293108f4b0014516864f146d1d960028a050c9e283a37cc87d243a2a0456288ab14c51b1698192b10caf25e494780048b8712acad644f18126024404792e50ae61dec390868088370ccca7343cd8ed20c162c5877c859f49842ab428584b60c1212fc7190e4618da124c03b0cae23f444b87b482171a4c41940c7811a0244963400787d23a7a002c007131a031c01180c702161d2419380050ebd042e19980d7018e0d64002875f0e8e215406b80d90b860d644b593eb12cd001600280d901ae033c049808d0122023c3bb87790f121e1c73f842f059e19fc2b7829f019e0b3c4a8894b128613c44c340c78656203204cc25b1425008e06b83568013160c1a49210800f0364048802d0046580c00480c7049e001ca758afb15ea284c95889bb04b61b2c1244007818e02640048023131a1d248fc83cd01b2580c362802d049e0364067849712fe001c0858fcc84bb27fc12d8ac4800f0244124809322720234047862d0c56001c8644249849218b43159114849345943179118821718bc806409980120924a758023019e0ac400482490132031c57a80232c062bec350802d049e0364048878f2606284c4dd834704b6042c91186b124320a12124c0cf059e0cac4c640c78046002492580c729d62632063d60301b21b1a04cd2b1058d002600480c70131042e7e9862f1f79031e95880228133033c40682c68013002406b835a8013008cb018093011a020c048808f0492106c4818afb0876284c7f68fad1f9e3dd47f78fd91f32097412d825f01ce115c1be81d30216002406392d308261f9404c819a8873160c7c2441b80460924b0180d908721b2c20d86f90f0e1a84379441b8046580c06c86cb005a094420d8fc48df303643658af315e2) (q (ReplayFast.packedGroup 6 0x4e7c8cc413f827e04b4885478b8f163e2a401c13b14e905a6290816910053f8e2cf901c9faf1a8c03b4fd58b3e3a3a7e6c59f26753f2e9be8f8c9f931cd4a434fc5895a51ea275c57f09d53f0e09c83ad09b125c62fd89710c6d3f063968ef89f7b1cec9ca93650f093ede29984d69f670e9426a4fb18afa06549374faf8e965062460c78311821b827d6c74b1f5712ac27a4e8d9d1a504a7d4c46922853a3e93c8e8da6ca53921f7c3ef23ad29f63c78a7c8483090474786b11d21090635586ad1d190536072803b00e61eb497a92d5010a018c0eb845d063e13a497d8013029a09041e94fa78d121a5c6414fa5864a56dc09b926a9c37386c21080e112a316dc4a84fa3869e026c2c4920305153e86301860704e13e7e34c95fc9f371b2433d4f9581124d527c9c5e911b90896112831c9f230c9c1ca4f8b86623dfe17387190ec13dce299924c82d312ac790816909f53dc616b94dc9ebf49cc17c49d38d3a274a465c2d311953d5613e87809e97140c9ef484b808e0e7c425809e9e4b17c4382929d0cf93c7e77a88e1107e560278dc50b1f19283e2818a0e84ef06cc13b4b2f8b0a4cea58ec78f15c91b9637486e50ef9154e94488f9105222242a9833c96372cbc58e834516352cbe1a58347165d3b2e1a7834918ed3b163968f549d4306940d581e50ad53a7e74f8c0f236a3a7c1cb8bfc9d3f430c8da4e9781f23bfa05dc84f0f5e0f2c05d80748f9f04243e741cf80b6015c0e74e7f8226505a332c665256a0cea73ac2d7142a53f272ac6a3274539268a091889b073b84ae44cc7846e55620d3c10f034d2e1e08781aa94e308dc3bd8a711e960bb25b6c4bb0972483a5a7c78d15c92be6ab681ff0e4d2bd629684fa95e71a04578c46d26552bbe1a494aa95db506c73a4ae98d3623b499e844495cb1d9c7af4adf8a861d243b14adb8f1e1a8c7654ad7aada0bb2569d2970c452b262fd94c4958b57043c042eb85ae0c9409b82ea95830b5c1928f1c957b16243b74aa782b614a4551824b15522a9c55cc4b509f52aa61928394954f0c945548aa6955b181431b4aa980b601440c54aa7806e049c9514aa385ae0c949464a938606092c97b81ff2afa25fa547c2d70f020c8c1ba91e506312a2e2c38b4e9513024c235911e950b1ddc1ba4a818da61b548bf431b8e2e1c9418d4a7d85820dd21f7c96707de40224fbc06f13ed29d62918f2094e30ea41d884d32ab129b616d812b1e71299e1a7869916d9298e1a7869901361624a214a5f8d0e52b252bc3ab09b21c849c64a4f8d4a189251bc6a72ab928be3298d54945b1f440914a29a76e56fa512c2fb09c649e2510c25b05a60d1c19d4a1d8d4e51641b04a198a0e283a509c59509ae0ffc9de4a0f893e0e742c284c49417007409586dc940f08d40a182ec940b2e1c2c385831c91280655f8021286527fe94c8861058d266636186c908da1a021b5d01b13320dac80c4999a03626641ab49fb8bb227224fbc21912fd27c628585111b05278e233909693bf096c5e349ddab8a4a64150422d87f217241164225844a093a4edc46d01f5274e2fe8624939311ac91649c188d6159c21349a5934a05224dcc74d049618e24dbc87508f926ce10d93a693630f5c73d49a98c92146a4d2d2c5277d1eae1a287aa93471dec37d499983ba406a4cac7df10ae0f424c1c62b07d257c41e8411780de0c3c393838b022e47cc25e437b889e0dec20b47c58dae1f1207dc06b01f603824bfc38b216d25c623786c683330ab413181990d71091672a824492cf259c7ff83e323a1259e1eb83dd2025258663e8c7f0a2232124adc4530f2d25560ac818a92a3163c8ed4939803e02b2497c05f0775249e0728a28924710c4add491d8a22310a48bcbf5122b14445fd491181da0fe4116c22d090124369c7847e88730d3421c490b8d764cc2484c013079523ae2f288dc8abb07942ae92cc919b15fc2c18b08914f1ce4a89486d8b7e4b940704833869a0d1459847a5a72a2f1a37cc695190d19761a5834d163d195e07d855b80a602021f6c3ed23ad15267a683b28537156caea425d84664eda00dc5870b12380a002c94b0536195c002801b04ba0d1c30680d70126024404789030d1a096c1ab915921a215242a693388caf28bc00d429b8cae006cb01825d000a1ca4981803f138a4f4c09d87a5053626dc485899513462e5c0ca84a10a971a2c900429b8cae4c0c00d803f27a6271409d891d0f4a0a6c12e80050e521974346854b140e2444a4189f10726104c5b6465d8cae4c0c00d803f27a6271409d891d0f4a047c14d960304ba00143948a4f15e21284a4187e510a20e4c9fd454b84b6195c981803f27a60ca412e80930122023c8aa90cf0826065448b429b8036001432b829b26061be44a1860d120609744ad84130d1617dc453872913ba252a14dc01b12a20a6c1a58a2e8537001400d860d120609744ad84130d16229c394945484ab12aca40401b803609544a8401b84ba195c002854b114e191432e88cd0e52033c00d8091005a0d744198943047a0b1c222834b1306210c9a6889912960a6c436833f27a6065448448a78a8e229a466c0910d121a5c4db8445136521b6538825b23de272232ec65d0cae1a8c12e8547011a024414f82b110da229e453930112a921b62a580050122195c419844513061a244a583450d8b) (ReplayFast.packedGroup 6 0x414c16d877b006e4f947a78d54966f08ec11a805f00ae34f46aa8c73277a0e6459b809b20ad4b167e195b7074a4b12998c2d924c93d9e1d585370eba1ddc3bc8f66a653165426e53278e2a1c5c29b8f02a62f1bc4988d44d0de54c2630082190c4122ee21a88baa60f013c04051818da61b7c8c051d985d602028e9c72505d947468e8951b23b231428e8cc5f23a630121f6c3db07d947368e883e123994bee59e81951ad9045e187815b2576045a817c085011640ba2b1c56308d655da4cac99502911bf635586fca5ef117c1e84a558e9e13ec98d871d0e4a2952977c72b0e5a3932976c2b315f94bae35182f4a5d314c42c884dca0a747cc26d4a5594aa414a8ddd1bb09d2138c8dc51bba37613948e252e38e9a4b4a970c13909b14b4e16b92eaa5a3059c95152c78986012c1d150ab89c242aa95dc76925754b168f995aca5771c9c954c4bb25514abe8a584b528154aa625c8036a53b1444612438d871a285294bc5070a2230aa948d29902f24a8a947c34d11e148c662f8ba905662fc2133c0430362099a8fec4550dae12028f0c0ff06da0b328e4c4b304fe1d1c2d6816f09f146660ef85eea32b1604a3b4e519c763a1473585031ca1462e741859f1cc945f610a82ab04c545b634f860b04d219f28abd1c916ca160c70e411d89760472874d2312a4142be2718ffca11b078c388449981a6037c24c505b885608148a14f47a3ea47f4a094e97963219145894c8d8a2614446464d43834616dc7b74ca58b1216145a54c718a1a144c6524a7780a60eea278c4b309f1019e38b87150ada1dec33e4017831a005c0334221a87e161c2c28b6680cf061c0b68179030a03e40ee806b14ee08341b680671d2e038404992e509e21dec2e0931b0d01019e210835b00ce15c42b9877b08de19fc33d87230e2a182408e82210639019e210806b0e4212ec25c8fef0442019c3bd8680844308843ff923d0d3e01349fc4a7783ba08241ab47c590120d3c638479588aa1f1200bc18d00d603e400b87948f73478436a917c8f2b163c03381dd22864b94101835680cf0364210856f0ae23a4c3908682802f163c07c806b01223a5c210856f0ae23a4c390867b0d3e4ca40bc86dc80174234947800b0f3e43a4036926b05de0ba421d821d05b6005c8b6938b222e4a6482d91572252010c0d8821500ce1e541bb803700be46541bc91988f2b04240438794802f0ba4177800b24d610ec947879f21d201b48468f47046a4a64ab6912906ee1ee400b80eb02da3f923dcd28f211a010c82d92972881005e03382730212021c6a1905b0522455c10a8a77002e1ebc0c987b902424a447f24d43821206c46a14f4785d2002c38c872505de4234947879f21d204247a3929d2ba2416c8ab80430362039c13c8d4280174a3c00580f328820bba005c2ef211a416c02190af020e4a3c954827305d20b6c00590e90362462c8b680e71a854aa6954916d23174b448c552a9a21e416c846928f22ae4aa40d890e90016046417452a984f2039c8468043215e041c6a1529da51e015c055929781a649ac1ad918aa52306bc47351dd87ba4772947d26b03f61ec48c5528387d24662089c72705d2044c4bf527d81120a94992527b97722f0c2888bb2a3bb39ec02095f0a08f022404290469e33450478c9598a2f31a948ee8d9b21c523be47793d68abb046c8bc855d09ad42d627084e3216949d638c87230c71330e93a8e270d32330a93ac6970d2a328a939c6970d2a2e5a937c69110853ed62ce8fb49ebf3d7c1b1448b9052222419e870f091549869308efca45f4a0c7c1522d88d2126290ec0f90359485e2ce8552a40f11b42135205a6ca4a228eed1dd0c3d480e6a286951ab9480612b8444a3f352345f451dd9dc208e431351db9b3653222a9c1950afa154a3edc7db25e5475e2c188f0a397210c99d934d0e12405a8e4c5810b122e128dad145113a11d428785d096871c8c1124b3f967e161c2bf8b42a34b303c3478c14a313196c1315183a7ce367a8bfc6790e4d45ce2598f6f22cb1e7c27b51618e3213ea180c30106a945661ff931a8fb7197c3e9433ba5e20cec7fe87db2221455638c871f0e4a46841384ea19d4215c28a7c59d11e9453661b859f185104e60948139006d3ea60808fa889d71414275514b8e962bd22d7c58b0b5d451e34d9308a03300c480c4eb78b063ada8a0c45727510dee218837a9f6f16447db4fc38a723f0a72ac78f1ca92b7e1968ade9d2f01ac74b49b188a226c289cc74b1559447e148927a93b7024c4ed4247a5b2091a88cc2c1287523f601d88fca22b148caf351078e9656ba872c4e12b4d3b5e2c68ed6970f070c5c34ea58d3a3a92476c69b11d9432e04292a883c3078495750c982024d140028fa8a18703dc74c50b780d65022847c72d2801205e3968816a1031a6caba506d8d462912813d3a12a71206623788189c471a5471147a78d261e9a80dc76d27b5406600e941e9f6b15fc7da5017868a0cf2809c76925dd40463a7952e9dcb160477242dd85ba5242805c6a128a54026329942a9ba337442cf8ddaa00f17248c5500181e63a627f4c0f31fd13ffe02d927c9ffb074caed409d84f202727fcc6771d853fbe38b93a492cf1a8435f945287df0fbc4b383e707be0f647fe43ef87de3fbc1f983eb200d3fbe8e583f91ff10fbe1f791cc9f17))) (q (ReplayFast.packedGroup 6 0x37ba145c0192552491c01b41b3803206ca068c5011e821f82035c2b31729018600c813d2ae100a63c69448804b040c7804019804a00641988019126200a42a1802524c600648598a4112d900a600c922b0049009e1bc839e803326240128019101a24c44b6806b12ba1444013895326ee2b3a013c025101a0cbc49b893112da2464035840b08e6018200cc029004a0344280832f126e504449884c70a5a25b448c895d12c6241424f87350032009c165806d846e1a944954027804a00a415882c10d4225044ab892b069e1a6404d822b05163abc4084019804a24dc48287290052006401389750c9e26141608941047a0d3c34b8f37023e3be2014d411004a0cbc0148989126225b42398937098e23344ae851100c214b44b187350936167c2e5406180da01ac204818b0726047c7ce402980d65044014853f081500a60359411081650442968963282229341c9850112da009449b8539119a25740308879113a00a44ab8a53130a167c4da4a538f1e3d4a014c02900320eea526d41100d6101a524d19b225618cc8d549f98e4a4582121c24305d925ee0a08ed30e4a4ef24a6c1411da61c9426b49458b06381249dc3491f61247e48f82ec926f07ec012493184120092030c06126fd247e392928a8bbf3c8c79745d38a8e109a121c72509b503760a0932880df1a7c3be402581ba0c94012895301ba090c2ef806f05ca25741d5891e80df0374199806f1311036e8dd90bc80df006401385df047a0374172824312622574351934501b6034429c8f410ba626444b6820d24ce1c5c3908a9900de2a94a4a850b1f9501be03786450c7a25ea498c9311309247ea5092e92449177e121895d0bbe036c068813b041a474c99945df8bbe090c4ae45df8a72174693387251da5090e48f81fd01ba2514121873712da15fc288875711be22840c485d108e6177a498c64f12e9247e4a2806d1276090c4fc8a49129a24dc48f852d2636424c3248930929b2534280806d130a258c324931b212625ea4a6c94d069a47d4470883f06c12926121893b128a292428391f511b221e44b6857f26fe0e4ca544a498486141c4fc893b0a7e4f1c06d835922e12846342862093f32514121894d127624141a6806d13f2141c1b1883523f6504c93c86d50b324ee455749f9929a27ce1a693da816f02dc03a4243848626224e2c6a71e8d24ee4a280dd129a0ccc49d8501131247d4470883f29ca241249dc5df09124892308c51124664f8a2efc06b0815090e19980dc829b18447a240dd8486253406e814d1276177c4b68a7b1e36238441f958113e5177e0a6941101b6034429685df0266083249dd41101b6034429c85df026a083206ec2432822037454a84c78a7204ec2ef4243a82203744a6806d0486131c29f85df023e04cc49d834d0b0e2714250849f15962acc2d693b8938b0d8c035883710f2541c26444c7929a0374121941101b601b4035896d244a4f4c099818b0a0214b4508835315660d14854918706c613a45244243898e25b40a6d535282214fc2ef8133282201bc036806b048642a48c391211fba03c420590551d2a05348c744c7898e17149e99224898f14444a69411098e29344e2875711c220fcac089f8949b14442bf806d0a5a4ee42ef8599023e4c3a263c49f0afe14447c688d910f2131c9bf804b11be228426f85c501b603440368a530ba22934a3387af258208340d781970242041c084901f038a427a529c9c5290d2936036806b1f2e13a47f0454f8282153c9de4a499eba49b23bfc58704c903769a480dd01b60344036806b0a86471c37740dd81b60d6401280dd00de2924a69877e81bb01bc06e802514a61e1c3af87450eff475452640dd8d9a037401286431499037606e806f0e8a1dfa525c59114952cde2c885ee93d746ec85d49cd827641aa4e2c7350e6e2732267c34706922ca219acb37138a499416d8725266204ec79b832f066a136c02f8037138617e219acb37101a14e4280813b24ca1c944f58719066a1c8c38f832f24d64cc479b877b0aea16542c684cf0c3e08f40108c751a7a32fc829929f20af3014629864718b1414e1a3834915f934f669e842708da09ac33e4b3782760cbc9358f3724ca1c6419a880d0a7208dc59b8a7d23a131d639187190e3e1c94990863c938b04ec4e2480d82760cbc93585df101a31d22efc06b0bbd31d609d8f3724ca1c9426c805f065e0b6c38c833524d64cc49628037075231d48e84d5580be17e269fc34706922c7a69ed5d10d0131d602f823d14fa2cde0f9835a93d708249328725027627ac26d877b0e46187c932872513d656b438c833517b628be5e3865317a527ae9328719066a2f6c197813b1e6e4cc493287250e3e1c6416d894b00be27ac1d28bc7145e0cbc09d8f3724d62cdc11b851518ea1cdc3ab88df1142194c72b8d3e98eb194c6694b3782763cdc02f8a2f065e252c932871905b61c7c3929331166e31d44f5c037004a27aa63ac39324ca1c6419a83a5075234fc0fd8c751a6a357c23a8b390e5245ba4f5c037216e01b44f5853903152cde09d8f372662017c9f24a2fa66228bc09d8f37065e499439282db12da252c02f8037075235549628d330e320cd43298d56945f0cbc932872512da252c38c83351aae4b146998b3726b228ba59bc32f12da04ec79b92650e4a252c9628d33166e) (q (ReplayFast.packedGroup 6 0x205c5958ce722f233443948507238e33a46758ce5094206542a5864519e633c4155c74b15d1034636891d110660aac46980d10fa614043ed82d3112a35c459e8d6f23d2160c6b9489596a20b4c39b836328f228e47af88370c8a138c6e947db90661ca469a8d21166234cc69591d68fa720cc77a88f51ad6236446b88e11052489441f92f12b8e0654ac08d6c81a3234c419872919ae14043e988951ae22cf45a685990aa635b43ed813b01a12d362c8878d0bde359c86e869523a635b244ac5c516a2225416985010e6e51e4a898a391ebe19142cc86a7028a138c11f8b5521d22d325a8c82723e637723e9c8331a4234d4a3c87d30b3231bc5a84cd790663bd446c88d7105235ac91292f127b64bea469ccef19a22cac66b95810e5220dc67286950b122022155c6d110660aac5d788d31a92370ca5893c309be46225f6d4631695234e280883317da0b4c91a8deb11a635a43f085871ae735cc34a8d669ae71ca432291bb1ae5234e2e2889585a61cdc1b194792a2628e44138f5f106e191423084e311a6065441485ab2bc222549a991109bd714046e48d710a0e3754169873728f2544c51c8f5f0c5a16643538145047e43a46f5523596962d4c59e850723130b4c39b836314723d7c41b86451ba720a419d4bed90661ca469a8d2d1a422cc42c387d39a5623c2155c6d11066374c39b87d30eae236446b8829103e4f846b582d325e2578492482f9042a0aac92393db0e6e1d5c46c8729167a2cfc6b48aef119205348c48bed1ff935ae41993db1a411f4e6e988331dea2364414923525e2491c9ed818d0e522cf46b481950b0e35b40a687d31ad5491e9ed8d70a46b20cc69a8d2d16624514695c6951a55374e6778cd11656339c3988587102f205c57746d183f61b42676c34711912456211867a8da31b4448a81fd19da35bc47d92691ad533b667692351e3d37466e8859d0b4a374a91ac501026a4ca493384b10e4a1c8438e87170b2a4c044a689f72a3933b66f088fb2915245636881fd1a6623ec9348d2e8da31b4439b8bc703fa33b448a94b11ade41f43ab88fb0b32167446c8d6b1ada20a4841c58f25fe3dba48acbf5122a4f6a6dec6951b7933b61a28bdc8da347446778cd10da207f467688fb24d233a2368ccd70da2420c78f48178d2a3392368cce719ae0d14394878d0b262b9467986890da21da45418c6519ca4b0c2c2840f0d5e205a368c68919ce1ca467586d119c948ce91288430b0627346f45225a3f64d3493c859923b64bc2907c59d271147cea3c88270b32476e0c6917aa343377c93491a10aee07f46f44eab84563aac875840f1d41474e0ca857d24a9473eae2863aa38f14042388ce90b1616b48b94ca5994a36da8bcccd106922caa6eed4291bb924164829179169546ee39e884d2676208447c859905f20bec3c1823f028a1a9c87451a19bbe509c6ec509fa13e2d2a8bcc5870afa3712360c6c101c1450e12d9142a2c7468413751618af636f28a1c413094e0654a0e8556a27b4a942c08dc0a267017c4c44eb5832a3ad2886c3251a61442e09d87649a6304ec935493b894e24ea5a8cb310afa34c25a4cb490b12160c6de4b4996a216045a4424389b6090c25884af046a25761178036906720cc4ae8d20a20b14d410650e38b2a3d0426b84b12a8d42f600f826aa16708bc4c44ed78b2a05044a693292516017c96f4c6fa90a3b5a3d5c25b0f550b361668d21069631ba854c2e11aa9427e5ac85071699045e10580e08033006408b4a5580322952849c0192575416e00c92a8a0ab0064970503f80324aba81bc01920b50cd600c83349fff00647ff41138032044a09cc0190271407e00c91789f9700648ed413f803204fa70dc0191c353ea600c8fa89f4b00647d24277803209da663c019198d29c600c8a70954f00645534ad780322b5a5b6c01916d9360e00c8d82951300645444a9380322a4a73fc0191cfd3ec600c910a9f3b0064a7f4f97803256f257cc01915f139d600c8e74828f00640a34f7180324c2a4bfc01912fd116e00c845a9ebb00648a14f01803255ea770c0191dc121b600c886c9dff00649a140a18032028277cc0192b6d3b4e00c903e999700646654eb1803254f2757c0192ae53a7600c91049d2b006481b499b8032266a749c0191ee1391e00c956c9c6b006471a4d3d8032556263cc0192ab52b2e00c913c956700648714aaf80323bfa552c01922652a6600c9162952b00647584a8b80323a7253dc0191d25031600c80c4949b006492d4a41803248d2468c01911a1274e00c920e81c3006407044838032120a01bc019006d262600c91f2930b0064723497582162e5215ac2b51801197632e8b3d069e31e24b6c40f0ae5258e1a394aa92bb0d141a48b3c8df31a5c37c49578b0e16145a448179036210c43d934d102e359c6ba8a191ad5205e40b825b23de33dc6728a1919d1205e6df8df71432375a307c5870afe2d420a6c735093e0b4c0a6860f0c26205a4a9cf450e0e52aa4a0cd491a7124de39b94aa9263103c47649198c064432482c5791515233694291cf299d2276115825b115d20461a282d30e6e549c847833b05f51d563228bfe8da317d420984a1073a16141a28f450a964eb43aa86d08b9700c4a2342cd868e0d1463c40b38166417402b89d281eb03d416644c78276136a24dcdcf2a16) (ReplayFast.packedGroup 6 0x169459a480ba842310a3edc7d3076d18d66ea85071b910ede5fb850717e90c3e1a68b1a82c305843079139000a2a8c1258fa482c30014280830f0fb60edc25582d70c6a058440c858d1e82404c404812f1f6118d6255874d09e90ede18787db0a02055c89c800505ae18d41db812f1f6226e401b43b789560edc26c46358956281c404877b0ef24c5a187c74d000a2a9a0b0c63525fa0584187901325f12026af184d68fb7245c3e9c6530a26307a3c9c7310aee167470246f98ef61de437946d99ffe136a368c6bf0c751b3e28a86531cb1154e0f580e082af1d4caef86cf02ae1d4c2a946cf82ae1d4c8e8874f02b60b76296914b282a4c6c259863727262b020abc7532bbe1b3c104875302ae193c5f78c3323a21b3c394800527a62c5c3688c2505ba04ec61f8bd90b4a1b62368c49f0c9e4f4c58b85870a0e0d34a3a8c148d9f1d4c8e886cf02ae193c3948c4918661b44612853902762f647a086d90b3630fa36cc5391e82305461f869512751b460ab850b0e6a160c32787290eae1dfc46c861310122f62367c1570c9e4f4c58b42158b3e3f220abc753042a154c0ab45b382be29522a9d1d109070014a0a85b30b620384241807f27e512e634c8fa282af57740ab82090429055e61693d317d22c440ab8c390b4a2f4c1a6855282af00143b482d702ae092c7d284b92159055e19282d70e9a0c6418e815706ad0b763b4853f095a41ac7b282dd074a04e208ec1a1023908569e982148707167c39483828ccb16042bf8e008c1f1a9c9f0448ba0b639d21c1c3830916213210acc43042a3a1c10a8b110c1e35741a485830e52202441b86652b02369a332c861023e4a7c7738501101a392a307cb110b061ca411f8bd30692183c8eb8be88c1f218408f929f1dce14044068c1e8aa3054c0c5451d8b3e408a245c6d90d9e509212ac59f0a163e3a10ac51d042a310ca2783350e52183c245825516722d142a88b2484ab0b5c12a448b8c921ca46d18cbd0aa2356212ac7670e9a180c12a8727095a122a307c7291aba369c5c58cc12b0220dc7cf8e24842b310c10a851d18861d4c3c9869f0ece0b5caee8b112746180c12a848a8a3b14743078c430cca218408f8ba1183e2f4c1a386931dcd1996b028d5d1716392c66087310a222bbc30cc6991c49183e28e8c43042b1d9c00282d70f022b1443095dd162208bc3a68603042a424c24545518d260accabc451d9886307c5f48bd30a223c7a245cbd3185a3ad461c446185ae4a8c19288d105cd08fe3438c4e842b39fca404199896a3e720c8c9571949051623c916e80ef47440338def19ee34e4395814500ee2d641a481911bd2160c0cc81bb1bbe39549128c930d2e210a0ddc34923d616740ca848b11f106668e880671bde33dc69c814500ee2d640c88de91b9e0b4c11f8ddf0b060d24395873d0332324c37c8fcd10864cec6ec934d0b3212cc978950b1b8206344b68a6683331cac6e086952bda1a9ca9241919bde34e40c88b590332377c72a8c930d2e12b43b4859106923aa45a795cb1bee096caf0882d0f8622a4755828883330d242be819525e220bc3f7819929e237620ccd2f3023e06ea0c8cb591b9e06646ef858b0ed2161c1a4878f05a6064475493cd169e572ca858dc1192637dc12d85f52bc2199441686a70f8621a4143945b089506661a482d30e561cf40ca84a125e220ac41788ad111e17cc2fa82151d4501de8e8814500ce37bc67b8d39033237a43c782d30e5611846e7859515ca37dc03b8ddf1caa44f4649407788c2373c2ca8ae51bee17d4344814105a61cac39e857723d6167495288f923ce324c45286a300ee186438f8ed488c30b4c11f8ddf0ed2163c57293cd1bee251c649423f8e561cf48f5859d094223e48f388890be617d42a882159be624c46fb4199840605160338d391bde35d40a28de903322d641a2872b0322475a0ccc067028a37a46ba8d391bde1cac67b81991b9e06446ba8d39068a33dc8f991a083331cac2bf8191068a1cf49078fcd10864cec6ef8dd9269a1664841414580ce37bc0c88d751a720d143958cf703fa2d648e981451bbe48cc6e741918d2a37020a2c5870e564a3a068c5990289019e068833500cd051625592f30a3a52ca033c7d301a21b440338145178e08249e1821505a61cdc39481990322208447c82f90c8a1e0c11f84611b95139e1a4921683330b4c39b87290a22066441088f905f219143c1823f1bc61186353863a833336f4404419190121a546db414d8ed2162c754414584122fb2033c7d30e6e034436891d10d9a3bd446c88d7105247ec40f87db178e0b4c83e834927c2492417c859925e257840a28191029a019c0cc82158c1e160c6e34199842a11840eb87370e522bbc676868922fa066440385f31b62232c273814880cf20a41a495e104ae4bc40c686a71b9237846ee914526d2196c6ea8ded0966019c27f414d9dea236441483492bc2095c9788195031a0b4c46b881f0e6e0be411f907d27c2118492481d70b3247ec39485c5102e05342c5856d093a1c5c39088cb0c7a17cc2fa8df10d363c920a6c3490e6e1ca44828dc515de33b40a6868922fa16ac442880a902f0d246e48ddd228a1da42c586851d511f6e77a88d916a62cc49f086a72a4a2d2c69f8b1f12ae23223e9d1d101a21b4467783351656339c2c3873119a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x356691d83a7296e35260028ac09a6b4a4499f49f193e2363c2838d8493ff32642888ca8928b1a8479184fa834b1a849c68dad0c41053e0a7875302ae07c40d28d492bce34d4398875711be22844ff91151289352639885010a461d5c4a288df114227fe5828bf713fe2fea69accef17ee142c5fd4cef8a2a0c0a4a2c7310c9a0c0c6778c2f1626167c4a241a5864a0692695d4df250d1f9ea20829e834b055c00281a502a61f9c770823b05d51f9e93581570d421d4c0a78f230fce0694aca81670fe60c348c64cd1972a2c145318bf2834b1d4c0ab814f034a1a843f3959503e21cc4672938d0c4252e413e824f062e34ac3fd92190dea1a9c6684d2b83ba08340808acf17ee2fec1428bf48fcf1a842a282d70fcd34863c08861025e274a677c64d060611d460841a5829e1d4c0ab81f119de0692679cf4f000a187c390860120a933be0b28860834b0cd40d24ce58e4633920d2c6a106523d543c780051e462b143c0886105ae049c15f8ee122ee1c4c7a683170efa0d442cb81a50ae628e4aab8a408ccb2fcc5ff8c010cca2fe2676c0050c4e18841d88ee099d704341764ce58e2a0afa66bc9d30bfe3a4a668c7531b864f825b1c15313a5294e90c87fb14a52ba67868c2e958308cc7d24a7d800a549456d8fa914f90afe15f831c93ff167c92b47f78c0204e23f3cea726124a32181c64d18890afe984824e829f1d4c0ab81f10d42520ca5b814f0033017c2fd874d000a00647a7863d18f2092c0f48037131204e49ea82be8033017c2fd874d000a52e41da8f230a8a370c99f92910fe6429491380190606062a3f1c0d501be08320a7c74d02b6053c255852309f5053e0ad875302ae053c3508f2325fa3cc471f8ac08fb317ec0028e928623056c3a68f1d15260c820a7d483296e017c2fd874d0c521a84178800513fe2d8c7a7863d18f2092c94887db03d200dc57485b9293607fc3f381050fee0c443f1814f0fb12d8ea4194b700be1d3435080051e46493c2a28dc3267e4a443f98e7493ff520ca5b805f0e9a1a8400283291f2e092c94889ff1e9e582401b49ffa96e0ca43a680052906017c7cb92910bf626e43c783b511ba3d4c56d82c513fe0c249134b4b86960d345924b33893e51d24abc58516c51996345841328a90a1e2bf85811c050a162cf857f20450586002866482af0584142895702ae1a9c0fe8b330e620a1a599c7310ea61ca43228e9716a62f5460883490b124aaa332c6a3152a1bea142c2850e62255c0ab86a7050f2f4ca898be8850b1cc44ab81570d4e05843228bd517d60d143c191fb0e522d2c5a9884282af05843aa895702ae199424480290dea1a1434d86a3257a0ac4ac9828717a63134627828517410a1e394864518222f545f58c5517464e541a2921104b620dc8ad880f087e0a1a004c729166600245e9957917d100263a987290c8a53cc74b8bd500122faa332c1570cca1bd415893d302c21d544ab8cd7188633943a7815b0a5a33445e98be9240a5602672ccd7194a30b45e98fbd17d1335e3a987290c8a53cc74b8bd517d62d4c0044665a7a605843aa847312ae1cc46498c4311f630b43a7815b0a5a334488a866499a316642ce84f11871324e3a987290c8a53cc74b8b5317aa2fac1a491d68ccb19946494ca5994a310c2cf8c2c994b53cc2cf89509927324ca798c6f1c09324e6218e0518e7144460f4c6f8c8a53cc636c511184119965a5866518852c6e58d830f06920d3c6364bed8ae610a41738b8b806a008411e4b538c8a1a546084b4d8b12380259ec7290c8a53cc5c58bd5174630ec3988347241d255e19a8157000a2b143c0886116a62cf44ab8adb047a00d45a64b3d865229f459e4b8b8c8a1a5c5d14b5382c21d525a8d17b08d62caa5a6c3bb080a06042034b4b8c8a53cc2c08c10967b0c8c3c088612b86059418b4b33a89e19148ca8c1092a319146174833896625423aad0090eaa40245fe4161966605840028833166b07cc77f483382c2055ca9288329667055c0b08b3306a22cd435f8adb10672b143c082bb10652cd6002820501c12cce3a6816102ae2b6c16b83230f02570c18c4b2b895a1634750810f0ae12c7e16286fa955b0014070490b888a1aec48595250ffd2a9e2bc85851815292e2bf8585181928e606994e293731afc31b496d8d361aec378495786a224ea0b0d10d02c1251e50390b2922f1e3452547db8ed212b439344dd884a091a16ec7290f0623e4480884d107e0d845f18255230504fe390813f142507a64c48f00809f0eb4206804f09b905860b0815705ba245c0f481eb000a1f6c35f89468fb707a40f589570fb61b424abc005128d07a619282d70e9a0014969831903d2251c35f87da928f1704103c20701c1245e0ab816105ba245c4a3815702c20b7448b860f10671d3400288330c71251e30787db84961d343ed493b890a123407049318afe167c394933a81e305fc07848d38f1a14fc46949178a02232c3c6848911a7120c35f95fa91974a5c46548d1aa0a390a465cc190a163072464ce332781120e002820703ea038216ec74d02b6120c16e4895803e2252456c05d05d9225611a82ed00aa41b2442c34b18e5058616b816102764e5a419c60710651f6e55680051f4905860b087db0c1e1d3431d863704960014419c6051f49206630387210c0a04e426b48179666) (ReplayFast.packedGroup 6 0x2e845e982d3254a29ae2c28c0e942b31d49b747d3a3f200643a980670fa628bc30f8971868a4f6a482c78f0bbe0dd230fc019175e194c5dd45df83e629321b2c34b068a2e420a7c365172e1a2c64140a3829e19240518c5a829f053c745868b1c550e0e2c085771b76195470941578b060e0a0a7c6870d2238a200cd10d0031044e4c484868033053c08983110032055c55483250a7e09f42ef869d0d86232421991aa8bbf044c0ab8aa9047608cc0a78311000a35cc0198fa48aa316147094285850a19545ca89df18010a166588ba68227055c3a682d70032053c19281130eee1dec34e82e9249625c436385b102fa17ba089c157155208ec11983250e9a0064089853f1ae634d409385508227055c2fd861f07261d34554823305ae001411d909327a644ec00c8285022619544828bf5172a2c145fc83b70d260d3ca384285955208ec11980050a52056c52a411382ae17ec30f83930e9a2aa411982d7000a08ec84993d3064a44ec0a78ba7162e30fc6018c250b0e0d3c25082851e8a47c43b381128867177c3558432928b30843248c2492633dac2198782919320043248c210a0e30ba400cc250a0e30ca2d7c5250d5e16bc21447d9980e1624584463f8b0a2c1a230cbdf17c229ac5f142858caa144c6124019829e055c002801906221d94192926b02ae053c00c831115520a149488461023e18fc3248c451842403c6174285829e00641888157050a14043e283ab08111f163cf864918da31123cfd29d18910a160a780190622055c00282850ecb0eac36c823304762624ad6461d8c3a2fba36cc0050c462b4c2ff87f68ccb1a947e5463f8c7e3092230c23b04660b5c002874f063a057c66b87731ae50a160ab8aa9029e0064188800508c20064554827d0e620c940ab823b046e0b5c0a786650d0a0a1417481a5023e18fc3248c4520e230ba31fcc49201e30ca30ec64917d5177e30e8c5a850b0a1c394884d0c7e23e432485df188a0a14617466599ca187a31fcc49184a24c4619461d8c9231522efcc1d26d23062265cc55182230ec6228cb718410a1e25a8649050e311225acc490afe3092188c3110ea6484a188c6550c9a315a055c347172500660ab801901560e9c123c00515822aa2055c157015617ec311874d1a6902ae26584070033055c89d81570bf61d340a78753000a006434287730d3a2aa430e8247015603540d682d7046608ec9e98ac1142a424c951898916b61274925811f1b861514353863f062234fc69987311ba2408a188c7531b861ca44268fc111f22322123c15700322aa43b987d881571b1c925401982ae17ec3a6814f000a4dcc30f805f0032035416581ad05ae4f4c560838b0156091c0ff401982ae4dcc2fd861f029e1d4c18893d300310c4602f8005062200cc25a91391cea1d9c363431180be31e41da8e9506224de478244cb82ae16c40a784cb0d3a125c851924a8b6311a492544dd8202125a265c4910bf600149b9861f08c30e9c5604191a14648b20a7c157000a06440a7901f006611820a7c1570d4206442d8814f00520bd426582c7265a4edc26e8ea48b63055c3508d59032113761d38d4889b7149420544cb82ae1a840c88ac510c21e0411981271ae506965e58347173106460a781570d4200140d285911e9e07a40c88d9b0272331a243c13926650e2606f846f220a2cda0c8c14f0f1a055c35081910df600140d28f4f1a4249720f4c01d076207a46764191829e1d4c0ab81f10f4611cc35081a51e9e1644002819107120e4c30f87210c0204e426d43898e520c845828bf322de2e520f4cf4f000a187c390871b0e2a1b620c8c6a11e9e00143a69483296e17ec02f92190c7a492c12586eb131207a41238af880370644326801a86a32134b03868d172d06960d28157046e06940ab86a10c4e1884785872300ba3ce20d2c1572b16069215fd44b023e2b520d2c1570d421d4c0f8814f0f1a0e244a28157034a17fc9c68393006a1a847a6814f0f1a1d4c0f88389049e177c7918729057e0c9418b8209257e488c239879f16360c84400866486431ca43268ba3162645bc60842bf8ea6055c0f885b1029e0e2435081a5064217fc9c683930bbe1e3426e878d02ae1a84394800506a22184526811f090e512c43c8d6909961dac3e28b08834b055c0d282bf26c6186c3b242bf82ae053c3a981f10712069415f800516c651ba2efc1910c9a006c5894321876e19342868c2e857f1a843c68601049e17f438a8723057e0c842ef8945a94e3d4a2efc78d06d2137616392bf091e488a1c4c0050e9a520ca5b805f1b1e00cc1c4905d267e39d494884dd03fd16c60ad8157029e001454985b10ece4edc6b38cd68b6325143c686a1244616c42ef49458e9e1a8479189450bae3cba549c74f0f1a1a840029483296e17ec4dc8d850df6363c88384b51526404427f82d71e5a293471f4d8f8bf606926c2c5fb0e9e26e43508005091e3c8c80880e0825b04b49de4d678ece17f4aa742eb8a22141c705414f9ace055c175814e9ae700146b942eb8d42001419282eb047608cc672938d074e3be2175c3250c420bac6724d7395663b8430f4d6f875652826b6c6bd2655292e525857f0b02301a525ca4b183935ae77a929f11be4ffc64c4d6990f221342658ca899e70eac29c8cf299cb001467281531dc1359e0ab814f0d42)) (q (ReplayFast.packedGroup 6 0x4bcc1df87170e4226e231fc7d90b0e18fa3d5c74b267d187e00c8b8e864350bc63a840507160eea188c00509563f0c8a582e198ea05547ce42bf80322eca08ec019177d006e08e8311023a1d4c170811d00362c141908b95069e2fcc2c48c0112c60afc5298321172a1ca43b7883117ba42c45e342bf8036300408e8321057e1ca45ca86a1065e24ac11589df19a1006e08e832100361d4c1704321800a1d5411b8d9b223a51bc39185ff1e72017409380368037193408e801b16261624608401b8036193408e801906420cd4181cba318222ef45f586992205006e326811d0606006c4ab8b708607187c181465d8d321a2c66243f79c520fdc67d461f8c9a047439494b517462c4c60883210c3e0e5c34c8a671ce23d142078c3b093e1abc61743038c9a0474a5a830317462c4c608861f0d3246d230fcba3069e2c4a243c0331df111c6353908687ef32746be87d31a810fc662a8bbd17462f543e98bea86430fdc1f8832086a31ca43ab835111b10e0e0aa931a85c307c43aa42cd8fce0a7215fc11d0ea90a162bf94aa823b00643a98471023a44ec03b417781e60a7a08ec471057e00643a98005090e01dc3f0861f050a16540a086cf129a270c280899b05c2274c5298177023a1cdc29a8383059a52aa142c4710f5611c4243861f0e521f8432e8a5310864d345ee828512ea47bc69b49e98b22200a4b8c233131125360028e3529750e0e1c191611bb51b3e2ca81411386253426b84b113a5121e23882bf00321d4c00286cf0d4207c4a4194b71e9e0ec44b182331312187c32e8baf090e1d4c0f887291692402c42186a72a45258e4b18c870d16323a4b1c68d0d3236fa3d5cb050b122fca367c47100cf00643a9806688e311c489d86ce8e2714345b2857b16fd14362c4857d1c2511c628681fd08e2195438983f707e21ca460a8ba722de2c5a389c50d03fa11c464f8655182a1eac58b8589253d1436367913b057e11c432a87290e260fc428683f70a2a397c65c8e1d24d245bc5c2471388e2195464f80191782312460a8ba717b2160463646cf88e219543298c5088e311c489d82bf08e21b3c1048712915f0f947f647138ca600641aa86a3166a28bc8fc834527b60f947a889908d9f11c489d861f0ca62cd48fc8c43145e14544b84007800e4302289d3c525063f9207bc0f7288111c615f851308e200643c685910d4252dc119877d049a1c4c99f451388e2006430f85130a1a14544bf8c2a8a2711c43a99483072607c400c87290a262714805451397722e3c57f8cc9176111c636781fd0d9e0afc23886530a262cd2367c61f057e22bc367494196fa15ec5b048af8ca6164439489cd10062c446078c2d18722a4c65f94ee8d9f187c32987290d9e0fc41fb8515170632d48b78e168d9f006432988af0d9e2c945c48b4528fe406c88146cf8ca61b3c5a58935869e3202457c72918ce33846898b4b0a2a23dc67c48158afa3842367c65317422cd46278b1118861a3439b89348c3f0cd415f4513a3ea497c4f44471a4d21b3a15fc61f227611c45fa8471057e19546124471857e144c4b18c71128208ac0fe8bdd00320a1440a8471280d205616687e10e523454426876f2956236440a8737190622bc632494198e20afc28989630c3e0064a5d839303fa1f8468a82cd128211c44a94c71857e144c4b18c03160a161c6384c8399ea501c8fa4c718e5225d45ee49638a2600644b18c7104062ebc39b8c01172a2fec5e385110afe0d1caff4c718a262d5c394822b057e0a146684b57803228524b1c019057e144c67a873719221f845ab820319221f84a038de70afe258c69b4b57803233d439b8b57076e0d3ca558209280d250664887e1280e254c1a38d368a27195415f8ba717b20d1c28985851829144e15f80190caa187c5e087371282144ca554c6d8e6e258a5b4cc7505cd250634291f126e51eae58b834f174d11c63a98471241652c4ab782b30f5625023f0c7e11bea1a346484a5380322eba3f0c6870d26323a1dbc5870b0a2d9215fc61f22760afc30f948307261d4c0f880190fc2294c4bf83b70e52143463883f716d245bc6fd4a538c3e0afc3f0875303e22c24398875711b22a4c3948c232c0e301a3f0c2bf0c3e00644bf8c6d1c721f84289850714a525fea5b8233290600142fd874b18ea0d540ff8727096e25fa618c95326fe2e6c3468c3095270d3c1a68b9294a7322c3468a928fbb4a6431d42bf8c3e52dca4186a100321ca43c782bf1962320c6738a53191237346968ec305a6096c95287dd1d9932c689d861e99070afc30f94b70ea607c400c87290466093463685071906427c71c863b19d2322c69785870d4e1a34af64c838032187ca5b8233049a520c02f8005220e0cbc77c4c6d8032187ca5b8233049a183c31d48eb85a6450a15fc61f22760afc30f94b729060064761878f0e52294c5d98c2317322f2c12d82d30fba4a942ba921a857f144c3c7861f296e520c1c986a1003208cc126933f0e321c4c3be85750c761afc475832f057e0ba2475c78f11d61df2623cc4717ae2c540dd8c3c98af14342898e3695271ca42838c8b152636e24f4cba1189e288451747d384b627a230fc75323a2187c56a87d296c71d4c3298076966b00645dd4ad5800a549459a8ada95270d2c2c288f08c3f1d4c00c80670e52194c30f8c1f189e) (q (ReplayFast.packedGroup 6 0x171c49b411d857e15fc08e404f803605bc103878d0912013c7a986a100520824ac8404f840e006c18784890b2214c4027813b123e17e4265c18508150c3e31f84cb02de0fdc1878cbf090d132e104820686a32d345b74339969624d45a24207840e05bc00d83390a020d4419a83f7061e0cd41fb8cbf1032121e39488f087ef2fa41dfc64517d50d4600286a12a623d3c3fb8a568673081c00d83392a620eac39095ac8673081c0b783390e621d5c46b91fb09f6006c30f93e111ea47ac42a8599194a163428f917286732064398929f06720d44609869917490ce6583868b1629082e32e83f6840f0ce458d80190e52121c2658b5b13fe1dbc1df88310416081c2888be689970064243833902de2084465850116361cc43948b5b13fe213499d88f90b321e0c43e865b0ea649ec26586b1188d21f6a5294052719196e25991652c21121e19c8b1b090e2d6c1f8c16f00324a7c0a7865b07e1121e19c847316b62c6c6b543f18e520fc45df91b1171d0ce619c816f0036001441086a1065e121a410cc6f18e613ea19cc01b06720cbc3508005090f24ac11d8233090e35ca19ccb5b02de1e3c398801b09f621f43bd859711ea4f8465286a70de20cbc29684b3000a11cc2468485120a208480e859917da0ce4a1b487d82de13ec5ad8cbf0e62006c3ab929f11ae187c8fd88f527c247ac2cc8ca510aa14b48b94855967a2bb2410d08d03c61db67b682e889f753cc621416f804a07f4012816f09f614040a08709a1c603cc362d329237e438a31bc3471a4913ee0b780250b2a006c0a08d4f0e621b143ab88e1107e235c8fd88d910521e0c38486a706ca0d84158863683f305042a782e903d70eb41d28e4682df00940fe81f90a0207ac012801911961d2c63a887d0ed212cc27d872702de3c420fcc02503fa00940f5876d0d8a07e443e88211dea23644708829107e0d8c38448218ed200643a584b318ea1c9c30288f528661664ab341f983d61b143b681f927c23bd446c88e1105220fc50e870980322f145f188fb173e337c5108d9e83f30064307946b286107ae01281fd03d504f617382ef027a391a030c06105d907b60308e4705d107ae36281eb13fe1d4c13d8365178a0d1c4b041eb80320094362801b03da07aca41897f07261c2400c868d03f2208424689c50de920864b38aac83f307e416347098e621d5c46c88790e5221346188ca883db07b401241eb997e047439b94ab01570d940558bc483cf07ac0f384fc8c3f187c1a389168d8b07ec012468d8d1a0d2c1a28c608d1b333c1a38c62877f1ca442191fb0e621b14a328782823b1ca408e861f122e4a941a387090d1909b63a5826c804b009400d8821077e20622e3c76d0b8d208631f80248b6f1d2c2db852d02b213c240cd195181a160c58347d98b0e16145b04025804a1f644108019000a25fc00d896729821a8442a86a71032038407f82f490ab009400c87dd296d208600c897f00361a84a5b823329824b2c12682f50c761a9c40cc8cb27c11f66012801b296e520c1d783a7065e08cc0028ef8840f081c63e465ba3ea238441f8a1d1e8d082e66f87e719b5081e6918a211b11045e1ce916e804b045c394802504162c0c478834b15f9009600d8005004a196c244878d05ea14fc37a877b0d7e4664103465b804a045c549801b0cb604ec65f89570c6f14e400286f909ae206438b86368cb72a4c65f827b929a4a7c99c86a70a02232c2cc8fae81f704ecaa04025822e2c6c07d811725960dc4012820b022e215439b872916362c04a55884d05a6140441088f92376289458540258036009432d83bf022e2c6c469827a877f122429883bf05bb05e4205427b80320d5413d915305ba32fc16987310e5221344219339253e474c41088f9244a16642808a251f5a30a232dc11700320d5458d865b0d4e32fc4a6465b822e4af48a982dd16360ac401291910cb632fc39488430d8a474c9128be48cb71ca45c88bc524221a5c32d8d5a85bb0b7448b4025804a045c58d88d300361f6424482f50dea1a144abc6a7129b1ca439892aa91a73b0c8aa82e68fb31cc400c835504f61a341698cbf0e621ca4a5585012376232a13dc72917222f148b4915304f6475c5e84025822e009458d80fa85bb047412d861e81f7006c24488d30b3232fc99c40258032045c1aa92bd16364b2c95f82b100361cc401280fb22a60b74465929f0eae196c470883f06c23e9c6d240fb800a03ec9f94025822e4b2c95f80050dd6009431d468d80321d4c08e861f0d1a49eca554117865e045a105d47f164d045e19a878f0036001408b84890fb20dd437a820b0d7e3d723ecc9df022f26e400c8117000a1f6494c86d1149a076c4a6895720a62c024abc11710aa24de65f893690ab006457f4117866a045c1a783491721045e65f885500361ca4002884d11b2255c24489df05ea1bd43bd86bf2a0212243c79199022d277e00c8005065e1f6494c86d103ef07dc526495792ae26e600c8975865e1e3c1ba896383ba0d6a4abc8550e6e006419787d9253200143688a4d03b652ac4a6c50111961d2c98d863c90ab0cd442a491780322eaa42ac11d0c3e1f841a782bf00321ca442a8e2314c6096c669485584562d5a3f3c511253d1f8600c8bb08fb300645b447d38032552c9e0442b8df210ac7d486fa877f3d04244891710aa) (ReplayFast.packedGroup 6 0x6c29f880d09b1197639881fd00121ca4051823f01e223242e389450eae161c9c144d980121d4c10180f12bbd11c60a0897b277a08ec4b8446195ee3b04575413f814644eca55800900321ca43828737027e347c6348cd508e252f211fc00900360eac36c8233047600144c48f7d22ae00640bd851f027e140405194aa82f70eac26c8f030bfe04e2051c009014644ec64f40f18c52002400c872909f603c489d8c9f041205ec31f876f1062118411f8bb318462e648588bca847f1ca43b788310f52423c5da8811179905ee63a87ab049a0864173817b05d903c600c84fb041203c43278c4f183e2c445dd823f17d2161c8478039985a1b845d0865d00711b8639b951681e3002427d820901e2002427b86290e522fbc743876f0f5220c4612881117b100e600c801b18ea14fc002803905ce0ba403e822f02ce40fa32ec019003631d429f8005007201f40b9817f207e08bc17640398032006c63a874b08120d5401c838b077608d445644fb8012006c00c8729000a2d6c27d913b193e1a3432e8c750e2e1d2ca5e87ab0d4e0934018823326122854a5d877307262b2c17382ed093a047c0bf93f308e6206c426887b118613243708b9905662f8238bc00909f6232c89d8c9f16b61b16394881b0032236c7c691f51769197600d84fb22761a340048c9f16b6006439480050cba1d2c3d58c75049a00c4119930929761dcc1c98acb05da1274259811f0ede206c3f8887b0992352c5b98f831c811a3611d8ac88cbb0064004813f1c7613ec89d8c9f16b652aa27dcb5b0032196c3278c43189e307c5dd851109f5196e5ad800909ee1cdc3cf860f8c1e52aa30fc00918b5183e0048e868b8f2c5c3248b128a6325042c4881486cb12cc1b242558a62095468045318a22142c67f43b7876e14c458345b78aee2d7a298c57b16190ede2c4857d181503c61db80f0809f013ca5e44fb8e6e57fa130c68704c113de00c8bc0899730b42858c4287e331242858c328713193c48e8c1e86cb14b4a07435180125772181ce4b0a0e3992161c7350e6e342a09fc7350e6e3432078ce070b122dca027c4690d8d002600d8005009e03c4004812d8b2a050412183ad074a0d9469e4009827e03c402786a300360c0c56d800925d61e3401483f105860e22004c01b009e03c409f86a306062b6c09684f710061de437d82b100110c0e07883350036013c09f8489025a0fdc1818207068a0d42004c3030011120e1d5946e827f006c02780f1090608bc11a8005027e262477c83a52b5904fe09f801b01e214e42654483803231d41904365845e097e4c4825e864304ec176413f81e2013c00d80050642165409f81410486284c1d683a50e2e1c7439284b11a7a27dc31e4321809e006c24686a300320c84375939906ca225405689dd0c750d963928719264249d2190c48d0d460b34ae29155112a02b4151822f1b1618ea12fc53909ae14e47d9813881e303c402786a30036097c1908adb025a0fdc103834506060d94541929300510d96525811d90420472190c04f15aa006c244825f1496013c096882107ee081c1a2811d06072d4c607868b189d097e078801906061afc3ee825f29c10c0e07880051d6109562838d0881e3006c078848d009e0b0c97580d501a605843b886f50d9604b430785010032232c3a5832081e3013c00d80f1025b00141b240f18032013c351801b01e204b4398848515b60fdc12a882100521a9ca89820684ab013c00d80f1003204b42428adb07ee1cc43ab88e1107e09541589395040d095624286a30e621d5c46b91fb25d61bec37a84fb0ef21a9c23682551e8e0c0c3e487d2825b1a8c368824d12722772078c04f003600141b2848301e204b427bc30311f613ea096c0f1009e2b544658019009e1a8c09682b127c21a9c31d95c5059904b627b8b0f025a0d241a68bc489ef23ec09684b797c62d0413dc34d160104b646588f50e621d5c470883f025a0d8413d8be30b3e460a078c04f003600140788365a03e08dc187826d824e0bb2078c01b009e1a8c00c836501e20fc441083f71e3e081a078c52d0d4600143a580f104da0382078cc750e42261431e822f2b8a0bb417380f105410fc6244878d24450d9635182c12a4a4bac365878f0a5a2ab42db826d0b2e1c743be43518e520fdc27d8c9323ae2c42181c9511859082e2468b1e83d30b4c88441a58fb20d420b7d45111a104b61b08b3e823b0064a5587070e6e1ccc68287e128ea345a027c01b009e04740b786a1000a1654a9883ab03d21c840968ee082df047402786a102de006c0d2802905ea080cac841a5823a013c350801b000a04cc525830f24a2535417682331ae6082c4ff88cb096e055418181a50a222f9c1a28bd08607232c28093390b3213da105c04f023a006c002830f003205bca6a8a4b0e621d5c46b91fb103e082c34683030f061ac4316952717ad082e00c816f0e62013c002801b023a0c3c3ab88d723f64944350813305da08cc6b980332032535452583f1253e11cc64c820b0f261e0c3588c3c861f1c8c16c82db026b2acc9c6411d809e07f4027811d061e14042ca801b294204d4a3d94cb0d8a034c6d7430f809e04740b7830f00320d5400d92690a723f142dc8ca523890c3e0fd804e857f05046a7420797a619145ea411d82de013c0fe81fb09f620841fb8365023a)))) (q (q (ReplayFast.packedGroup 6 0x1fdcafa802503e6064402d81270cc201b41198ea5077209ac1c246618fee474220ec67d0cfe024c0d943758d262bba0bdc3310e16275a012c32f0d8e05ec012832f05ce1e04391958d0e32405463a868c800f0ecc003402582f60094062c32f05d21c6480a81f3041215140c84025865e05ec3c7805b024e0b8c0f98205041205f40b286ef1b861fcc53e92a1004a0dd48f289b3062e1c44afb8a4d0d12031434686a12436274c7918a410b2e10742b940c582f60cbc18b95f70f1e0dd438886ed0dd63dc406288f30b2e1d442b984a90e423c8c33080768d131e3c1978375062e57dc3688a4c804b05ec197820502fa07cc3778209023e1e3c1b68025101a1a32012ca7d06da370c3c7880d004a28146258c53184e30d462e86890fc120363508c6a8f1731145748c208cc34e343c586611d3e304c58a8ba501363dda3c5ce9f07d2464a363d21d10a90646935888482f7082442f878b032220342a2832f10aa1e2c3fd81ad0012035407e8e910d8e05ea3c5c32f0f15224e06a934b05962a1242fc20910be06442488acf180122169ad818a90fb002462e485f8fee57d20c8c009032121560bc82ee8773116c1c3823307711e2e90e878a86d700f401d836a8cc319841ed88548cc33f4480186611ff52156802900d0cc23f4a3c5c78b03020bba3c8cf8b10aa4f2c7f245c18b823f941ef8fe08b830f9c3c84413982e104c62043dd87ba465a0c8c209065e1fdc6e1854510be06446ec8de90d56167c8d591a922a211bc2e0419190be15146e186ab235606448f191a690bf15146e18df91d0a39ac2cf91a9147248848d384751c6121569c383d71fbd20568cf862f225d20463a18fcc901b20346eb8dcd0a063792406c80d27ba141472e480da69e39123fbc32f26ea48aa1eecfe707ba466a3f0c49f20e23f02286c50d2a311f762c0857b0b122dea3eccb230b1232523e9cd870a0e36422bccb0d0af22c2238ec4ad0e3a0e1c2b847b98afa15ec5af422d88a608b23b6c51121110236048808d05411c46388876c8d8b08dc36246378c6e0d14442479590be2a54af580e0850b04ec14247559bfe142c6fd463598ae18d2399c23725624d6417383a7075e391a188c22f15ad0a1618892b1046e0a1479c89c30762391a31bc63718fd1c76256931922f51c5e11b83ab050917863b4858b0bc11b3e2a786ce8e27095caf047059c8e0b9a2a7c54f26020ea413046e18752391a367d551028235542a746c5a5621a94310872324a23aba2dbc5b716b90a168758285149e1c8c503468d8eaa415a133c0e904cd197607791fc8a4f149c8e4409d81ca02720fcd30103f1196e98086ce8c3f00cc80c461d810e40ba307c72925dd171e39d8a248a4b2bcc33e41698e8e05a227dc58914cd117e22f8982845b03b411644d985521e52265c1d5112512d62598e1a802b0fa400a44af89663922238c78d2bf5106616b8418847f08fcab443899d5a409a1a8c5851c450c469588a70850b4ac46c14261933604f211fd56f191a145465340f1965610a406f8f6d16a100e61c5805d077500260788009007202ae197806c8073002401c81fb0037414c580834f1721002607880390012006c05586a5000a44ec11b861d0c4e0d341d782850b8d02ae055803882f746043dc413f8a4a503a078c0090ea6577c00c80f1027e0fc4078803900122fbc1a28bd8827f00e40048b1706922f62078c64f0072006407883f117d20d145e940f18c9e2c441a48bd28147028c59c834d1a4d028e1a28349168900e600c813f0c9200e45de80a302f607f407840a382f604fc32480a304c200e400c872917662ee45de8bbf0afe44ec078881d171e31d40fd87c317562eb444e94e082f7028c143801a814700e409f864f166900e6051817b0e6e04fc32780091d0e00e411f94aa807300e4051831102f604fc32784ca8623002400d80190ea6200c3ba83112bbd0afe2ca82be847f310c2c08c0e82f700e4051813f0c9e1ca42c889cd1006313c6168c39094e303c2d2920c8073028c09f8039071208fa01cc23f02f6028c09f864f183e313c104850700722fa211fc0a3027e08fc3278a6b183d08fe05187370c1d05ee1a880a3895e006c11f8ae10ef622ac1d594bb027e098405180050d1a11c4119898902f6140440c86c4895f028c5258019047e31d409f826101461cdc394884d11b213ec09982ed04661d5c4658433849a1eaa11fc01b047e0a1e679853902761dec793423f827e002413080a30e6e0a1a051c0a3003608fc097c0050756225c7be86d9025e12bc4e9423f83fa08fa142cd9b14da2acc6c1423f801203c42e38945228a23e42199412827f002427b813f047e13640048e8718921cdc14292691866387c60a428598921e7c1428c2487e331d4a6a413f847e1cdc26c80090036006400280a307e2187c25a8c75027e538471d92990f55187e26c8009050d0fc629c86ce850f0a1c3e294aa847f1cdc26c800900361ca411f861f0cb603ec3898e87109a236400c875707e2200c3ba83108c3f0d4411fc4d9047e13ec39480a30012171c26c8c490b06213446c87370f8a1d5a2a8c599281d14362bc855089b313644f481fd00121cc43a980f12bbe03c400480a3128a171c2c387290c3e210c8fd8009126113660fe865d09b200243a9872917de2c5caef80f1139a3a1c286928e89b3) (q (ReplayFast.packedGroup 6 0xee4329897a87731a141dc842a84db1c944b34183a76e0022078c2c9246224647959211209e32140788d80807309b401c82ed0642126c9b784bd0442260ca8a8cc30c1e0d541108025101a4cec35385990482060c2e5c53f091211c20c1c3b3073646140c1817f076601dc1cd91b307fa3faa25ec35504420094a5b93b7059248c448c8f2b0ede20c4908860a89370c8417680390c7e4dbc004811f276e00242e08729163610ac40d887b0e6252ac39488010dba193c0858be8828709acaae40f181362d1a01cc2ed0ea2126c0788143007109061108b1b128100e617387510ed200e40c1817f08121a320a1d36f0ea2126c1768355276e00241208cbb026e2772078c76902861f6c0d980f084830b243619231048245d224dc49b05da1d4419095df026e172c3b381b30979126e17687510276126c2e5c00911d5126e3b3849a897b1c9c25e85cb263a42024efc0d329b51496134852489371a742fe849a93bb3b8484949d78d3e0b121c7c779071d273e2918f28938b2c6460b809b1751270e1a691d693072ea46138c5f13062fc24dcc127026e00da36ecb9b14662e620e7c1cf0db926ce2c781a11415266e980814104860eb41d28311006d25ee5e98ba1181e310c61683471c3d015e05791bf00ad1e563518794922f245c3488e1680af015c4bd49838e5a042a4b0c961130631424ccc5e71a522cec8eb8d56930b2c3c1a48bd08873140421c427b868a09ea4c1c691234925fe61a8e61184d209e5c68d1b1cf20cd40ca88271b5125d64ba8b810af62d9a4bac5890afa38524a0c945128125c6197903692cf07acad649618d2a46923a1c93b21e51cfe3a18d0f0e7e34723a1c7410e86399a4abccad013638324a8c233026919fe33f8ba70d3230522bcc5790afa161c60d48eb804a23ac5d449459196312c61a8503184d25066298c35182e2ccc61349398206124a09acee1026923ae6208b190afa310462e8b19186a2f0c5ed88eb182d24de1d595ac8e23101420484650e2124d67528008923324646518691199919fe3498691172d179e33f8b47069234a224dc5e70c490e6e1cd849a90771cac41d492b92564f447348d0f195a42c46a84391872200da078c0f1263a2caa005c477001524c66558e0901362dd2495cd071c9e32ac8588d4c923b09a414e467f869a0d1459d46098cfa19fc304842692331a643498e30922f3a0c34a8e1c8bcf0e2c2f34391a0b60e4248ad39d1c7e15b220ec41d012206cc48a80368c7b4b747a0863d0271242e2378f9a920b0ac4a4c48f58d2a1dba42fc60328611fce3f9885f1909234e6fb86b11be5217e3f9885e91a300246d98ce30c161aac456c73d260922761a2884d0ede20dc418943c8c1700246d98ce3190a288469443f5915a22721edc3db1fd60fa48d743db87ea0f6c7f645df8c16177a370c3b10dc123263f194028bbf06cc2ef80910839226e44d8d469187273c82d856c915b0d1c1a58d28913b31dc1a28c849137360467e8ca3216238ba44bd1bd07d23fda44ac71926e12216316862b226121563b4935c8e2303f424b466d8e22215474444c1903a3b147a2889b0981177e36186750cda177a42fc34d16510fb6a4483ed23990e46211839090ab1a3c34a8e30853b580414e439b90aa39341cb839b1c4d21561cc839b1c11026604c89ba8ec314ec26b87790ec12036a8a92aa8ae715b42b9877b286651b421447f3869e0d2c5a347c98d1e5432388c6910d1e389a377d1c31fe60f8c8dc46ed8b06383a31ec4231655186652d8a9715c6140c55a45df8c12107491e86c8899f10843e444a9873a13ea215c42b0d261a443478c9a885710ac30c8cc088571a5434b8ca0800f0cbc003921d10aa001a18ec13d045e08d40f6400783f608241978309000d0b1673e86ec84fb1e3c2154025899e3b2c59d4007800e1e04012827d004a001c16b8ac510c21e04a7a8aa3024e08640028036800f0094931800709220cbc18e84a9058a484a254c32f063a31d4174431d800e0c7419784910a26484a18ec00709220cbc0128127026e2da4171831d007e08dc03b817d159d0c763a58fb10332086431e42c588f6002a063c9d31e9e1dec4e14007804a498c3c78025018e0b04003874f06da2a3a003c31d0f1e0cbc19a82c5004a12a42da8006895312a417487250e324e02254c16502fa13f218ec0c7058200fc2ef40078b2e486c0038076858b031c162832f004a537c37784932aae119419a85970e225842063c32f004a0cd44ba878110c22b1416b8aa302b61d3c0be84a9063a031c7aa94832b850c763a7831d04322952397cf39046e1c8c88e470ba6c60bb2377c8f309211bb63b3860303311b4634d86fa83331cbc0cc80368d8f041c7dc447b8d8e11d423d8c148d8f312423b8c0c804b07ec01246618cc20ecc51e87f90282174489984d68d13167c5fd46618b2a0eca012c3350049170635d91cf08890f760ff92d9253651021dcc6bb123108162e0868882f70ee47df40c5a1320f72036c06d0c5a18bc8cf406da24a18ac8974025804a0cbc363402580da0094062936f02f64edc38c890b0d19031603680c5024e04dc19780250d3608140f98a7d0cc2051c01696030479198620e8091233a06ccacd406d80da009433093b723a11a268cd89e51fcd1986036817a877344941f191288323266433e406d865e) (ReplayFast.packedGroup 6 0x30fc0dd8bd881e318340d280f10c9e19140048c0d1822305415588fb1811045e88b86f281e3069434a864f0c8a194c08b80a303ee08d4117800901e205bc3d489d7130a23ec25b41f7963603c208bc1a50146045c1178235066a1d4c00487670c9e00140fb8ef511b221e456a95df184a180c3d48a19033230ca0fbc0090ea620844a287a913ad045e00d8007066a194c00486950c9e191443d80a31716069440c892f0c9e002434a8753253e14044108945055610145d38c2508e6045a0d2c1a50012193c3228653182a2fcc2438c10834b1a54104864f0c8a194c07880090ea605bc24d848717de0d3458b416f87ee0d3458940f180122034461889a8147060c13d8c0f0073006413d818301460694a2780f100721ca494f884d0a0205bc46c88f9027612f493c8f411015028e13e818304f6028a0d2c01904f6060c0fb81a5139a14c20fbc18304f600e4078882710020804394884d11f2423c5968b6f03ee49e44e682d3102d08064008b7683ef1ca494f84af108503c655480f0827f103c12b868081e31a4401c813f01e2060c13d82c30ed608940fb87570a0205bc09d83631e8220d440593ec83ef1dac10040f184f600243b3818301e20b0c34282070eae14042a881f7060604ec48f41f78d0a1dac4c881f68aa3342c68c85071322340a103c68511b2235c470882923f620fc3c28551287a35743c682068aa3342c68c85a50bc2344225ecd0b1e36344a257d1fb103e171a112cd0b11f6344a103c6850ed6235c47091fb107e1e0c482836083ef18d401483630d4e56d209fc27d00121d9c0c1803904f61a443428d911b4e04fc4c888fb1b3904fe13e818304f61a446d380391b222d143428d870fa61dfc47d93e1072e367435380291ae100e60048039155209ec0c181f7027e27a4a2741f7830609ec0d2813f84fa060c13d80a303ed00e609f910b030609ec413876b027e00e44f48b1106c620d48fd88391046236c41b88290e6212bc25e8ef50f061404353916d0c7a170410392f12a4e06543168e72827f04fc3b5882703060d8c41c883511b647ec77a8731044a20843c18721297d089641c883511b647ec77a92890a021544410413f95521a443428753104e09ec0c18809027e03c41128e771a32480caef819510be558435388ac844b1e342e0868d091200a40fa86bd02c103c600280f0827f12cc2d68225027e126a112d5df044a1a3201cc753261a00e2257c27b0306344c66984e7095e3442404c27b03062c42257c69f0a4612ac2c68f411eca12bc4048129123a3a72413c27d030609ec5f4405580aa2912264c39d099109ee413827b04fa209c58183491789234612b91ec904f0024413864f0c8a194c60a8c1117e60aac2438c0911f63032413c6950c9e1914329827d0012230c0c1889b104d230e2c4887a9137200443dcb1716262c1424382ab161e387c5854827801220361fb8bef17ba0aac2438be31c3e2f9a400c729251d1f6e390856c8fb31f642c2858716411ee62c788c28b6f1f742db471d8b1a1c72188c01f06211ea616b8c74844b1e3411245778aee1ee2399d3271ecd055e39d81568dc30d2491746dd868a472a1f8d3d307e1045e39681168b5f12cc2d740b981723ac2305c2e32151172e9b395d0883f196c76b428b883e0a2a282c73b1fc509f613e81830ea61e041978a1514fa577a263d5e528be1e4a25ed1fb0ed6245c34892031a32489468c91eb1ced09f63c0827c885703f4635441f811e024c2b7427d807e1d4c79b813300710896244858b2bf1057e0af822480ab015413e441d8bfa1a743408d6d2ab90f36390871b16850da60ff836906110e6e35282a2867b0e1c78a433b8b12112217dc1550ea10be65cc8699180d0b6e0c581db02c50b46360841c84fb09c414e426d865e1cca030c7230bfe180403042418f1a0f320a1d0eb1dc103c63a980388167580c00440398072060c059801b028600241dc81f70c8a193c12080f1177a0aac27b40f18e521dbc41887a90e6203c495542418012081c1558bd883ef1ca43b788310f521cc45e98bbb162203c4af64143866a18fa059c0b30aea200c31f40b38e62002458d872909be0ee4955876f0d4e20fc3d48831028602ca078c4df01e1050e3988b1b01e256045d640f185a60be417d862d067502ce42f8206807307dc059803901e200941108209128103c611080251986183ca8a92ab0d4e4cec2cc89830482172c110802519860e6c0784039866a02cc0fb803905a21c940a18975139a51f20a1ccc32a2a009409d933302861cac68d8d5f1b5247cc41341438ede4cec4cc88310b3235fc8ed833c816700e416d82d90e4602cc0038ab30c4502ce0fb826d044200e43918a1101660c3c1aa8723044202cc350862520ba09f4a5b9515004a1dbc42892ab106221fc0a1889b0c1624ac469414385b2050a13ec72d12623ae20a1c02525561a9c0a140f1986a309c602850512fd02ce1aa8025059248c40788f2b242202cc4688db484db00e439187250dc218943bd84c683ef09b42158f3700720b644dc81830e4631d419780092bbe1e3c840869b15ca108c20f827d03ee165a215c039030609b463a842a893717048e844878d361aec014442b8772002458d95dd07ee121c2ba8b4f16b50ee69398ba10d32303a136c18300721c64392813b00124ccc13680770d1a))) (q (ReplayFast.packedGroup 6 0x1e1c4cf455f8e821ab49b54553803208021fbc33114850f2634f82a3079202a41fb45498e8a1d72279c2372239090e2ca81410485107620e8ea4898307fc3be44bb8cfa10a2247c7132ab90cde11586d88383026c34c876f0fe20702163d2d70f0109de887844483eb258494f41619cfa1b0206dd18f230e13848c6402f8d4e1e342f7827701b600bc3fe9285000e2f742c9816116aa229c5984161869a0d8c41a91fb2826459c678402f81b6001c13b802f0f1a17bc2c986a71aea2d640b08e8d19ed05863c6802f01b609dc0038d750bde164c5ac858b1bbe0c94935811f0dc234e206dc40b005e1e342f785930ef603e40bc83ef030a05b493582e9041207d4a1b871906aa4a042f386fb05620b1c0b086a70d7e036c39f936b1b2509de3c68b3707aa0cdc13b83efa43a05e40c282ee866f0f543c685ef0ef60cdc56780f90ab606149ab43e386aa1bbc1f1863c805f1e342f78593014600bc19bc3d5243a2b3a13bc3d507660fba017c78d0bde268c07f802f000e0b1c0d18066805f03fc3c685ef0b26028c2c58b3704120b1c9b081a3046a101419b892f15e200bc13b8008885b4d4447e40db81b627aa20fc4670aa50f8e1fc83e7236d0e3e887958c840f081c2b5436b800e0d520ccc02f18ea0662187c6412ab9046609d81190ec10c2e3c491f6858b4edc752805f0d3a08cc63a82c485f71d1c5fb42e58a820ccc926428d8a66107a120c3331a6108e63a3852f0ec508b6aa99368834708dc0c141478e8a40520a1c7870de504e62c98b4e82331c94938407f87c60972032c0930d420544a068065085a109c75293b701aa037c236841d09821bd4146878f058d0196350940d02a2050c37a846d262a10a431086bb22ee1a840a881430dea4c54310938d00be503423684290d763d4c3c3809300ca046403f84ad22f608cc57c89d302721d442798f5880ff046403286a1281a05440a186f5262a11b421486bb0482024c3508621271a017c1da8f530f0e1de45b68af913a615b43a88d4309da21b403f840a82331a840a881430dea4c543108093281a2b02032c15102861bd4350940d262a1884032809315810196120815102863d4c3bc878700ca07c437a86a1281a11b421486bb0ed24c54310938d0ad204643a88f4d1dda148c8b9406582a2050c37a86a1281a11b421486bb1ea61e1c3b493150c424e342b481190ea2137c1208eed21a619643bc80930d9a0f5411c8105293e52740d18115028e038c11b945d00fe14b417282fb00ca3fd489b90670d66457a032c06504590bee8538fd9127e2692116cf752042075c4d2406580ca41e47cc90b9008608b2032c06503ae05244d28db11fe23f3c22980e685cb41948b890bb238645748e28085054a075c4ad42398d42274c3104231847208c401b425d86d601d20a1c6a1281a050c88b876904ba1584372955d08521df43c78237257d050e35080932b1a189c17283b102850b960a886a12b1a4c54378878f281a4edc21486010e46189c12e856904823bb438593b701aa189c1d792e71d32291495f425d8d420b94310825d05cb1a84a0687210bfa530c1c7857284bb054412e86e90d425034236842912da4e8c7a687690dca157c9c6805f01260b940188af9061e0bec4dc8f5885f70434174830b06660bea172c09313a50976350940d271a445c0a880930de20974aae87790f1e0354235871d0ada3d3425d8665058d097621485fd2b3d09060a886a10f1a1bc42369315271a0904995415181261a8423287d30bfa3a949db86e726560e1c0a88489091e15248bd8f710346274a0a8c6a10fa63a941c3809302a23e94350825d0fa5054604984650d421f4c2fe93b71d4a4cac1c3805f02a22db457c415190021a843e98ea5276e1b9c94c82331f020ffc232932b0126116c404893b02a213f47ac875105ca2392404c1a31275200623288dc8fbb2f747478b0482331c9c91c811908b51f4ea1994a51c591b9e752829b0ece1f4c373921a8fa74edc2fe86a10cfa08dc887477fa71a17fc2fe9433080d1dae034808b08ae4c923aad2cf09f11c3638688d11e490e163968b2e853f443c1c240f78d460b0414f911901ee43ca3a7c72d28d11d0e1aa81fe854f1d1c3b140e781ce49f200ac0eb054e005238dc44f0862233a376d2f525aa13a422e8909063d1af6296909081b742d406d463d9fda0f7c7f8463598062f744778bfe8c4b4c7421345c788d21b222dbd12508ba44b204cc09915f514d6935805b0466057c74944d58a6a13547be43cd8e2a0f3216fc2df156516ce23585be82bf1c8438d85ff0e9e31e40af803685bf093c16f45358d4a1804118862489ab1c849ec898882ef05dc16642df8e9e0b7a089c5910a6a044c4c483a909a9092e3d5824b080a50bc2d98ab28aef1d9c34e952a8aa3166445844eb89d623fa245c007158a122c7aa45318d3e108c10381a48a4b2c641a48bda89831a6c0a386f0897b24049b444b78b3e50b2257c72b09810b7e16f910089371f7424d42eb85d61d5224dc5b70aee1bb2245c15b229640fc1258fee804f211401344878ed2122a1fbc26903490e3634f94a11f8a51ec1d687210a4a2622037c76700dd0c6e3b3838d11d90b0e0a3874285170d5c18d427b8b821a32112c6030d8250c2103c90b0cf508060fd80f083ef0e74a1a93e2834b163ca4f828a82df) (q (ReplayFast.packedGroup 6 0x1140be804108ca125c04080711f7e44940c0912b008a04ec0b390a109ca054489183790082024c1ea88e5128a13f477690c71ffa1f7c42b9095036901c6038903b02fa01042328151224602041ea813b023e0114783807900b6077430686130136249c1398b8b233a08f4889821f04f2446c24b846527421bac25d409b88ca11cc1ce8497183a2c2404d8b9914fa2f8421c840883bb0f54038846508e6292c02284970d9a1dfc1248c43183e144444f876c80f30f5481d804521fa185c24b80a30d9a0922020c04100f205ac89540798082059c0a8850108120202020d0a1224e01e4020912a80f3054489181811f7e449422b91dd02fa449426f84e9057244b2020d0a106ee05e48508151224602041ea8fbf008201e43d692f51ffa0a5a03cc0791f7d05460be808107aa04ec02e83ff080244ac7df912502ca42842728151224e0444acc903b10a6430c92081c904350546022838708ca0eec24b815103ba0a0216ec467277505f60be82dd01010dde272912486df10d481d42978cbe431a149d2d525ea0f2c009814883c7078c890428382f23efa11fd03b008a3a6a113d5a5224906d68978a7b224104de022843d1d3640ea040c17d225606d40409123052e3efc1f9813700ee04ec0da912b1546370a09bc13b010206d414b912322563efc1f98a4b1e0e04dc093800726b252c411f91210216008c6018ee1271906d60409123008a089c0da82b922524c1c2dc85471f7e519c3d688411dee449c235953e836b089c0409123008a137c9048787244244a414b81b4844f1d4c022912d044e48243a3878705064c1c7df4283a25a44ac14185c9092244a2141d12b09be020489183f30a36059444190a109e24bd41494227a2560204891817902ca3efc85083f309c62fda040c04500ba4494040817d22560a0c89684e1044d0a0e0be80812256449415c912907be0a0c5fb42b988ce54fa152c4e907d22fda040c17d01010a661f481108103137c89580811f7e449409d9363070e449c10e84632075020602e80450101089e5fb83e7044d0a5e022930685273ff45c390c6808f011c141c4e50d7d011e0e8821d2482216c89385170b9244b44e090c702ca3ff485040279362011c21e80268503001402280e084eb57cc28c422781023efa10ec3e70221086e7fe90c6822b0f9c2728111857a23f207fc35d1f7e03b478480ff06de448207fc059008a0a6487e91bf052e0a4c88d8275222503e6074890d013d039e0b890a081c71154229912f1da644b2031c43d10950116071804500c5038e07c80f32076011489686b3224a0454893404581c6448c06780d5154a446c0698a8b207603e47df80e70e321c941f0810122523c2447e87ad0f3a011421a9127070e2704a6190c70cb203fc46381b120fe044402e80371ffe089c87e909d222503fe0738273050203fa022c3e111fa1ebc9a080e7124e011413980ff84f243f4889821d04d5038e06780d5154a446c0698a8b207603e47df80e70e321c941f081012252038c784843d01fe431c0cb8927036209cc140907f21fa044402d8fff0f820ddc30683a081ff034c06a8a8b20760404894843d019e2a9488d80f91f7e0f8449380e70e321c94139827901fd06d67df94670f5a4b544d8912481ff172c88940e781ce03cc81d40e7836a033c06a80e7154a446c07c8fbf043644ac1f08101225223f449387b504e60a0413c887521fa444c3188ec3225e19dc07f844f224d06d606780d501ce2a9488d80f91f7e16641f0810122523c1c21a843f088210f48939123070e52bc4e08659218e0a94897845505521b5c47e87ad10b21ae439c933b050606d446342a581ce04048948435224e10f489194af2baa158c14d866f1e1244841b7891484c713940b390a0843703e4079903b020244a4892845101ce03540678fbf154a446c07f80f31f7e40ec1f0842d01ce03cc81d8101225210d4893843d22460e1c4e090c7295e158c06780d5224a2a9488d845100d2425c78484ed09de1c9c850867303a644fc89740ff87c2040489480e311fa1b7c87f40e784c6018e89280d301aa0404894912d151640ec07c8fbf007603fc88d83e1054a449c0318479087a039c891912f070e4cac1548429057244a421e912322360a0413c809b21fa444c02f821b034a1bd458b4063854a449c06980d5020244a4545903b010a03e47df806301fe446c1f0841504e60a0413c90fd22263fe489785a309b1105606980d5151640ec07c8fbf07c2249a152c101225203fc88d80d301aa2a2c81d80f91f7e114c1f0837d086a0a9445d87bb0f6e4c7c42095990b361052152c101225210d41f08273050209e487e91131d86196420b842d10b9098e896912501e640ec07c81150d66449a08ac0f91f7e00ec31e81012252114c1f0921f01cf03fc88d80f91f7e0404894845307c2035421e865d2246444c1c384290cb2039c216880681cf09e4152806904c6427410790fd08b610b407381d503ae431c08a90a08d7f0594850465d887a434c1c391228c7b44bc31e80ff223518f6080912907c21974439935101f218f2359cfbf00760404894845307c210d490f43e1820244a41f0912482eb05d485046659f7e0fa48924641924e0114139827921fa3fe4889463d91fa3efa2c9c56703c10936984824c8ae71cac34788428adb0b2419991688ad7) (ReplayFast.packedGroup 6 0x448c087912907be0482013d125225605b485084e5007641fc26183d9004e44941bc803b20fe130c0218f07020e139409b8151266a032436341518986010c4278853108e4b0442d839f0f7a145c2c08443036e173a09bd5a924864392090d125225600ec83f9129002603a40d781b1218e05b485081231dda44b42e48120824700ec83f85c5024244b42b389cb006653a2090c4e5020e11440eb86ed132a21bc44189a9090103e67df80e500e744ac893803b20fe3efc01e807322520fe42e4845300ea24443d680f925aa449c2369125225e138435692f681f344ac03991291f7e0fe401d907f007a01d43d692f52b524284049804505e501ce895803b20fe3efc01e80730f5a4bd4ad490a122563efc049803b20fe00f4022912509c2117c8978d99224101fe15e807480c7124c2c883b2802f1f2c8634013807641fc89480170026018c08490c7011e03e402f81211f7e01fc88d83fb0dbe159458b8c0304e617e41d3826080ff048403f8273002e478489041218076048483f40f9807641fc07c812180c6041c0bc40f9802e03e403fcfbf007641fc0318107214244a446383f900e305c48954063a25200ec83f804300c644ac03f80711f7e4ebc47e40f984e60114165813680e344a400b806300e203e409086d30dbe44bc88d89db03e6477a090d129224a1144031912b00fe03a401d907f008621c207cd12b008a172404fca89225901fe1ef912480e3018c8958013225203a401d907f008601148938435013e1eec3e8812300e23efc03f83d50ab501fe01d907f008644a48959127086a03a404f87bf10ea113c23e85031aa64492038c3f900e1018e0c38fbf225203a401d907f0086025489293af00fd004e894803b20fe010c89181970f8e3efc3dd87d100260fac0314013a252448c3e387bb0fa2065c7df803b20fe010c0098063a256048401d907f020e05d2009c7c70f761f4407484c30f7a004c0314017a25203a401d907f00860544895801722460fac26187c700c61eec0098a2c802f054489586cd225203a401d907f0086025489283df08a203e421a912701260e1c0be829b1382158caea94c3218e135c2a380171f7e020403f4017870e005c0328a7682fb44a4892845122560f7c366912d0b9224442408fbf10de1bb40bcc16d2141054689286cd225200ec83f804308a20544891843d07ae03e20a8c151008a100c2ad41518d9a44a4074803b20fe010c7df8197224605ec47e80710f5a1ed421a8875224e024c029912508a212042e28151225a2724aea90c70a8e02020a8c6ed01cd04de7df90fd2a3e446a036c0451d32024c1c3831d237d014e26f8093008a014c1ea840307fe44947df912911fa11443d692d507a201b4236817880a7014c89484651f25014e0298fbf0a4604da029c4df070e449402980e9007641fc021807508a21eb496a83cb0026054407341799eba44820a8c1d124823ff418f90c7138244b209bc387026d014e1c38473224a0f541ef817b2256014c9da413780a60ed2040c03b20fe06c408487ad0f5e0dfc9a0819b007641fc0d8804503aa44b4890846b155e2a640404133808a555ca96410f870e014c2008f8681c7151c2de409d807641fc084845d09c2132c2a385bd224601e687294d10f7901767a987fb2b19011ea3387a10e35010638c830a8077449435f8041224e115c022803b1d3640ec0239123086e04cc89583d909ca39ec78c88530a8e49047fe805c8083011401d8e9b207601e4894804102ca428404e85dd0b6d027601d81332256011c89183d9008217142728e7b10a649044318ffd218e043c4e5912d03ae16ac2a381aa80f304cc895804722460f6401d80410b8a114409b80e9013a11f47df887302ce4c7cad290a080bb05f48634047826644ac01d8041224a011c89490c32076017489381791f7e0874270807880bb011c8949125026644ac90c8fbf07ce04cc023912924323efc1c394a5012600ec861903b224a017489588fd0f5a1ecc97a885b01c612fc1dd93b713a6043408790a1218e13947fe40e3826644ac02085c52b9e1afa023d125008e038c099847302f2102c9b140e3826644ac1ef8451070e449c0718873050601042e280ed02a20dbc23e40e3826644ac1ef803b263e4d44acc82631f7e23f411f4047807601140238387224e3a6481d843501c60a0a023c4bf224a05e47df813322560f7c0a880472075038e099912b07f223f43da88750f5e4d0407280410b8a11f422a844f225e449c049864101c6446a0bec1e3034d0546022803b1d3504ce0c08fbf224a04cc0a8912902f6114404e912309a2027489180ed007601042e280451d324d8c81d838711fa449c3da8435136d05460999125008206047df85d7225a05ac29482a5214104ce29f8040813b00ec02085c5026e519c3d088ce807700ec0e5903a8103444c04e911a807705e40409123035e01040e190c70d7e074c01d85dd0bd244b489590af0fae4b6caec85470a9a16f4893403b9f7e171401d912881374bd440282f106a6448201dc1d3007603941fd807111fa10d43d687b5224e0dfc43a95d90a8e4cac578844d225e1b4c2404081808202048958181035e3efc0cb85e92251020635f83770082026c42980812249026e9208ffd0386431a040d5a521ca44a403cc5dd225901c647e80e5031d010609980451d36))))) (q (q (q (ReplayFast.packedGroup 6 0x24c04787710ef210bc27e94150875010e20d804500860e9c01d89d28087106c021804581662632021cea50a5a00ec0288ee10086274c6598711070216b40b684fc808714b4202402b865e00aa01ec62d102900ee0c28051005700cc01580311df100e64dc82e8802f1cb499d40139092064c0924001800205b400091251f7e004c1f38070802700ec83f803d007206bc0218013224e44941be8111017640ec96081c5002d00e60218001224a004c893803b20fe00e4894816d1f7e05ec01e80ed00fd00e602180010026449c892837d007641fc022816d1f7e05c401e912b043a0f9c81d95990176430c42988472246216cac284c30a32510401c40438002076c89284df009644ac270912d00d2014c892804b22560004021816d1f7e0f9c01d907f007a076c26f8013224e115c076804700ea140c3d792c1009a058c0828124809b4494025912b0002010c034816d1f7e0f9c01d907f007a03b403a87ad0f5e4d0442084e1225a137c026912302a6016400081db224a004c893803b20fe099c21a90c72ba64502034d125009644ac270912d00860004009912708ae17142ee912907be038c023c013224e00ec83f803d01da011c03a91230f6a21d423e843500b3400481d404b82e20002021c00102e2010c26f803b00b2007402582da80b3137c00081db0096058c018802b006607b2025c03b24d5010e0b68001a24a4284025800109ca061c8954001800200ec83f90a1020e004c893912506fa115c034808b00b21f5c78993412282105c2a3865900da44b42a690c700e606bc0e2903b008602943cc8273041e0964137911280e70764966406da24a004c893837d08ae4284000806d07a601643eb8f13082e1964314807308de1b2a039d1250026449c1be84572142000403683d300b21f5c78984170d6244ba02cd0a10076016483f406d807641fc429924100b3052c7fe82f1218e4d7c890404ba14244940099127007641fc7df803d0096199402c959880973efc00090a1224a137c27484e5225a44ac0ef85d9009656740bd404b8bb2077c01d907f007a004c893912506fa115c4f1912901da01d43d687b525aa210443a95cd2282105c025847e80a75674894404d83be004c893845728ce03b43d687b511aa210443a837b1dee248c025c6a90a8e16ec8974001807641fc85081070026449c8928457000244a40299123086e40ec0268fbf153a01b489681df0bba0b740258e7b00b3214c42b92410f6a02dcac1404d807641fc0838013224e115c02688e71fd2061c0d790c72256074c1ec84e50f7a0a4c3e64053a14200048949125008a014c81d80591f7e100403c912d03ae01ca03cc5dd2aad01ce02c8fbf030e44ac272803b20fe004c89395830fbe215c1f2959880b3004c8938059022a44aa02cc013224e0ffc2f481330531014e85080012252004c893912508ae00ec83f8f09218655ac0e281cd218e074c029911b24323efc01e80eb00b244ac1ff85e91f261244234960b0c7607c4346405987ce139403a82930f59014e8618059019a0f02000c03b20fe041c0099127224a0df4034808b008a10d4218903b2246016480091bf1fd206bc0e690c703a6014c07680ef1f7e446c0c3828f052a44ac88990fd09ca000410983c680a7074c01d907f020e4494009912700a61f5c6d892db0ed6066c2a6912d03be2a2c237912f05520ab488d828f2225014e0e98473007641fc0838013224e449422b80692b060c7c272912d2256077c0c38fbf02f600f403a80ff01361eb2013c6772579004e013807308ca3e4c1ea91250026448c049803b20fe011454480a105e644b42db90c7214213a40848053063d01ce8949125004e039c01380790026448c0398fbf28ce1eb497a8045063e027a03cc03b20fe041c0734073830e009a036c31f09d2014e3ef88571cf5004e013803b20fe01b481d8053224a01cc894801301d206c486381871f7e05ec12e87ad02e2428437689fb225901ce013846507fe3e4a013c027207601cc0268045015a0324896912b224a00ec83f807b218e0424013903b035e01e4036912280e70324896807b218e009c81d912b081e01147848fbf00e602040759129223611941e1912507ce03940d781cd013a23ccaf740e589c200ec83f90c30146448c261827521c9038e0b68fbe81930114544407b819244b42b381e500f606bc966407b80f644a489580c9225a11ac2b3932b224600ec83f80e32142041c3de87cd25aa089a071c0c90b2644b2064c02720760714013903b081e01ec89488e701033efc076807280f7009c81d840f008a3c24232807b225a02042b080c9035e239c05687a31f7e01cc01080eb0852446c34f83730bda4c8a064c0810ac200ec7a08f09008a009c81d807b225a1194895840f20fe032447380ad0f46430ca208fbf00e6008489180a301d610a42618b7522361a7c7a1960b1145032601381c520750206013903b038a55fa03dc56703ca27040199294804f44ac049803b20fe009c7df80e5224a0f9c47e807b218e06c43e780810026038c891407b804e3efc895912507ce23f43d9885b0f5e211c3d692d5081e03e4896803b20fe159c06485bd00f6448c26f84c306f20f3c28c8645258d0326207802701f244b42b38fbf225644941f3846b01ca44a400981af2b0e48fc09190a0804f44ac01d9125004e) (q (ReplayFast.packedGroup 6 0x134035805318062ff40038bdd0c862ffc3a2868f01ee026c1858bc71496019e1a288f080a7001c029804d178e019c9d8874300e9019e0038bdd068a01ac5fe8bf30d2a019c11580f717ea3a7c2c283510ede213441d8c01106223e434d870c80eb1e1c7eb83330d9d019e07f8c0300d6014c026800717ba2ff407b8bf30d2a01d40828c01020e56ac3518b95069646c4033410780d62ff45f98695020a300402680ff18060ad495c8066820b013407f8c0300a63e445d7873d000e2f7407b87670d36550cad58bfb17f2041490740ff809a3e445d7800717ba01ac5fe80f70d1e03fc5ca8bf300ea041c34f889d178d041e0358bfd0d1e2ebc39e800717ba03dc60086ab255604161a28bc681ff001c5ee80f702162fcc03ac053009a16142c08bf517f614cc2e8406b809a0ccc035804d2b720b9a035c05300ea001c5ee8237172a0d2c02680ef17ea03dc5f985850d321dbc41f80ff00d61e9207fc787112a1d7a07bc053009a1cac3968bfd17ea03be199854e80a703bc5d780531f220132077c00717ba2c1407f8bfb009a1cf407b8bf5020a2fdc3a38521095603bc3ee94e51386166441c87030ea9041658280ff000e2f743448e8e81ef001c5ee8b0501fe2fec2c1872d251e03be0038bdd05e22c141a68053009a03dc60186350d1e03bc5fe40f797e61a2c34a80f681ff01342a0878900a60ccc7bf40f798023b1c5fe4095abc21e0c12b86a701ed01d6199804c80a70134199805317ea01d4342804d243a0c2407f8239012903fe02685eb249902565fb8f4b17f5014e0038bdd009a0ccc0298f7317ee2fec1168bc680eb001c0268075012a2fd41998bdd18062c141a6804d00a63dcc5fb8bfb117e23243f1953f0e761a242c18a811e9236aa04ac00717ba2c142c3872d251d01d602682e5009a53ac5d78787000e1f7403a868905f61d7203acb05000e2f74026807517ee1a2474794eb175d01d6297804c80cf051c5ff404d80ea301400c8c05009a08ac0c18076809b30140338c0517e61ca40d185fd0d3a2e5400c8935175e0e4c0728b05000e2f7460281a3172a0d2c34e85fd03062f1c02685010cb6025207cc27b23a103be3a280ef26e61ddc54f40ef81da2ebc39e80ef000e08dc5ee806b2b1e2e52077c7450bf61a9c94c863881db1a84183405980b24eda075c195059e3d82074c7870d364c444b640e780960396531813f09f5038e1d3923a81af0d143b788310dba405c7b085a70e1e085c2a58f94819b1a4c42840c98d3617f41c78855083902ee139867f056609cc9188c150b0a1ca43ea406b980601ac5ee406d869e01b205bcd9b0e5e4edc02a40a58e5a484204fc3332a89002e248800a813b0ccc472409b8666046204acf4d053d023e4ab8b78810301c424a407f8bea20ea03ec5fd2a6101ee1d58934802b47048b88ff3237244d422b801480eb002460240718d421e3403885e300ea1df49bd81fe80eb1e3435080710bd21bec2f1836d03fe0dca038c6a10f1a01c42ee85d50df61bc421286e480e31a8403a86a10f1a17b403890c9084a1bca03ac78d005e1bc2039c715153d01c6350878d0bca1302036c5890d32206a034c3fd115d018695f914680b31a6c08b955c807b1e2c5ff403b807a08cc01d8ab30811014e29082a6802f1cec2cf801680a313ac9b4404fa11203bc1b3404d9dea4f8446c86a71052123a025c3931269011e3a494c6808b4b94243404380861eac01e803b0612001429a4043800a010c2fd803d043210cc01d83091d25010e8bb803d8a5a106c0c1803d00764edca3783af074e01140218ba92b1a26347708601081612348ac8485280a057490a8a9519963a641cd40458912421420540438306106c60b803d0906309c2c2872d2b1a4edc62e94b718b217c4021898d069e018458c40438d62305c3458ed904b62f6a01ec183276e106c8ff803d18ba317c60b8ba9008a316402386270ef622ac613804308263ba44548bdb068e1d3a021c1830836305c02386270ef622ac61385850e5a1ddc31185ff276e317462f804518b21aa401e8ba90b5e312c23c87a700862fc2023c41b03064edc62e8c5f008a316435485f7007a2ea460b800507260ebc1d583a7184e1cb4023804b1632317c27d840f0d5e0514625404b8966060c9db8c5d0c3e163c7708a291d2a06345e181e917b5011e60b85850726317462f85f71752011c20989c51dd222dc45a883f10d622cc62582031ef22fc2022c41b03064edc62e8c1718be001401d874b29762b249b985fb0f560e9c3b9804509663104027908b09b6312a022cf01264100f620d8183276e4d1c88e86a507260ebc1d585fb18b200f402286c50539011e8ff8c5d18be305c20986a9077a198a022c09523fe095c62e8c5f182e309c52f8585116a21ac224844b081e104c23c86af189500f635282288077001401d803d008a0ebc1d3817f15ad011601d803d02fe2b4a021c6230e464dba01ec41b0076060c02287ab18b2000402193b70d8600f2022c03b00fa14b40228401008e092c5b44047807601f4022822305be0942022c623297618040af8250808700eca37958d075e100c391931b000a33ac770403ba5221eac022803b01b2580c365403b808600ec0288950808b010c01d805112a2010c29686a1005201143789219271a1c8498d927f0875011629680d901ae) (ReplayFast.packedGroup 6 0x2f405f80c1010e022c04480a7015205d45138a65156e2f44348857b1ec2035c41787011d9105d6043808b010a02240b8886502e902a60bb8adc814f0714054858f02fa05fc51a80a70106021c0448a0d1ec220c4480936915623dbc2da883301c105fe2c780a7010e022c044817b02fe43d486a90f105220a3c1ab8e3f122a037c1e4952882ff020c043808b011211e44f78f61105a20c445489010cce4da49eb8a6f14ba25f4419822482fb3d6c4ef95a282f7021c0448a1713ce3af4432934d27a60d0c4df40a9838a02a45328add0d22163c0bd8a271db6020c043808b01122f441a28f61105a20c445489010cce4f5c56c897d0846180c0be87b920b61664780927913a905f6043808904d23b748688e3f0ede45ec525417b944e021c0458eeb0ae215bc256859914961b745e841759dca285c4f7817514c105de043808b011228d45068ac702eb49847b04171810e02249a6817114463d844fe4171910e021c0458efc82c705c47768087011215a40bb817502c628d450693f71ec22ac441884bc82f307843a3909b09fe189406f90be82ef05c423a8581010e022c042808902ea28d457b8a0d0d163d84223886b105d05d6043808b010a02247728865269a01dc0b9ca091ec228c20b8c0870116022450b8a7314de199c45b816f906205b67b089ee82c7291c51d8a5100ee300a065cd650195057e761826f05b20bb20aec98f0e7a557a0abc10129f23de20a9d3d51db505461a4833e82971fdc4c54145a56a199a08ec08b010a16a48204077811602140448ee51e1e199a034d30300d10126024860d16c501261008049023a05144f8814b19ba235c8fd9369028a052c08e82011af601dc60e414580120514078414b840201245f1811d81e20474004814582960514078414ba6020e3208ec049023a0bac6048f8d11b221e4525872917920d14426861326fe301a08ec64f0c8a292c3948695023a01dc60e8f1b11b221341a28bca823b306434a8a4b00121d4c394839d179a0d143b78953106209542888e5123de480472d40778e6a28642838efa80930024322814b023a01dc024839d1841012652594f3177a25f43988c210d2a14443088ef51e8e236446b88a510f2207c0fb84c500921c3c25284a324a60bf4157821106bd047615f80f080ef080403b811d1af631ec66c808d1aee144477a88d723f649e48f585991af20d943228d7c823b03c415f811d00ee05445cb81530c8a380a0a9c1530c8a33ea0a9c5111dea235c8fd80f100123d1c93c91eb0d4e16648b68153068a34ec2c78833099e06946a08649046a1e546a241538a224f6a0a8c00902970aac09b411d80120474155864f1c3904763228e1880ef040c08e82730c1a1d4c00c865300ee05160a085390e110476139801901e2002408e864f008e1aec22282772b8a49d4a70413f85ae1e0419195c3251904de3278046823b080409b8a4b0d2e183408e413786960efa049c09302070064078409397421a64a2783390e521dbc426883f11b22c44049810318861f9c60f4103814604ec2c68f4129f614047c68c2c8127024c6cb8d9d09ce349a049d58117a50246317919a80d3024404980d92559018eb0186a50462247401b40158276148c09b84fd24d24bcc3f1808d1e5212ac8868f41026e135c995813f02e61fe4a07835500ee0f8c031810304a201a400a413f811a443493492f31a5605b41028076826f077c9798f41248a49a41064133811a001a094c6a3058205da046c4ab2b5a200c09483a509563f0c3bd84d3011a34f2094c133000a0e942558fc3025248e401b815515e904a6934851f026e05540948f590aba4ee209bc005074a12ac7e1895c8267147c88681ff03ce0d6a092c67d240e1a02091cbf11632270c62541218a0646a2066c347019904665cb82b317bd045e28488e2822b1d141874113a602090a02cc78700b102ee3958d6080eb016478a878f06aa0192029c22f0545014601a8388808f014c6248047162e03ec6018051023e04ec6128c150a1e160c72b83971025014603a8c5f0666014c62480bb17de011c58b834d0b0603ec60182ef24e21c6408c8c250e5a143c028404780ea317c023814106660ba439294a280a303ec601805308f6305462488f71f0a2e9c11b8960808f02ec023807518be0ccc07d8c0300a63124612850f06aa01448c6852f186503ee0238bc100ea317c0298c490666106c6198f4b184a07e407d816f162d02ee03a87f718bd011e03a8c5f06562fbc05d8c3300ea317c2978075008e317a05dc05318924f4c58b834d06c64fbc41a407580ea30cc02988fb189101d64c3807517de001c197848b040231440c1823304763be41d3893480eb13dc0298c4905e201d4280879f0a2a49dc255804d01e224dc62840759e3e2f62029c987041207f40298bef162e01d462f872901e231440c181a3045608cc11d8ba70226309405d84b9182901d603a8bd881d31aec07441118cb20022087c3ab09a904162c284c8816316544cd405780ae02c2080c34b020900be017847080f3040403c4109805a0c42083c50b02ad04163498ed081ff08ec4a840f78c06177a03ac075187e07f458b81950afa0ccc13f94f1186501d60fe8b17139a30942c3872d04122fbc029834d05ca317c0788c51030608dc5d380bb0cfe4842029d4730032317a026c04d0666))) (q (ReplayFast.packedGroup 6 0x3d8450440118296022c4f38a3106921bf2006c08b0112003433388b7116a22a43f8883110d6004402c800300610166007814b010e02244878f611225004600880138296285a008c08b0112199c45b8831010e05b2006c14b1316003c0438089126628245188ad91ec220b4418886912024f5c4be951114a229bc04580850b1254ca001c68700220034001808701160214044834d0b120cec3a78ee3275a06fc23b80130745009e0458089069a3aec3f687f11152009a018c14b001e244c2c4868b1316054c04580850112199c3558077116a289c43587890b16149c7718449270a287c2398477147e28ac39d85ef0bea1542010c08701123d82007c98b029607f401883270062003c043808b010a416401090e68063003c1aa80870116021487781c520c1003e0188087001e16640308059132e279c4df834725e24e4493c405980c20d5402c800f1dda166401880870116021404480a112923d84aaf882d105e1c1c39e902d0f86223c2ac93c902022744ad589e08143021c044815d1325018602c800f1dda1d2476d8083010e0214a67812b064e0b5c7c8902b263a274c88f4059801e3bb4043808900b20d548684059810e022419690ce80a33af44ce40278cd21bfc3b740218392533a007c00f004e072401094cf06660d540449152804f00840428089208a02fc1aa4021801e00c404293670ffe009c9ce8021019615a48b1874512fa0144834903d0c66417a028c0310392057a010c031004e1ffc010863b229225f2010c6790062009c3ff800f00b201840288021006202d40cf81770142029e356897c804319e401387ff004202863a28638804325f485f80b50b961d1c356802080a300c4232805104d5018633c803101421e1c135803500c20e22050c0a100b2003c01880b5273a029c05786d3016a14bc01040af810a029c2e49064814f021483140a1838a003a02cc00f006219c405381c50142009c9b3808520ea172483b81c703b21df485f8759234609aa010c59f1561003e0188021004e00c401092bd004200c40438085011219c400790331de643ec02c80b921ee02bc07a90e10dae05dc51a8a0d0b1e3dbcaaf873b156102e685e8abe801f008433880310ffe02e4a268659001e050c7ad400f801e030c0608087010a409481a90291ac618b412240b9804219c40188087010a02e48188eef21f2016405780bd01ea1b5486f40af8f0e4eac37b4059806202d43c38059015d02e601086710062035c05c80b500b22b4439580ae817302e405e925d0ded02f60bb859f0b1e02f206bc7790f0e02d405c81770b3e02f67b78ab0817311e44ce8a17010a02240ab40b5810e021404480e8804300c404380850112432c86c80b50042037c86a80bd01ae02e486b85c901d3289c5e889ab15ba3d84767810081af035c01040bd804200c43c380bc81bf3d6c232869b0c1219f42c787da81af022404390db219600c405e8f5b0592435486686d7008d02f634d95ab288a1822057c087010a0224513863717a226ac5688f610d2e20b441887c30ede04042ba8ae515b90086044808721b6008456c86ab21a22b74a7583548043021c04490cb0062280486a80830b92435c0e680f3039602bc0e78021031204f205cc08701121d6c86740b588da432c0418087011203cc7ae90d0814f021c0428089144e2f444d595371ec21ce4416897d0f8603a40808adc8063029c0188085011618749ce9060806300c405a80a70172037c1ab80bd02360784065876701ed02e605c80bd814e432c9ce80a7017902e601880b5014e02e43a3874906aa046c0f080d6817302d405c83570236431485f80cb0ece45fa08dc0a7010e021481640b9816a35943b38031016a029c2138625006602e40f0958901ef05e406bc08520ce417c81084e91542167454d40b9814e021c042902d060240aa018c1df016a029c2d992370116021475f861d252a431408d80310e4e16fc042808b011241242378fa1017225f205fc08501120cb482140bd810a022482240b98fea093c82040b5814e021c04280b526f640b205ac7690b1e582c05e80b9017e029c0458085033e02d41ab9060817f292c043808914ca2f4460e8add0d220d147b0872d117102d63b4858f2c163bb405a8162817328d40bd8a26816b02e404180b5096902e605f8a39016b03540d080a70106035ca9d84230d3e1da42c7960b017204c40d2826922da1b2405a82a081af029c2c78083011602140448569209209a482d8131017102fe053819f0d3e163c3b4960b010602fc00f80d70e4215a433d816112fa093c08e40d78106029c3b4858f2c1602fc34f819f0262035c07b867b084202e207bc69f010a0224301897d01ee0a84823904d22ee18cc81c40f78c0625f404580850cf241cc315906e81af1a7c04580850112058406b90490cea081a06bc4210d9102fe34f81a1033e03dc05f803704d245b40b08190817f1a7c0d080f7033e00d41688530817b12b4a5140b58e8a3ffa053c0a70d4656ac0e28edb0f0e3f5c52580a902e221dc05a8a61144627f453f83450e5a210c345869515863cd455d40b58f0e021c0458efd0b3a223c47f80b5143649e425088cd137d02d6043808b1dfa223c47f8891106216740448f6124f227bc4fa89bd1f6a1d2494089ec8153021c0458089144e2adc5e88c1d279e3d82053c273016a) (q (ReplayFast.packedGroup 6 0xaa018c6471875009e73995111cd90086a6b8b9c8027281c4c440118e2e35bc3b292dd137624f4b018acd14f202644d6400f82660052006c1ad23b1000e4a48003001a20dcac0400d929220a40108003929e000c2a989770022011c038800f001a000c045896912de3bd444580090a2a257c03e804c8023253c001800d002200643ab864912fa000c0048201000e25dc162807b12ca141c4af40118e62000a007c0030012003c4a780070006020c4bb81830bfa08cc11d802b15660e42007c013129d00364a788d9001a003c00880138aa6000a008c8290006280c008801913b1003e00188d911b6006400181a3111220a440780030e52021c045800f141a264c3c786a100e22f4477e89fd10aa243c03689ee801f000c0c1822b001e00444c7400f810e0214044834706820a241698699138d00364a7800d11b2000c1008829001e27645018011810e02241a1400f8006068c46c92b7011602243338981010e06a40018201002226bc00789a7133a022c04388d911123a8c4d088671d7a3e244d5400f91b2219c00740118006080446c8867101e022c04280890d260044115828912ee0d3c483857712de3b944ac401184fa000a007c14d00a226aa006c0190007003c0a58011137e000c4cb8087001a1fa49a6950313cd0036018814b0006003c4cb834f010e02140098a27001a047c09d81bf0b0e286a006c00d1315004e0a5800f131600444df80310006265c1a7808913ce57840dd8831144624049b49279143e16643a384b30a5e13d2008c0310296000c0078997069e262c043808528e6289c2c181bd001e052c4c5824114361cb43f7803128e6289c2c1832d0006265c4f380cd1ef628d2007c031069a262c0438085001e3aec0de81b912de15f42c3811f12d23d8c4af400f8fde20f4a728030801b0ccc02092708007009c001800d001e004460e8ab70afa052c513898b010e022c044853b17a23d8407594f110561274383870f1542208caaf8747221a166427c92c913a900460a584bf0151000e007800d0296021c045801100e2000c5118a350afa004c751888f11fe44ec9eb897c802701c40a58a35001a288c4c58789010e286c030853305fe152405340039316000c008800f010e022c0428089069a004c2be805900de3d84075882f093a1fbc0df811f1f6e257a037c98b0f1201bc2c889f480b3004c2be834d00e2052c043808b01121cb475184a11122221c075883113de49bc0504013801a25a2008c003001e00340088abb02960034511834d13161e24037859114c202d453f40118006262c3c4800f011602242be801100260164057806f0b222a1c25080eb140502be1a6857d010e021403b87f1037901660a580870116021451580610d2a3a8c1ce80af1119004e2be898b0f12052c043808b010a3cec446886900de16440098a2b1e7e286a009c08701163cec44788ff0b4a129c2be808901d649e4a3989bc8023004c0438089002205bc4484011810e022c751898b0f1201bc2c88a588007003c00680870116022400888b5111e02e400180590afa3a8c79d8061069a4c4c9d6868b14d101864c587890296286c0308a1e80b300340a5808b0112288c55d834d275a16245304003801a003c00888b5111e02e443588b70fe222a40a5807100b2288c563800314c10166038800d001e262c3c48011116a223c05c88b7106222640a58083010e022c2be8ea31e76155c38080590b2214cc08781690a922fdc050864b12f9016650d8a91069a1a1c421401193161e2400680870116022400880b90cce19ac02c897d00e2152456385331d462a4205cc08701162b0c2be8ea31e76155454680d115550166043808b01123b043358abb12fa3a8c3a29259150d00464c5808b0112223c00880590cce19ac230814712f90166006814b14622b0c573834d0afa1cac428869514dd004644888310296021c0448173011602243358010801f003c013892900b2262c3c4800d001e2494043808b1d463cec48d892100c316440b44027801a003c043808b004e249477e8059912220c402c40278296009c1a4834d13cd009e2c1800d1316052c043808b010a009c5118efd11221fc40df811f299e26fc0dd89e6804f052c0068ebb02e21fa2006c0610296003451a8027001e244c50b8ebd0d222194434934d13ce160c043808906920d04381881c801b052c00780611226003434f898b0f0e4e8c50d8a1713ce0d2405a954d145502d604580850d2a0e743a780af90d20cea030c027010e0224018834d0b063aec3f487f1269a3d844f780771406009c0068087011200c475d87e9269a3d84030954d141901de39588f480c3021c044802700623aec3f4934d1ec21fb4434808b010a3b944f74031801e241a013c00d0d3e262c007815312de1e24182400d8296021c044800d0062009c5048a3115ee3d8441787ef1d76178456c4027801a00c40a58087011201840508077004e05444f340278b06021c0448f61004e1a2c4f740a1810e02245068f61146901de043808900ee3d842f08a2680ef17845e84061801a00c40458089105a20bc45487ef1d8219ac4be814b227628ac5758ebb0bc22b42018c00f011602244998059105a22a4760866b125a004689d897c801b003c0458089001a0044499814500b10046043808b0112160c0088ebb0fda1fa4454934d0cce) (ReplayFast.packedGroup 6 0x3eec5f24021801600c42dc80211b1a36542cf802b0666150c0908be080435334018400b801630e40138031007a008489d8753173a0d2c0364027804e00c407780550e7a0084037913b007a106c5ce914d1836302c33f834b070901560348bb680430d740348031004e0d54199809f001630e401e8055046e00848b4400b804e4f4c5db835d05e200c41aa8077001600842b6400b981601dc0188027010216042c28089183618340a08113010e198402683330a66002a044c031004e1434737828d010f050429b80b109625422040c07700621cf4013804712d6020461486430ca230ec02687452a1e30dc8a68479203a140c0968c1a810300c403b80470ca2106c0264077804e00c403b87191f8d01de80a803080cb192c026403180623104004808100ee09cc0328c3880ef021c04080771871021e0408c41001200c40328cae810300c4620806900121a6c3b380271e2e0122018cc4101022f9402380870e52068c5ce810b00622a9c60d4087808e31043278c38810302046208069040102163c780c88103020461c8c4100ee17f434e89350306001c1d3910f024902060048c4080ef068c620406b941e3f6c9b440658bfa0192034d3d3004d00de23b804c8063195403d804c804f00c403494cd00d600c40348b0d010200dc013872b2a2201dc5f28b9d186e1a5c4e14027804e344201bc06b18721cac0438b0d00ee01a4018803717ca15e461d8b9d010a1a5c3c391b11386484461e8c37056212243684087805601a2040c06915be00c203bc06b00ee30e2013c62907ee009c6cb94e51faa3a3c41a8e530b3247ec29594571f5d01de03b8081008e190c61d40858e5603ec3e48c3a810301a4018808501020ccc76f4085866229f2040c069010200ac2cb40818d4653ac3a18f5680ef01a401895110936302c034803700ee20fc04094e5161902061fb8be480d301a4620403180d23104199804d01021944023856b006102060358c388043008461f406b80d61a9411b80b680d701a4620808100d653340238be5004202043998085006e022464b8693010d02260108081006e1a44043c733014a306a042d32f1bfa16245b5408180d601a402380811881020e1aa8f2a8103001c010806b001a013433f8c0b176e11dc39e88c10d4e1aac3568c3d022a30ea036c007001a31040238bb717ca00842af873d26d6220461d86a7022a30f2035c069007a3102034c3b7006e0064078806b18722c34023806d00d101ae051822b00d61ca400c800901e21a6c61c8b0d173a302c2fe80e680eb0e4c072406b8032068c0788c3880d3068c5ce818304561ca425c8c0a806f2c341a48bce80531e0401b8237005100de1918861158a1a1403480370c0606cc08683cc806f007434280690ece00dc3c78ef10582451c4b840378f0200dc11b832b2bbd00de34280690f0208bc5628037046e0cac18d80190cd900a616381291d0d000e17880751d1e0bc4004800300ea539439b883529b220e446d91f5106e0bc403a80f10ea61ca403580810d36020c34680291c423a044108f9f1faa32f40468e6281070bc42e040818b3214043a995df1f5e0202035c83f069a1ca40358c0e810330cc8c583030b4a273473b407581e22c42001c6290ea6577c178800300121a6c31482f101e21d4c3468b1100521a9c1a6864d009a18a439b875326d60ac4aef869b05e9000e39b80f116220d344f9947929ca20dc41c88350fd6208c8fd87830c5a1adc35a8f5f05ee549c16a84e303ae310c288859d000605243eb92db033a3adca4b80970d8d0046008800c80e70d2c0038bf080db1b5436d894c80a7068c00685c100a501ae3488abc80cb0e3c20e4053801a00247528393030608ac02986a700e9014e39485fd00e200f40f886a100d6014c5c78aff01ca2ec2029ccef1e8d00f63fb94eb00e6014c95f86a10f0e1e6c0768065244611ccac8809d0a7656cc036825325960d64038804d07b6225c1c9803c80cb01cc02992cb06b201949db80532ac501f61aa80652ac501ce02987870d421bcc46280ed00e200ac19994392b16565a029c78700e613ca00fc2cd04e2007c0568052807b221401e406f8f120ccc4cf406d8ff6195c313405d8d42188403887fb0856017202fc6912955016e194848a8007000c3cb402380064a9a006c04d064a01b4006805f018a1e441ca92a302d604ec02d800700de008c474841f06ae1264a758f310a8a3fbc10c8e7e80df0c5c971917680db4a8c006805f018a1e44a398309072a016c22c806d00e21a8c37182bb0c761a32036d473072a016c093800d00be03140b5806d0f2201bc8e885b1010101b602f8309000e033c069806f051639d202fc00d00da49ac0c083ec801b2aa403e8325001a0b5c02f92d106124a8c09d83130e921d34346407d801a0c9416b8411001a056c19282d7061201f412383a907161d2418a800105d205ac00c806f18b2370c048407d85ae1d341c58246801b001c192807d11d22094006910d0a260ecc040c081092501f6192831700fa1d3416b917705cd01be00c806f18b101f6969800726f501be325868d00e2011a036c0fd001900e639186050071015616492b327d2018402a833d26b1015611b86a52a8a0bbc6cd805480c30164382822f1df1016611a916a80a3508c15b4041880e061c202402b813604ec7b4401d803a)))) (q (q (ReplayFast.packedGroup 6 0x6c058400b8056003c002c05d000a04ec4e7861b07520ec453a87750016023401584ab00ca02cc3a5802680bb04ec53a877b0a4618841c18cec801704ec4e7852307621a847a7813b25e63c8400580d30c3601743a5904b1f56077c064405d82763c843bc808d25e61a847a783b1001600ac069861b00ba07c4031818b09fa01e40ef83710df5018e046813b25e61a847a783b11e42002c01580d303e2055406385d301aa018cab140d58ef2488c49c86cb0df1031e06c80c681a7563430083832636501491e815901910236143813b0956147c04692fd221a10ec069408d8056147c93b808d01aa0cd405240d581aa08ac00285c303d60c8206ac51f24ee00ac00180b30be6023404c84ab01aa0e4cad640d5812a20ea069c51f1e421dd479483ad221a12ac17092fc81a31cb401040cf9e6a21f2066c0190016135a032c065008d01361f4804c8197142402640c98a8e16fa005c58d0015021e043800c80ab196c02a40398c0e00e2062d3010259030e3c08a1481831d2c55c40a98b12070204dc57f0fc1005e2bf8016812b02a404d89cd012902f61cc804c817311d4026401f800e007c43e80b903e602f205fc023102200c205ed303058502e600f887d163a4c0c16080d512e1007e981878f0d462b6c105848501c207bc3c786a304160b0432c801e816f045c02640038006314a039c00300e500460018010816b000c091408f8006023a059c00318b102c600184cc815f000c4e240ad80061492054c00312e9029e00185e6814b000c3f940a380062462050c0030cd9027e00183f4804b000c012409d800648c204dc003044102660018cc2812f000ca474095800651f2049c00315c502460018ab48117000c54b4089800638f2042c0031aa102060018da080fb000c6da407b8006383203bc0031b0101d60018b1880df000c625406d8006263202fc0031955013e0018d468097000c6a6404980062d1a022c00317b500f60018c168067000c6564031800630d2017c003175100a60018bf08047000c5e140218006309a00dc599005d0066256800a802b08cc7d28009806603fc5c540038006002403d803c8007002400185c500921d4c6078019066a024c00a8076803300f402489790a720152004c0030b8a0124525801900122c445e98c1f00061444398875711c220fc46f88a111ae47ec0248973181e006c3668021253e1a641dc803117d24a249ca804f0b42168c3c182a90045008600187310eae235c8fd8049068a0d1c5f480311741006e0248c0f00061cc43ab88df114200f42e280fb00be11e44da8f1f068e19243c985990b3e2fa45d08c4d001630b413e822f0e96163ca4f84b3046a1ee427f84f5008a1af2004c0030b8a292c0d1800917962e44288801b0042012a00dc00900062f2c0d18b910032006c1a58bc5042a2f3400185111dea237c45081830466022c01e85c5179201b407d8479136a19243c9859900522f52036cbc91296068c0c1803d000603fc04289b300de2f5a004c0190036068c0c1803d000600241a2834712862e645c98511042a2e6c5cb806d008e03fc04289b3174a01be65b800a80db3bd446f88a1030608cc04580030b8a11e44da86490f26166403780298016527c219858f008900260c181a3007a000c2e28a4b005200243f282f901fe14444d9914f0015002639881830466068c394884d001223e403640298346000c2e28a4b0cfe4a7c00493d311960b143e2401b8346000c2e28a4b1612006c57e851100961a645834019809206bc00c801b0692068c5e9401980061714525804900322f4c5e581a30a224a7c5c880218d322f2200cc1af0006171452580490032011c010851100ea1cc477a929f11b2235c470882923f620fcac08be9077200a404a8bba80eb000c00c80470042144477a88e1107e560400185111dea235c8fd87310b8a292c025803d0306068c04582330fca04d4036801d029d01b61358a370f0500860248729183e1a840c181a304562e640888c07184617f403a8ea48033000c024806d0042307c0c181070466306400c843280431b3400185c5149614440fa80030a221b342e28a4b0042012e025895280db000c2e28a4b009219246268c2100de1cc4288837480431a440248c0f034619fa001c049003202440108be918862eec0fe800280430064048807d007a01c407d812f00121a740d18081172619240378021247607f43ec839300d9020601e807101f604bc49a8693030608ac00485fd0d3a068c01e87290726020431f8b1b109a20dc04480e516064bb41b040898e522f7c08c921080fb060c00c8091001208cc11d81a300921964481803d0e522f9c5cf8089021601f40234091807a00740488183046602cc5598934812301241048c42811708ec0c140898aea097c52540878832056c81f4049826e040c9e9800902720122040c3a70bfa580c34e823313a626cc135812480fb01f49db4077988623ec616406d8e52042c03787ab00da068c1328b9880df068c5d1406d8e52042c0d18b9a80d300d40844055828203742e895090e1219840f58946807b003401e405385ae2b143c083230576518201ec009007a013432a8053008d004e3928012807b00243a980f880631e3c16086a3098e215400540279c8e1c9a010c69d0499002e010800b17c900860038031083600c4010800b0a7a) (q (ReplayFast.packedGroup 5 0x27c04c801f00061cac478401583fa005200dc0b9016d004e0038141260201a400995090a0200140428bd10036013c05c85048033001c36793010312015200ac009014e028404a801500061cac0038005284e00c200ac0070032002405380a100061cac04a910d2736005200fc0090051007604c8009014a001c0028031012a000c3958009000e509c00c813b266602d200dcbd10b02013a00bc095000e001405b808f21d900560038005017e01ba004c335000f007402e80070646002400a801f004a006c01080430062005c104806e8013017400e8861023e1e0416b8ac50646005400f80250012018c00d80032b8608f4321802d043e016c059820900a61d340b3831906120c3424e8021128a3f0200ec0230012011400a801f004a018c00e80030ae64d3405d88f9006602cc39e94132bc23dac353825710fa180c341840f0c1e000c00f8015005e008403a84a90079007601980b300ba005400486cd000e00fc63a832f003a0824173823313a62acc071889309ba0102019c0090d5a1ce40228063002a006c0178021068e1cb4955401f83f6017200ac05d000e00541368002802b002432180b3002a007c036805d000e0cbc296803900c2030401a803302ce030c17194f706d20f72019c05d065e00ca01ac035065e0164ab2819880671ea41744015807a008402e8031002a000c104806b00dd007e01e80210012018c068805d00361e044308237023e000c00f8031093e190c08280b310fe21441f880ac803f01743c0822f158a01b4043401581560172004c04700360194039803b00120bbc08f802100de251404d80308013011c032807300ba001c00f8015007e0024019823304763be2019c04700ca01cc01d8a4b00ba007c00d860f005e01bc01884b7068e011200ac03b128a01bc01d8a4b00ba007c00d803300be022400a860f096e0d1c025403380ba218408f822b0076292c00f801b013600cc00a8003010a0d1c257839d00f5005602e8007003e00ec430811f002a006c04580930c32026c048403b80ba001c00e852d00f200ec02195f680f30174003852d00f23cdc9b7816513f101e602e801f027e00fc003852d003a2e2c03c87250e3e1c64171860b216e2554206805d1276001a03cc05d003e07ec012860f05d2047c03a802f015200f2039c20900b90196197805c80c700f42c2802080bb0084396801b005200f42c280670089006e00d803d0d3200ba013c0030d2a00f200dc03d0d2a1a2c0678002801f1e8c79940058a460012005c07f10f90016046802b000a000c01e80bd221a008c8e8873d01f221f4005802f00e61cac93b80752c0e45bc47c878508e6) (ReplayFast.packedGroup 4 0x4144001c00700060a14017800f000e04ec001800b00e20014004809703120332004c003000e001400895150f0a240447f883f1142000c0058071003200240528095000e0a1c0028363010222f42e6400f807a00640038003002200241aa8f3d001601c434c80b4801700bc01e8019015e028c00482c9013a00640528095000e000c1438013006e002c00792110091004e05180090592027400c80a5012a001c001801100fa48447958eb3078a015a005c00b00120b2404e8019000e000c1438037001e0cdc25c400f801e3aca005c01301460e4c004809d0016011a009c003000e0024164809d0022020a005c0190012029404a800b242201da005c019012a0024052800700060a1c01b80af21d9000e0018019003a000e013801f00061cac004800b012a029c478400b800e0314003800500260254010800b00f61cec065851c8017008400980950046002400f80030e56001c0028695017a005c053876f1086006c005883b106247ec042869f0e19004e00a806f003200f400186950025008e01e801500de008c00186150032004e2c08003002a007c39580670025008e00186150e5600240038005012a0084053801b0061008600a806e802f000c05e8009014a026439580b9002d005600a878d000e1644004800d06aa07fc9e68019012a))) (q (ReplayFast.packedGroup 2 0x3eec47280010d92508c23780da8003003400580031f7618a41298001000a55242ed8051001100360018629001e150c00180051f7623943648c2b0b8e508c237800c801f002c0018fbb001e1ec48c8400f8c52094c3168000801b463c803918c8017150c0014009800229248d684e32155001e56f800c800b) (q (ReplayFast.packedGroup 1 0x2c0008c45001230bc015854320f63082005c003245200261b5918706d60fbc0268fdc800300041b5862904a64752000c00329ce000c314800d0016) (ReplayFast.packedGroup 0 0x30666000c00389630006002420d8003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37288 : (runProg 6 (evenMask 217) (s37288,get4 s37288 0) p37288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h31 h52 h63 h64 h76 h80 h84 h87 h90 h93 h94 h99 h102 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z6860,(R u1 Z3 1)⟩,⟨(R u80 Z799 80),(R Z4396 u93 93),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1857,(R (R Z5134 u20 20) u84 84),Z1857,Z1857⟩,⟨(R u121 Z2542 121),(R Z5711 u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3722,Z7101,(R Z190 u84 84)⟩,⟨Z1088,Z4560,Z1088,Z1088⟩,⟨Z2055,Z5241,Z2055,Z2055⟩,⟨Z2770,Z5838,Z2770,Z2770⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3886,(R Z7502 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1368,(R (R (R Z4907 u20 20) u84 84) u93 93),Z1368,Z1368⟩,⟨Z2242,Z5466,Z2242,Z2242⟩,⟨(R u57 Z2936 57),Z6380,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4175 u20 20) u84 84),Z7729,(R u76 Z587 76)⟩,⟨(R u1 Z1677 1),Z5034,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2362 62),(R Z5606 u102 102),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6735,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3574,(R Z6908 u31 31),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4436,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1911,(R (R Z5152 u20 20) u84 84),Z1911,Z1911⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5738 u102 102),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z270,Z3762,(R Z7217 u28 28),Z270⟩,⟨(R Z1127 u94 94),Z4595,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5265 u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2809 126),(R Z6004 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4087,(R (R Z7588 u28 28) u31 31),(R (R Z461 u12 12) u26 26)⟩,⟨Z1393,(R Z4926 u102 102),Z1393,Z1393⟩,⟨Z2271,(R Z5509 u93 93),Z2271,Z2271⟩,⟨(R u121 Z2961 121),Z6472,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z632,Z4215,(R Z7754 u28 28),Z632⟩,⟨Z1735,(R (R Z5067 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u63 Z2409 63),Z5636,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3325,Z6759,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z6965,(R u1 Z39 1)⟩,⟨Z935,Z4478,Z935,Z935⟩,⟨Z1940,(R (R Z5170 u20 20) u84 84),Z1940,Z1940⟩,⟨(R Z2665 u99 99),Z5765,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z309 7),Z3826,(R Z7274 u99 99),(R u7 Z309 7)⟩,⟨Z1223,Z4632,Z1223,Z1223⟩,⟨Z2145,Z5300,Z2145,Z2145⟩,⟨Z2863,Z6084,Z2863,Z2863⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4122 u20 20) u84 84),(R Z7617 u99 99),(R u90 Z485 90)⟩,⟨(R Z1472 u61 61),Z4982,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u76 Z2287 76),(R (R Z5537 u93 93) u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u57 Z3033 57),(R (R Z6544 u28 28) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z678 u16 16),Z4320,(R Z7783 u31 31),(R Z678 u16 16)⟩,⟨Z1771,(R (R Z5099 u20 20) u84 84),Z1771,Z1771⟩,⟨(R Z2452 u127 127),(R Z5661 u102 102),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3382,(R Z6809 u31 31),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3668,(R Z7003 u31 31),Z88⟩,⟨Z1044,(R Z4523 u102 102),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z5208 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2735,Z5800,Z2735,Z2735⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3864,Z7350,(R (R u71 Z333 71) u87 87)⟩,⟨(R u90 Z1316 90),Z4666,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2194,Z5437,Z2194,Z2194⟩,⟨(R Z2902 u64 64),Z6252,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z538,(R (R Z4152 u20 20) u84 84),(R Z7659 u31 31),Z538⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5006 u102 102),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2330,(R Z5577 u93 93),Z2330,Z2330⟩,⟨(R Z3120 u122 122),(R Z6636 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z742 71),Z4359,Z7845,(R u71 Z742 71)⟩,⟨(R u52 Z1824 52),(R (R Z5117 u20 20) u84 84),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2491,Z5687,Z2491,Z2491⟩,⟨Z3441,(R (R Z6841 u28 28) u99 99),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R Z6865 u99 99),(R u1 Z7 1)⟩,⟨(R u80 (R u76 Z803 76) 80),(R Z4407 u93 93),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R (R Z5139 u20 20) u84 84) u102 102),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u121 Z2550 121),(R Z5715 u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3735,(R (R Z7130 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1101,Z4568,Z1101,Z1101⟩,⟨Z2073,Z5248,Z2073,Z2073⟩,⟨(R u62 Z2777 62),Z5860,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4052 u20 20) u84 84),(R Z7525 u28 28),(R u1 Z392 1)⟩,⟨Z1375,(R (R Z4911 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2247,Z5474,Z2247,Z2247⟩,⟨(R u57 Z2941 57),(R Z6412 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R Z4182 u20 20) u84 84),(R (R Z7735 u28 28) u31 31),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u65 Z1694 65),Z5043,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2368 62),Z5613,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R u126 Z3302 126),Z6742,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,Z6921,(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z4444,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u102 102),(R (R Z5157 u20 20) u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2613,(R Z5743 u102 102),Z2613,Z2613⟩⟩,⟨⟨Z290,Z3780,(R (R Z7248 u28 28) u31 31),Z290⟩,⟨(R u7 Z1139 7),Z4604,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2100 57),Z5273,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2826,Z6020,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z470 76),Z4095,(R Z7592 u28 28),(R u76 Z470 76)⟩,⟨(R u76 Z1426 76),Z4935,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2275 76),(R Z5519 u93 93),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6496 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z649 u93 93),Z4224,(R Z7763 u28 28),(R Z649 u93 93)⟩,⟨Z1746,(R (R Z5071 u20 20) u84 84),Z1746,Z1746⟩,⟨(R u63 Z2417 63),Z5641,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3339,Z6766,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z6976,(R u1 Z43 1)⟩,⟨Z943,Z4490,Z943,Z943⟩,⟨Z1949,(R (R Z5175 u20 20) u84 84),Z1949,Z1949⟩,⟨(R u52 Z2671 52),Z5772,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3833,(R Z7325 u99 99),(R u7 Z315 7)⟩,⟨(R (R Z1230 u84 84) u87 87),Z4640,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2161,Z5307,Z2161,Z2161⟩,⟨(R (R Z2876 u87 87) u127 127),Z6172,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7631,(R Z515 u12 12)⟩,⟨(R u62 Z1510 62),(R Z4991 u102 102),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2304,(R Z5544 u93 93),Z2304,Z2304⟩,⟨(R u121 Z3048 121),(R Z6557 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z683,(R Z4328 u102 102),(R Z7795 u31 31),Z683⟩,⟨Z1782,(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),Z1782,Z1782⟩,⟨Z2459,Z5666,Z2459,Z2459⟩,⟨Z3388,Z6814,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3675,(R Z7008 u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,(R Z4531 u102 102),Z1056,Z1056⟩,⟨(R u71 Z2013 71),Z5219,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2744 u61 61),Z5812,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z3874,(R Z7357 u28 28),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z4680,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2207,Z5445,Z2207,Z2207⟩,⟨Z2913,(R Z6268 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4159 u20 20) u84 84),(R (R Z7688 u28 28) u31 31),(R u76 Z575 76)⟩,⟨Z1637,Z5012,Z1637,Z1637⟩,⟨Z2339,Z5588,Z2339,Z2339⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6660,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4372 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u52 Z1828 52),(R (R Z5121 u20 20) u84 84),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u80 Z2498 80),Z5691,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3451,(R Z6845 u28 28),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3530,Z6871,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4414 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1876,Z1876⟩,⟨(R u52 Z2563 52),(R Z5726 u102 102),(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3741,(R Z7139 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z4579,Z1108,Z1108⟩,⟨(R Z2077 u102 102),Z5255,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u62 Z2786 62),Z5869,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4068 u93 93),(R Z7548 u99 99),(R u65 Z421 65)⟩,⟨Z1384,(R (R Z4915 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2254,Z5482,Z2254,Z2254⟩,⟨(R (R u57 Z2948 57) u61 61),Z6432,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z605,Z4196,(R (R Z7740 u28 28) u31 31),Z605⟩,⟨(R Z1706 u99 99),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2386 126),Z5619,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3306 126),Z6748,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z6927,(R u65 Z31 65)⟩,⟨Z897,Z4455,Z897,Z897⟩,⟨Z1925,(R (R Z5161 u20 20) u84 84),Z1925,Z1925⟩,⟨Z2630,(R Z5750 u102 102),Z2630,Z2630⟩⟩,⟨⟨(R Z297 u102 102),Z3803,(R Z7253 u28 28),(R Z297 u102 102)⟩,⟨Z1182,Z4611,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z5289,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z2836 63),Z6056,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z477 76),Z4102,(R (R Z7598 u31 31) u99 99),(R u76 Z477 76)⟩,⟨(R u90 Z1433 90),(R Z4967 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2279,(R Z5524 u93 93),Z2279,Z2279⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6512,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z657,Z4232,(R Z7770 u31 31),Z657⟩,⟨Z1758,(R (R (R Z5091 u20 20) u84 84) u102 102),Z1758,Z1758⟩,⟨Z2432,Z5647,Z2432,Z2432⟩,⟨Z3353,(R Z6772 u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,Z6986,(R u65 Z64 65)⟩,⟨(R Z967 u84 84),Z4499,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z5180 u20 20) u84 84),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2678 52),Z5786,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u71 Z319 71),Z3840,(R Z7334 u31 31),(R u71 Z319 71)⟩,⟨Z1235,Z4651,Z1235,Z1235⟩,⟨Z2177,(R Z5419 u93 93),Z2177,Z2177⟩,⟨Z2882,(R Z6200 u31 31),Z2882,Z2882⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4140 u20 20) u84 84),Z7639,(R u76 Z520 76)⟩,⟨Z1585,Z4995,Z1585,Z1585⟩,⟨(R Z2316 u61 61),(R Z5557 u93 93),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R Z3069 u127 127),(R (R Z6576 u31 31) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z705,Z4339,Z7808,Z705⟩,⟨Z1790,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1790,Z1790⟩,⟨(R (R Z2480 u16 16) u64 64),Z5672,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3415,Z6821,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3690,Z7023,Z141⟩,⟨(R (R Z1075 u87 87) u93 93),(R Z4540 u102 102),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R Z2024 u99 99),(R Z5225 u93 93),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2755,Z5821,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z361 71),Z3878,(R Z7365 u31 31),(R u71 Z361 71)⟩,⟨Z1341,Z4696,Z1341,Z1341⟩,⟨Z2228,Z5449,Z2228,Z2228⟩,⟨(R Z2925 u116 116),Z6276,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z4164 u20 20) u84 84),(R Z7701 u31 31),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u80 Z1649 80),Z5016,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2346,Z5592,Z2346,Z2346⟩,⟨(R u126 Z3195 126),Z6708,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4380 u93 93) u102 102),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u52 Z1832 52),(R (R Z5125 u20 20) u84 84),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2507,Z5698,Z2507,Z2507⟩,⟨Z3458,(R Z6851 u31 31),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R Z6891 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z4428 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,(R (R Z5148 u20 20) u84 84),Z1895,Z1895⟩,⟨Z2585,(R Z5733 u102 102),Z2585,Z2585⟩⟩,⟨⟨Z265,Z3756,(R Z7154 u99 99),Z265⟩,⟨Z1121,Z4590,Z1121,Z1121⟩,⟨Z2081,(R Z5261 u102 102),Z2081,Z2081⟩,⟨(R u62 Z2792 62),Z5984,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4082,Z7577,(R u65 Z430 65)⟩,⟨Z1389,(R (R Z4919 u20 20) u84 84),Z1389,Z1389⟩,⟨(R Z2266 u12 12),Z5496,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z2957 121),(R Z6456 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z615,Z4204,(R (R Z7749 u28 28) u99 99),Z615⟩,⟨Z1724,(R (R Z5063 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2401,Z5628,Z2401,Z2401⟩,⟨Z3319,(R Z6755 u31 31),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z6959,Z35⟩,⟨Z909,Z4464,Z909,Z909⟩,⟨Z1933,(R (R Z5166 u20 20) u84 84),Z1933,Z1933⟩,⟨(R Z2661 u116 116),Z5757,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3818,(R Z7260 u31 31),(R u7 Z305 7)⟩,⟨(R Z1205 u20 20),Z4624,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),Z5295,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2848,(R Z6065 u31 31),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z481 76),Z4112,(R Z7612 u99 99),(R u76 Z481 76)⟩,⟨Z1464,(R Z4973 u93 93),Z1464,Z1464⟩,⟨(R u76 Z2283 76),(R Z5530 u93 93),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6524,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z673 u16 16),Z4244,(R (R Z7778 u31 31) u99 99),(R Z673 u16 16)⟩,⟨Z1762,(R (R Z5095 u20 20) u84 84),Z1762,Z1762⟩,⟨(R Z2448 u127 127),(R Z5654 u102 102),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3373,(R Z6799 u99 99),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R Z6995 u28 28),(R u65 Z68 65)⟩,⟨Z1030,(R Z4515 u102 102),Z1030,Z1030⟩,⟨(R u7 Z1992 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2719,Z5796,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z326 71),Z3859,Z7340,(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z4659,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2186 u122 122),(R Z5432 u102 102),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u52 Z2890 52),Z6224,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u76 Z526 76),(R (R (R Z4147 u20 20) u84 84) u102 102),(R Z7654 u31 31),(R u76 Z526 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5000,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2321 u61 61),(R Z5572 u93 93),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3103,(R Z6585 u31 31),Z3103,Z3103⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4347,(R Z7827 u99 99),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1820,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1820,Z1820⟩,⟨(R u80 Z2487 80),Z5678,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3425,(R Z6830 u31 31),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3708,(R Z7044 u31 31),(R (R Z165 u12 12) u20 20)⟩,⟨Z1079,(R Z4548 u102 102),Z1079,Z1079⟩,⟨Z2044,Z5235,Z2044,Z2044⟩,⟨Z2764,Z5826,Z2764,Z2764⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3882,Z7391,(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R Z1363 u28 28) u31 31),Z4712,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2238,(R Z5458 u102 102),Z2238,Z2238⟩,⟨(R Z2929 u116 116),Z6352,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z4168 u20 20) u84 84),(R Z7713 u99 99),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u1 Z1663 1),Z5027,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2354 62),(R Z5600 u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3202 126),(R Z6724 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z4386 u93 93),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1836,(R (R Z5130 u20 20) u84 84),Z1836,Z1836⟩,⟨(R u57 Z2521 57),Z5705,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3500,(R Z6856 u99 99),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,Z6862,(R u1 Z4 1)⟩,⟨(R u80 Z800 80),(R Z4399 u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1859,(R (R Z5135 u20 20) u84 84),Z1859,Z1859⟩,⟨(R u121 Z2544 121),(R Z5712 u102 102),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z194,Z3725,Z7112,Z194⟩,⟨Z1090,Z4562,Z1090,Z1090⟩,⟨Z2061,Z5243,Z2061,Z2061⟩,⟨Z2771,Z5840,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z370 71),Z3966,Z7506,(R u71 Z370 71)⟩,⟨Z1369,(R (R Z4908 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2243,Z5467,Z2243,Z2243⟩,⟨(R u57 Z2937 57),Z6404,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4176 u20 20) u84 84),Z7731,(R u76 Z588 76)⟩,⟨(R u1 Z1678 1),Z5036,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 Z2364 62),Z5608,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6738 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3575,Z6911,(R u65 Z24 65)⟩,⟨(R u65 Z851 65),Z4439,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1914,(R (R Z5153 u20 20) u84 84),Z1914,Z1914⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5739 u102 102),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z271,Z3763,Z7221,Z271⟩,⟨(R Z1128 u94 94),Z4596,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2091 57),(R Z5266 u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z2813 126),Z6008,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4088,(R Z7589 u28 28),(R Z462 u12 12)⟩,⟨(R u90 Z1421 90),Z4927,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2272 76),(R Z5511 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z2962 121),Z6476,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z638,Z4216,(R Z7755 u28 28),Z638⟩,⟨Z1736,(R (R Z5068 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u63 Z2411 63),Z5638,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3326,Z6760,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3627,(R Z6972 u28 28),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),Z4480,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1943,(R (R Z5172 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u52 Z2667 52),Z5768,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 Z310 7),Z3827,Z7283,(R u7 Z310 7)⟩,⟨Z1224,Z4635,Z1224,Z1224⟩,⟨Z2151,Z5301,Z2151,Z2151⟩,⟨(R (R Z2873 u87 87) u127 127),Z6092,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4124 u20 20) u84 84),Z7619,(R u90 Z486 90)⟩,⟨(R (R Z1473 u31 31) u61 61),Z4984,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u76 Z2288 76),(R (R Z5538 u93 93) u102 102),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u57 Z3034 57),(R Z6545 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 Z679 80),Z4322,(R Z7787 u31 31),(R u80 Z679 80)⟩,⟨Z1776,(R (R Z5100 u20 20) u84 84),Z1776,Z1776⟩,⟨(R Z2453 u127 127),Z5663,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3384,Z6810,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R Z7004 u31 31),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z4524 u102 102),Z1046,Z1046⟩,⟨Z1998,Z5209,Z1998,Z1998⟩,⟨(R Z2740 u61 61),Z5802,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z334,Z3866,(R (R Z7353 u28 28) u31 31),Z334⟩,⟨(R u90 Z1322 90),Z4668,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2196,Z5441,Z2196,Z2196⟩,⟨Z2907,(R Z6256 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z545,(R (R Z4154 u20 20) u84 84),(R Z7667 u99 99),Z545⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R Z5007 u102 102),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2332,(R Z5578 u93 93),Z2332,Z2332⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6644 u99 99),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z745 71),Z4360,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,(R (R Z5118 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u80 Z2493 80),Z5688,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3443,(R Z6842 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3525,(R Z6866 u99 99),(R u1 Z11 1)⟩,⟨(R u80 Z804 80),(R Z4408 u93 93),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R Z1869 u99 99) u116 116),(R (R (R Z5140 u20 20) u84 84) u102 102),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u121 Z2551 121),(R Z5718 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3737,(R Z7131 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1102,Z4572,Z1102,Z1102⟩,⟨Z2074,Z5249,Z2074,Z2074⟩,⟨(R u62 Z2780 62),Z5863,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4056,(R Z7533 u31 31),(R u1 Z398 1)⟩,⟨Z1377,(R (R Z4912 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2248,Z5475,Z2248,Z2248⟩,⟨(R u57 Z2945 57),(R Z6416 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4183 u20 20) u84 84),(R (R Z7736 u28 28) u31 31),(R u76 Z596 76)⟩,⟨(R u65 Z1695 65),Z5044,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2377 126),Z5615,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3303 126),Z6743,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z6922 u28 28),(R u65 Z28 65)⟩,⟨Z864,Z4447,Z864,Z864⟩,⟨(R Z1921 u102 102),(R (R Z5158 u20 20) u84 84),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u52 Z2619 52),(R Z5744 u102 102),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z294,Z3782,(R (R Z7250 u28 28) u99 99),Z294⟩,⟨(R u7 Z1141 7),Z4607,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),Z5275,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z2827 63),Z6040,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u90 Z472 90),Z4096,(R Z7593 u28 28),(R u90 Z472 90)⟩,⟨Z1427,Z4954,Z1427,Z1427⟩,⟨Z2276,(R (R Z5521 u93 93) u102 102),Z2276,Z2276⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6497 u31 31),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z650 u93 93),Z4227,(R Z7765 u28 28),(R Z650 u93 93)⟩,⟨Z1752,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1752,Z1752⟩,⟨Z2423,Z5643,Z2423,Z2423⟩,⟨Z3341,Z6767,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z6978,(R u1 Z44 1)⟩,⟨Z958,Z4491,Z958,Z958⟩,⟨Z1950,(R (R Z5176 u20 20) u84 84),Z1950,Z1950⟩,⟨(R u52 Z2672 52),Z5776,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3835,Z7326,(R u7 Z316 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z4642,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2162,Z5308,Z2162,Z2162⟩,⟨(R (R Z2877 u87 87) u127 127),Z6188,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7633 u28 28),(R Z517 u12 12)⟩,⟨(R u62 Z1515 62),Z4992,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2308,(R Z5548 u93 93),Z2308,Z2308⟩,⟨(R u121 Z3058 121),(R Z6560 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 Z689 80),Z4332,(R Z7798 u99 99),(R u80 Z689 80)⟩,⟨Z1787,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1787,Z1787⟩,⟨(R Z2475 u64 64),Z5667,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3390,Z6815,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3677,Z7011,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z4532 u102 102),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2018 71),Z5220,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2745 u61 61),Z5814,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z3875,(R Z7358 u28 28),(R u7 Z340 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z4683,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2210,Z5446,Z2210,Z2210⟩,⟨Z2914,Z6269,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4160 u20 20) u84 84),(R Z7691 u28 28),(R u76 Z576 76)⟩,⟨(R u80 Z1638 80),Z5013,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2342,Z5589,Z2342,Z2342⟩,⟨(R u62 Z3192 62),Z6664,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4374 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1829,(R (R Z5122 u20 20) u84 84),Z1829,Z1829⟩,⟨(R u80 Z2499 80),Z5693,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3452,(R Z6848 u31 31),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,Z6874,(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z4416 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R (R (R Z5144 u20 20) u84 84) u102 102),Z1879,Z1879⟩,⟨(R u52 Z2572 52),(R Z5729 u102 102),(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3752,(R Z7145 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1112,Z4580,Z1112,Z1112⟩,⟨(R Z2078 u102 102),Z5256,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 Z2787 62),(R Z5918 u31 31),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4071,(R Z7568 u28 28),(R u65 Z422 65)⟩,⟨Z1386,(R (R Z4916 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2256,Z5488,Z2256,Z2256⟩,⟨(R u121 Z2954 121),Z6436,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z606,(R Z4199 u93 93),(R (R Z7741 u28 28) u99 99),Z606⟩,⟨Z1712,(R (R Z5060 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u126 Z2390 126),Z5623,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3315 u127 127),Z6752,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z6929,(R u65 Z32 65)⟩,⟨(R u90 Z899 90),Z4456,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1927,(R (R Z5162 u20 20) u84 84),Z1927,Z1927⟩,⟨Z2632,Z5753,Z2632,Z2632⟩⟩,⟨⟨(R Z298 u102 102),Z3806,(R Z7254 u28 28),(R Z298 u102 102)⟩,⟨Z1197,Z4614,Z1197,Z1197⟩,⟨(R u121 Z2121 121),Z5290,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 Z2839 63),Z6057,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4107,(R Z7599 u31 31),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z4970 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2280,(R Z5525 u93 93),Z2280,Z2280⟩,⟨(R u57 Z3020 57),Z6513,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z659,Z4236,(R Z7772 u31 31),Z659⟩,⟨(R Z1759 u102 102),(R (R Z5092 u20 20) u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2434,Z5648,Z2434,Z2434⟩,⟨Z3355,Z6773,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,Z6988,(R u65 Z65 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z4502,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1986 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z2680 52),Z5790,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3841,Z7337,(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z4652,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,(R Z5425 u93 93),Z2180,Z2180⟩,⟨(R u52 Z2884 52),(R Z6208 u99 99),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4142 u20 20) u84 84),(R (R Z7643 u28 28) u31 31),(R u76 Z522 76)⟩,⟨(R (R Z1600 u87 87) u93 93),Z4996,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2318 u61 61),(R Z5559 u93 93),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3071,(R Z6577 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),Z4340,(R Z7819 u99 99),(R u7 Z716 7)⟩,⟨Z1791,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1791,Z1791⟩,⟨Z2482,Z5673,Z2482,Z2482⟩,⟨Z3417,(R Z6822 u99 99),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3691,Z7026,(R (R Z162 u12 12) u20 20)⟩,⟨Z1076,(R Z4543 u102 102),Z1076,Z1076⟩,⟨Z2030,(R Z5228 u93 93),Z2030,Z2030⟩,⟨Z2757,Z5823,Z2757,Z2757⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3879,(R Z7377 u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1355,Z4700,Z1355,Z1355⟩,⟨Z2234,Z5450,Z2234,Z2234⟩,⟨(R Z2926 u116 116),Z6281,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4165 u20 20) u84 84),(R Z7702 u31 31),(R u76 Z580 76)⟩,⟨(R u80 Z1652 80),Z5018,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2347,Z5593,Z2347,Z2347⟩,⟨(R u126 Z3197 126),Z6714,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z4382 u93 93),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1833,(R (R (R Z5127 u20 20) u84 84) u102 102),Z1833,Z1833⟩,⟨(R u57 Z2509 57),Z5700,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3488,(R Z6852 u31 31),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z6892 u31 31),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4431,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,(R (R Z5149 u20 20) u84 84),Z1897,Z1897⟩,⟨Z2596,(R Z5734 u102 102),Z2596,Z2596⟩⟩,⟨⟨Z267,Z3757,(R Z7155 u99 99),Z267⟩,⟨(R Z1123 u94 94),Z4591,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2082 u102 102),(R Z5262 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z2800 126),Z5988,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4083,(R Z7578 u28 28),(R u65 Z431 65)⟩,⟨Z1390,(R Z4923 u93 93),Z1390,Z1390⟩,⟨(R Z2267 u12 12),Z5497,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u121 Z2958 121),(R Z6457 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z621,Z4206,(R (R Z7750 u28 28) u99 99),Z621⟩,⟨Z1726,(R (R Z5064 u20 20) u84 84),Z1726,Z1726⟩,⟨Z2402,Z5630,Z2402,Z2402⟩,⟨Z3321,Z6756,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,(R Z6961 u28 28),(R u1 Z36 1)⟩,⟨(R u90 Z910 90),(R Z4471 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1934,(R (R Z5167 u20 20) u84 84),Z1934,Z1934⟩,⟨(R (R Z2662 u99 99) u116 116),Z5758,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R Z7261 u31 31),(R u7 Z306 7)⟩,⟨Z1206,Z4627,Z1206,Z1206⟩,⟨(R u121 Z2128 121),Z5296,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2852,(R Z6068 u31 31),Z2852,Z2852⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4114,(R Z7613 u99 99),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z4977 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u76 Z2284 76),(R (R Z5534 u93 93) u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6532,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z675 u16 16),Z4248,(R (R Z7779 u31 31) u99 99),(R Z675 u16 16)⟩,⟨(R Z1763 u102 102),(R (R Z5096 u20 20) u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2449,(R Z5655 u102 102),Z2449,Z2449⟩,⟨Z3375,Z6800,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R Z6996 u28 28),(R u65 Z69 65)⟩,⟨Z1032,(R Z4516 u102 102),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R (R Z5187 u20 20) u84 84),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2723,Z5797,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z327 71),Z3860,Z7342,(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4660,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2187 u122 122),Z5433,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u52 Z2891 52),Z6244,(R u52 Z2891 52),(R u52 Z2891 52)⟩⟩,⟨⟨(R u76 Z529 76),(R (R (R Z4148 u20 20) u84 84) u102 102),(R Z7655 u31 31),(R u76 Z529 76)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5002 u102 102),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2323,(R Z5573 u93 93),Z2323,Z2323⟩,⟨Z3116,(R Z6592 u31 31),Z3116,Z3116⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4348,(R Z7831 u99 99),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u52 Z1821 52),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2488,Z5680,Z2488,Z2488⟩,⟨Z3427,Z6833,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3710,Z7062,(R (R Z166 u12 12) u20 20)⟩,⟨Z1080,Z4554,Z1080,Z1080⟩,⟨Z2047,(R Z5236 u102 102),Z2047,Z2047⟩,⟨Z2766,Z5828,Z2766,Z2766⟩⟩,⟨⟨(R u71 Z366 71),Z3883,Z7396,(R u71 Z366 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z4716,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2239 u99 99),(R Z5459 u102 102),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2930 u116 116),Z6360,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4170 u20 20) u84 84),(R Z7714 u99 99),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u1 Z1666 1),Z5029,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2356 62),(R Z5601 u102 102),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3207 126),Z6725,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z4388 u93 93),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u52 Z1837 52),(R (R Z5131 u20 20) u84 84),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2535 121),(R Z5708 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,Z6857,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R Z6863 u99 99),(R u1 Z5 1)⟩,⟨(R u80 (R u76 Z801 76) 80),(R Z4400 u93 93),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R Z1865 u99 99) u116 116),(R (R Z5136 u20 20) u84 84),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u121 Z2547 121),(R Z5713 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3729,Z7122,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1098,Z4564,Z1098,Z1098⟩,⟨Z2062,Z5245,Z2062,Z2062⟩,⟨Z2772,Z5850,Z2772,Z2772⟩⟩,⟨⟨Z387,(R (R Z4050 u20 20) u84 84),Z7508,Z387⟩,⟨Z1372,(R (R Z4909 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2244,Z5468,Z2244,Z2244⟩,⟨(R u57 Z2939 57),Z6408,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z4178 u20 20) u84 84),(R (R Z7733 u28 28) u31 31),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1680,Z5039,Z1680,Z1680⟩,⟨(R u62 Z2365 62),Z5610,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6740,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3579,Z6919,(R u65 Z25 65)⟩,⟨(R u65 Z853 65),Z4440,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1918 u102 102),(R (R Z5154 u20 20) u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2611 u122 122),(R Z5740 u102 102),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z272,Z3776,Z7232,Z272⟩,⟨(R u7 Z1132 7),Z4598,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z5268,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z2816 126),Z6012,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4091,(R (R Z7590 u28 28) u99 99),(R (R Z464 u12 12) u26 26)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z4931,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2273,(R Z5514 u93 93),Z2273,Z2273⟩,⟨(R u121 Z2963 121),Z6484,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4220,(R Z7758 u28 28),(R Z646 u93 93)⟩,⟨Z1740,(R (R Z5069 u20 20) u84 84),Z1740,Z1740⟩,⟨(R u63 Z2413 63),Z5639,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3328,Z6761,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z6973 u31 31),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z4486,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1945,(R (R Z5173 u20 20) u84 84),Z1945,Z1945⟩,⟨(R u52 Z2668 52),Z5770,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 Z311 7),Z3829,Z7314,(R u7 Z311 7)⟩,⟨Z1228,Z4636,Z1228,Z1228⟩,⟨Z2157,Z5303,Z2157,Z2157⟩,⟨(R Z2874 u87 87),Z6128,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z493,(R (R Z4130 u20 20) u84 84),Z7622,Z493⟩,⟨(R u62 Z1504 62),Z4985,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2289,(R (R Z5539 u93 93) u102 102),Z2289,Z2289⟩,⟨(R u121 Z3046 121),(R Z6548 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z680 80),Z4324,(R Z7791 u31 31),(R u80 Z680 80)⟩,⟨Z1777,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1777,Z1777⟩,⟨Z2454,Z5664,Z2454,Z2454⟩,⟨Z3385,(R Z6811 u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3671,(R Z7005 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z4527 u102 102),Z1047,Z1047⟩,⟨(R u71 Z2007 71),Z5210,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2741 u61 61),Z5804,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z3868,(R Z7354 u28 28),(R u7 Z335 7)⟩,⟨(R u90 Z1328 90),Z4676,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2198,(R Z5443 u102 102),Z2198,Z2198⟩,⟨Z2908,(R Z6260 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4155 u20 20) u84 84),(R Z7672 u99 99),(R u80 (R u76 Z573 76) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R Z5009 u102 102),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64)⟩,⟨Z2334,(R Z5581 u93 93),Z2334,Z2334⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6652 u99 99),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z746 71),Z4362,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u52 Z1826 52),(R (R Z5119 u20 20) u84 84),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u80 Z2495 80),Z5689,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3446,(R Z6843 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3527,(R Z6868 u99 99),(R u1 Z12 1)⟩,⟨(R u80 Z808 80),(R Z4411 u93 93),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1870 u116 116),(R (R (R Z5141 u20 20) u84 84) u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2560,(R Z5723 u102 102),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3738,(R Z7132 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z4575,Z1103,Z1103⟩,⟨Z2075,Z5251,Z2075,Z2075⟩,⟨(R u62 Z2781 62),Z5864,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4064,Z7540,(R u65 Z415 65)⟩,⟨Z1379,(R (R Z4913 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2250,Z5478,Z2250,Z2250⟩,⟨(R u57 Z2946 57),(R Z6424 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R (R Z4184 u20 20) u84 84),(R (R Z7737 u28 28) u31 31),Z599⟩,⟨(R u65 Z1703 65),Z5045,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2380 126),Z5617,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3304 126),Z6744,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R Z6923 u31 31),(R u65 Z29 65)⟩,⟨(R (R Z885 u20 20) u26 26),Z4448,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1922 u102 102),(R (R Z5159 u20 20) u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u52 Z2620 52),(R Z5747 u102 102),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R Z295 u102 102),Z3800,(R Z7251 u28 28),(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),Z4608,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z5283,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 Z2830 63),Z6048,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z473,Z4099,(R Z7594 u28 28),Z473⟩,⟨(R u76 Z1430 76),Z4960,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2277 76),(R Z5522 u93 93),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6500 u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z651 u93 93),Z4228,(R Z7767 u28 28),(R Z651 u93 93)⟩,⟨Z1753,(R (R Z5089 u20 20) u84 84),Z1753,Z1753⟩,⟨Z2428,Z5644,Z2428,Z2428⟩,⟨Z3351,(R Z6770 u31 31),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z6981,(R u65 Z62 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z4494,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1977,(R (R Z5178 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u52 Z2674 52),Z5777,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3837,Z7332,(R u7 Z317 7)⟩,⟨(R Z1232 u87 87),Z4644,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2164,Z5310,Z2164,Z2164⟩,⟨Z2878,Z6192,Z2878,Z2878⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4138 u20 20) u84 84),(R Z7634 u31 31),(R Z518 u12 12)⟩,⟨(R u62 Z1516 62),Z4993,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2310,(R Z5549 u93 93),Z2310,Z2310⟩,⟨(R u121 Z3059 121),(R Z6568 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z693 80),Z4334,(R Z7799 u99 99),(R u80 Z693 80)⟩,⟨Z1788,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1788,Z1788⟩,⟨(R (R Z2477 u16 16) u64 64),Z5668,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3412,Z6817,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3684,Z7012,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u87 87) u93 93),(R Z4536 u102 102),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u71 Z2019 71),(R Z5222 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2746,Z5817,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z341 7),Z3876,(R Z7359 u28 28),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z4684,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2221,Z5447,Z2221,Z2221⟩,⟨Z2920,Z6272,Z2920,Z2920⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4162 u20 20) u84 84),(R Z7692 u28 28),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u80 Z1640 80),Z5014,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2344,Z5590,Z2344,Z2344⟩,⟨(R u62 Z3193 62),Z6672,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4375 u93 93),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u52 Z1830 52),(R (R Z5123 u20 20) u84 84),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u80 Z2500 80),Z5694,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3455,(R (R Z6849 u31 31) u99 99),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3534,Z6878,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4422,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,(R (R (R Z5145 u20 20) u84 84) u102 102),Z1893,Z1893⟩,⟨(R u52 Z2573 52),(R Z5730 u102 102),(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨Z247,Z3753,(R Z7152 u99 99),Z247⟩,⟨Z1114,Z4582,Z1114,Z1114⟩,⟨(R Z2079 u102 102),(R Z5258 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u62 Z2789 62),Z5956,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4072,(R Z7571 u99 99),(R u65 Z424 65)⟩,⟨Z1387,(R (R Z4917 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2259,Z5492,Z2259,Z2259⟩,⟨(R u121 Z2955 121),Z6440,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z609,(R Z4200 u93 93),(R Z7743 u28 28),Z609⟩,⟨Z1717,(R (R Z5061 u20 20) u84 84),Z1717,Z1717⟩,⟨(R u126 Z2393 126),Z5625,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3317,Z6753,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,Z6931,(R u65 Z33 65)⟩,⟨(R u90 Z907 90),Z4459,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1928,(R (R Z5163 u20 20) u84 84),Z1928,Z1928⟩,⟨Z2652,Z5754,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z302 7),Z3808,(R (R Z7258 u31 31) u99 99),(R u7 Z302 7)⟩,⟨(R Z1203 u20 20),Z4616,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2123 121),Z5292,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z2842 63),Z6060,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u76 Z479 76),Z4108,(R Z7601 u31 31),(R u76 Z479 76)⟩,⟨(R u76 Z1439 76),(R Z4971 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2281 76),(R Z5526 u93 93),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u57 Z3021 57),Z6516,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z660,Z4239,(R (R Z7776 u31 31) u99 99),Z660⟩,⟨(R Z1760 u102 102),(R (R Z5093 u20 20) u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2438,Z5650,Z2438,Z2438⟩,⟨Z3359,Z6775,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R (R Z6992 u28 28) u31 31),(R u65 Z66 65)⟩,⟨(R Z969 u87 87),Z4506,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1987 7),(R (R Z5183 u20 20) u84 84),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 Z2683 52),Z5792,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3854,Z7338,(R u71 Z322 71)⟩,⟨(R u57 Z1251 57),Z4654,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2183 u122 122),(R Z5428 u93 93),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u52 Z2885 52),Z6212,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4144 u20 20) u84 84),(R Z7646 u28 28),(R u76 Z523 76)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z4997,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2319 u61 61),(R Z5566 u93 93),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u52 Z3079 52),(R Z6580 u31 31),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u7 Z720 7),Z4343,(R Z7822 u99 99),(R u7 Z720 7)⟩,⟨Z1818,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1818,Z1818⟩,⟨(R u80 Z2484 80),Z5674,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3422,Z6823,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3696,Z7030,(R Z163 u12 12)⟩,⟨Z1077,(R Z4544 u102 102),Z1077,Z1077⟩,⟨Z2041,(R Z5229 u93 93),Z2041,Z2041⟩,⟨Z2758,Z5824,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z363 71),Z3880,Z7383,(R u71 Z363 71)⟩,⟨Z1361,Z4704,Z1361,Z1361⟩,⟨(R Z2236 u99 99),Z5451,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z2927 u116 116),Z6284,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4166 u20 20) u84 84),(R Z7704 u31 31),(R u76 Z581 76)⟩,⟨(R Z1654 u94 94),Z5019,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2348,Z5596,Z2348,Z2348⟩,⟨(R u126 Z3198 126),(R Z6722 u31 31),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4383 u93 93),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u52 Z1834 52),(R (R Z5128 u20 20) u84 84),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2512 57),Z5702,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3491,(R Z6853 u31 31),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,Z6895,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4432,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1908,(R (R Z5150 u20 20) u84 84),Z1908,Z1908⟩,⟨Z2605,(R Z5735 u102 102),Z2605,Z2605⟩⟩,⟨⟨Z268,Z3759,Z7159,Z268⟩,⟨(R Z1124 u94 94),Z4592,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,(R Z5263 u102 102),Z2083,Z2083⟩,⟨(R u126 Z2803 126),(R Z5992 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z436,Z4084,(R Z7581 u99 99),Z436⟩,⟨Z1391,Z4924,Z1391,Z1391⟩,⟨Z2269,Z5501,Z2269,Z2269⟩,⟨(R u121 Z2959 121),(R Z6460 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z625,(R Z4211 u102 102),(R (R Z7751 u28 28) u99 99),Z625⟩,⟨Z1729,(R (R Z5065 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u63 Z2404 63),Z5632,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3322,(R Z6757 u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z6962 u31 31),(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R Z4472 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R (R Z5168 u20 20) u84 84),Z1937,Z1937⟩,⟨(R (R Z2663 u99 99) u116 116),Z5759,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z307 7),Z3824,(R Z7262 u31 31),(R u7 Z307 7)⟩,⟨(R Z1207 u20 20),Z4628,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2131,Z5298,Z2131,Z2131⟩,⟨Z2854,(R Z6076 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u90 Z483 90),Z4116,(R Z7614 u99 99),(R u90 Z483 90)⟩,⟨(R (R Z1470 u31 31) u61 61),Z4979,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2285,(R (R Z5535 u93 93) u102 102),Z2285,Z2285⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6533 u28 28) u31 31),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z676 u16 16),(R Z4315 u93 93),(R (R Z7781 u31 31) u99 99),(R Z676 u16 16)⟩,⟨(R Z1764 u102 102),(R (R Z5097 u20 20) u84 84),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2450 u127 127),(R Z5656 u102 102),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3378,Z6806,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R Z6997 u28 28),(R u65 Z70 65)⟩,⟨Z1038,(R Z4519 u102 102),Z1038,Z1038⟩,⟨(R u7 Z1995 7),(R (R Z5188 u20 20) u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2726,Z5798,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z329 71),Z3861,Z7347,(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),Z4663,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2188 u122 122),Z5434,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2894,Z6245,Z2894,Z2894⟩⟩,⟨⟨Z532,(R (R Z4150 u20 20) u84 84),(R Z7656 u31 31),Z532⟩,⟨Z1606,(R Z5004 u102 102),Z1606,Z1606⟩,⟨Z2325,(R Z5574 u93 93),Z2325,Z2325⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6600 u31 31),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4352,Z7841,(R u80 (R u71 Z739 71) 80)⟩,⟨Z1822,(R (R Z5115 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u80 Z2489 80),Z5681,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3428,(R (R Z6839 u28 28) u31 31),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3712,Z7089,(R u76 Z182 76)⟩,⟨Z1082,Z4556,Z1082,Z1082⟩,⟨Z2052,Z5237,Z2052,Z2052⟩,⟨Z2767,Z5829,Z2767,Z2767⟩⟩,⟨⟨(R u71 Z367 71),Z3884,(R Z7491 u28 28),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),(R (R Z4904 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2240 u99 99),(R Z5462 u102 102),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u57 Z2933 57),(R Z6368 u31 31),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z4171 u20 20) u84 84),Z7723,(R u80 (R u76 Z585 76) 80)⟩,⟨(R u1 Z1672 1),Z5030,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2358 62),(R Z5603 u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6727,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z4391 u93 93),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u52 Z1838 52),(R (R Z5132 u20 20) u84 84),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2538 121),(R Z5709 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,Z6858,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R Z6864 u99 99),(R u1 Z6 1)⟩,⟨(R u80 (R u76 Z802 76) 80),(R Z4404 u93 93),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R (R Z5138 u20 20) u84 84) u102 102),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u121 Z2548 121),(R Z5714 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3733,(R (R Z7128 u28 28) u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1100,Z4567,Z1100,Z1100⟩,⟨Z2064,(R Z5247 u102 102),Z2064,Z2064⟩,⟨(R u62 Z2774 62),Z5857,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4051 u20 20) u84 84),Z7518,(R u1 Z389 1)⟩,⟨Z1373,(R (R (R Z4910 u20 20) u84 84) u102 102),Z1373,Z1373⟩,⟨Z2245,Z5471,Z2245,Z2245⟩,⟨(R u57 Z2940 57),(R Z6409 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R Z4180 u20 20) u84 84),(R (R (R Z7734 u28 28) u31 31) u99 99),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u65 Z1692 65),Z5040,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2367 62),Z5611,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3301 126),(R Z6741 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,Z6920,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z4443,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u102 102),(R (R Z5155 u20 20) u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5741 u102 102),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z287,Z3778,(R Z7239 u31 31),Z287⟩,⟨(R u7 Z1135 7),Z4600,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z5270,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2825,Z6016,Z2825,Z2825⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4092,(R Z7591 u28 28),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 Z1424 90),Z4933,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2274,(R Z5515 u93 93),Z2274,Z2274⟩,⟨(R (R u121 Z2964 121) u122 122),Z6492,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z647,Z4223,(R Z7759 u28 28),Z647⟩,⟨Z1741,(R (R Z5070 u20 20) u84 84),Z1741,Z1741⟩,⟨(R u63 Z2415 63),Z5640,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3335,Z6763,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z6975 u99 99),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),Z4487,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1948,(R (R Z5174 u20 20) u84 84),Z1948,Z1948⟩,⟨(R u52 Z2669 52),Z5771,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3830,(R Z7322 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z4639,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2159,Z5305,Z2159,Z2159⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z6136 u31 31),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4132 u20 20) u84 84),Z7627,(R Z514 u12 12)⟩,⟨(R u62 Z1509 62),Z4989,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2295,(R (R Z5540 u93 93) u102 102),Z2295,Z2295⟩,⟨(R u121 Z3047 121),(R Z6552 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 Z682 80),(R Z4327 u102 102),(R Z7793 u31 31),(R u80 Z682 80)⟩,⟨Z1779,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1779,Z1779⟩,⟨Z2455,Z5665,Z2455,Z2455⟩,⟨Z3386,Z6812,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3672,(R Z7006 u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z4528 u102 102),Z1049,Z1049⟩,⟨(R u71 Z2012 71),Z5216,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2743 u61 61),Z5809,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z3873,(R Z7356 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4679,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2202,Z5444,Z2202,Z2202⟩,⟨Z2912,Z6264,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4156 u20 20) u84 84),Z7673,(R u76 Z574 76)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5010 u102 102),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2336,(R Z5587 u102 102),Z2336,Z2336⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6656,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4371 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,(R (R Z5120 u20 20) u84 84),Z1827,Z1827⟩,⟨Z2497,Z5690,Z2497,Z2497⟩,⟨Z3447,(R Z6844 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3528,Z6870,(R u1 Z13 1)⟩,⟨Z811,(R Z4412 u93 93),Z811,Z811⟩,⟨Z1871,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1871,Z1871⟩,⟨(R u52 Z2561 52),(R Z5725 u102 102),(R u52 Z2561 52),(R u52 Z2561 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3739,(R Z7133 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z4576,Z1105,Z1105⟩,⟨Z2076,Z5254,Z2076,Z2076⟩,⟨(R u62 Z2783 62),Z5866,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4067 u93 93),(R Z7546 u99 99),(R u65 Z418 65)⟩,⟨Z1381,(R (R Z4914 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2253,Z5479,Z2253,Z2253⟩,⟨(R u57 Z2947 57),Z6428,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z602,Z4195,(R (R Z7738 u28 28) u31 31),Z602⟩,⟨(R u65 Z1704 65),(R (R Z5058 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2384 126),Z5618,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3305 126),Z6745,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,Z6926,(R u65 Z30 65)⟩,⟨(R u90 Z895 90),Z4452,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1923,(R (R Z5160 u20 20) u84 84),Z1923,Z1923⟩,⟨(R u52 Z2623 52),(R Z5748 u102 102),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R Z296 u102 102),Z3801,(R Z7252 u28 28),(R Z296 u102 102)⟩,⟨(R u7 Z1148 7),Z4610,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5286,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z2834 63),Z6052,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u90 Z476 90),Z4100,(R Z7596 u28 28),(R u90 Z476 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z4966 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2278 76),(R Z5523 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3018,(R Z6508 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z652,Z4231,(R (R Z7769 u31 31) u99 99),Z652⟩,⟨Z1754,(R (R Z5090 u20 20) u84 84),Z1754,Z1754⟩,⟨Z2429,Z5645,Z2429,Z2429⟩,⟨Z3352,Z6771,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R Z6983 u31 31),(R u65 Z63 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z4496,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1981 7),(R (R Z5179 u20 20) u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2677 52),Z5784,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 Z318 71),Z3839,(R Z7333 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u87 87),Z4650,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2173,(R Z5418 u93 93),Z2173,Z2173⟩,⟨(R u52 Z2879 52),(R Z6196 u28 28),(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨Z519,(R (R Z4139 u20 20) u84 84),Z7637,Z519⟩,⟨(R u62 Z1520 62),Z4994,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2313,(R Z5551 u93 93),Z2313,Z2313⟩,⟨(R u121 Z3060 121),(R Z6572 u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z703 u94 94),Z4336,Z7804,(R Z703 u94 94)⟩,⟨Z1789,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1789,Z1789⟩,⟨(R (R Z2478 u16 16) u64 64),Z5670,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3413,(R Z6820 u31 31),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R Z7016 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u93 93),(R Z4539 u102 102),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2023 71),(R Z5223 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2748,Z5820,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z344 7),Z3877,(R Z7364 u31 31),(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z4688,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2222,Z5448,Z2222,Z2222⟩,⟨Z2924,Z6273,Z2924,Z2924⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z4163 u20 20) u84 84),(R Z7699 u31 31),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u80 Z1642 80),Z5015,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2345,Z5591,Z2345,Z2345⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6680,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4379 u93 93) u102 102),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1831,(R (R Z5124 u20 20) u84 84),Z1831,Z1831⟩,⟨Z2501,Z5696,Z2501,Z2501⟩,⟨Z3456,(R Z6850 u31 31),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,Z6882,(R u1 Z18 1)⟩,⟨(R u1 Z828 1),(R Z4427 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1894,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1894,Z1894⟩,⟨(R u52 Z2576 52),(R Z5732 u102 102),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z258,Z3754,(R Z7153 u99 99),Z258⟩,⟨Z1118,Z4584,Z1118,Z1118⟩,⟨(R Z2080 u102 102),(R Z5260 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u62 Z2790 62),Z5964,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4080 u102 102),Z7572,(R u65 Z428 65)⟩,⟨Z1388,(R (R Z4918 u20 20) u84 84),Z1388,Z1388⟩,⟨(R Z2264 u12 12),Z5494,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z2956 121),Z6452,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z611,Z4203,(R Z7744 u28 28),Z611⟩,⟨Z1723,(R (R (R Z5062 u20 20) u84 84) u102 102),Z1723,Z1723⟩,⟨(R Z2396 u102 102),Z5626,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3318,(R Z6754 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,Z6955,(R u65 Z34 65)⟩,⟨(R u90 Z908 90),Z4460,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1931,(R (R Z5165 u20 20) u84 84),Z1931,Z1931⟩,⟨(R (R Z2660 u99 99) u116 116),Z5755,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3809,(R Z7259 u31 31),(R u7 Z304 7)⟩,⟨(R Z1204 u20 20),Z4623,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2125 121),Z5294,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z2843 63),(R Z6064 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4110,(R Z7602 u31 31),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1455,(R Z4972 u93 93),Z1455,Z1455⟩,⟨Z2282,(R Z5529 u93 93),Z2282,Z2282⟩,⟨(R u57 Z3022 57),Z6520,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z669,Z4240,(R (R Z7777 u31 31) u99 99),Z669⟩,⟨(R Z1761 u102 102),(R (R Z5094 u20 20) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2440,(R Z5653 u102 102),Z2440,Z2440⟩,⟨Z3372,Z6778,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z6993 u28 28),(R u65 Z67 65)⟩,⟨Z1023,Z4508,Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R Z5184 u20 20) u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 (R Z2692 u20 20) 52),Z5794,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3858,Z7339,(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4656,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2185 u122 122),Z5431,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2888,Z6216,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4146 u20 20) u84 84) u102 102),(R Z7647 u28 28),(R u76 Z525 76)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z4999,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2320 u61 61),(R Z5570 u93 93),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6584 u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4344,(R Z7823 u99 99),(R u7 Z723 7)⟩,⟨Z1819,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1819,Z1819⟩,⟨Z2485,Z5676,Z2485,Z2485⟩,⟨Z3424,Z6826,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3707,Z7033,(R Z164 u20 20)⟩,⟨Z1078,(R Z4546 u102 102),Z1078,Z1078⟩,⟨Z2042,(R Z5233 u93 93),Z2042,Z2042⟩,⟨Z2761,Z5825,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z364 71),Z3881,Z7389,(R u71 Z364 71)⟩,⟨(R (R Z1362 u28 28) u31 31),Z4711,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2237 u99 99),Z5452,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2928,Z6292,Z2928,Z2928⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4167 u20 20) u84 84),(R Z7712 u99 99),(R u76 Z582 76)⟩,⟨Z1659,Z5023,Z1659,Z1659⟩,⟨(R u62 Z2351 62),(R Z5598 u102 102),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3201 126),Z6723,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z794 80),(R Z4384 u93 93),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u52 Z1835 52),(R (R Z5129 u20 20) u84 84),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u57 Z2518 57),Z5703,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3498,(R Z6855 u31 31),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z6907 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),Z4435,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1909,(R (R Z5151 u20 20) u84 84),Z1909,Z1909⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5736 u102 102),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z269,Z3760,(R Z7178 u28 28),Z269⟩,⟨(R Z1126 u94 94),Z4594,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5264 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2807 126),(R Z5996 u31 31),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z440,Z4086,Z7582,Z440⟩,⟨Z1392,Z4925,Z1392,Z1392⟩,⟨Z2270,Z5503,Z2270,Z2270⟩,⟨(R u121 Z2960 121),(R Z6468 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z629,(R Z4212 u102 102),(R (R Z7753 u28 28) u99 99),Z629⟩,⟨Z1734,(R (R Z5066 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u63 Z2407 63),Z5634,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3323,Z6758,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R Z6964 u99 99),(R u1 Z38 1)⟩,⟨Z917,Z4475,Z917,Z917⟩,⟨Z1939,(R (R Z5169 u20 20) u84 84),Z1939,Z1939⟩,⟨(R (R Z2664 u99 99) u116 116),Z5761,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z3825,Z7268,(R u7 Z308 7)⟩,⟨(R Z1208 u20 20),Z4630,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2136,Z5299,Z2136,Z2136⟩,⟨Z2857,Z6080,Z2857,Z2857⟩⟩,⟨⟨Z484,(R (R Z4121 u20 20) u84 84),(R Z7615 u99 99),Z484⟩,⟨(R (R Z1471 u31 31) u61 61),Z4981,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u76 Z2286 76),(R (R Z5536 u93 93) u102 102),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u57 Z3032 57),(R (R Z6536 u28 28) u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z677,Z4319,(R Z7782 u31 31),Z677⟩,⟨Z1766,(R (R Z5098 u20 20) u84 84),Z1766,Z1766⟩,⟨(R Z2451 u127 127),(R Z5659 u102 102),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3380,(R Z6808 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R (R Z7002 u31 31) u99 99),(R u65 Z71 65)⟩,⟨Z1041,(R Z4520 u102 102),Z1041,Z1041⟩,⟨(R u7 Z1996 7),(R (R Z5190 u20 20) u84 84),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2732,Z5799,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z331 71),Z3863,Z7348,(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),Z4664,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z5436,Z2189,Z2189⟩,⟨(R u52 Z2897 52),Z6248,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z535,(R (R Z4151 u20 20) u84 84),(R Z7657 u31 31),Z535⟩,⟨(R (R (R Z1627 u16 16) u28 28) u31 31),(R Z5005 u102 102),(R (R (R Z1627 u16 16) u28 28) u31 31),(R (R (R Z1627 u16 16) u28 28) u31 31)⟩,⟨Z2326,(R Z5575 u93 93),Z2326,Z2326⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6632 u99 99),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4356,Z7843,(R u80 (R u71 Z740 71) 80)⟩,⟨Z1823,(R (R (R Z5116 u20 20) u84 84) u102 102),Z1823,Z1823⟩,⟨(R u80 Z2490 80),Z5685,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3430,(R Z6840 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3713,(R Z7097 u28 28),(R u76 Z185 76)⟩,⟨Z1086,Z4559,Z1086,Z1086⟩,⟨Z2053,Z5240,Z2053,Z2053⟩,⟨Z2769,Z5832,Z2769,Z2769⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3885,Z7495,(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z4906 u20 20) u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2241 u99 99),Z5464,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u57 Z2935 57),(R Z6376 u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4172 u20 20) u84 84),Z7724,(R u76 Z586 76)⟩,⟨(R u1 Z1674 1),Z5033,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2360 62),(R Z5604 u102 102),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u63 Z3228 63),Z6731,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u80 Z798 80),(R Z4392 u93 93),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1855,(R (R Z5133 u20 20) u84 84),Z1855,Z1855⟩,⟨(R u121 Z2541 121),(R Z5710 u102 102),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,Z6859,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37288 ok37288)
