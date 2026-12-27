import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s32979 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 57349) (lf 57349)) (node (lf 2886000675) (lf 8486511165991677591580) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1053968763756265558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658223678075989245982) (lf 7453376400973216923670) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 614411) (lf 918828891043889196) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 9150503893848021368884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047094345) (lf 7453115184498247565320) (lf 7047094345) (lf 7047094345)) (node (lf 135805726941351) (lf 101166076461092) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879587985) (lf 1035937874786959432) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 9372062984415078187066) (lf 12953460911) (lf 12953460911)) (node (lf 14027448519) (lf 7674737322161552801800) (lf 14027448519) (lf 14027448519)) (node (lf 140203773485287) (lf 107764488405060) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 8043618172539944263818) (lf 1035953267681312868) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34088820293674) (lf 9371900864724097204300) (lf 34088820293674) (lf 34088820293674)) (node (lf 52232641372183) (lf 5903651739295679725588) (lf 52232641372183) (lf 52232641372183)) (lf 69826438225983))) (node (node (node (lf 1138823) (lf 3293511) (lf 1138823) (lf 1138823)) (node (lf 10773348927598900822020) (lf 9150395803058917769260) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907571876035) (lf 8486529214475047567450) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332622835744) (lf 7010528444612839030810) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 112711552835717) (lf 981883684142137396) (lf 112711552835717) (lf 112711552835717)) (node (lf 24741897609229) (lf 1080962874132316212) (lf 24741897609229) (lf 24741897609229)) (node (lf 50032947060803) (lf 7305586267904576503816) (lf 50032947060803) (lf 50032947060803)) (node (lf 66527500738633) (lf 909828290939273254) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7748434236364146507923) (lf 981901276328181844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 9150639008433912496192) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192781) (lf 7010429357724455305228) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 7674737355146901635140) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805813397) (lf 1117021359777448042) (lf 10805813397) (lf 10805813397)) (node (lf 69823350956079) (lf 1008922871206690900) (lf 69823350956079) (lf 69823350956079)) (node (lf 696393) (lf 7010501419716539875348) (lf 696393) (lf 696393)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 3309929) (lf 2483134469) (lf 2483134469)) (node (lf 1324083581831888902) (lf 9150539918246993887276) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 56630687899719) (lf 8634112177562782056544) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 7453223284083444187168) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187979) (lf 1026922978950807610) (lf 1187979) (lf 1187979)) (node (lf 3288719399) (lf 9150611980239078457396) (lf 3288719399) (lf 3288719399)) (node (lf 8634058123378647646346) (lf 6493992579054663139336) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411765419) (lf 8781442906086034505770) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 954848892909928580) (lf 123154631229526) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557064724) (lf 1026930672914841672) (lf 3557064724) (lf 3557064724)) (node (lf 114912724066449) (lf 828750301761896460) (lf 114912724066449) (lf 114912724066449)) (lf 811059)) (node (node (lf 12819112095) (lf 8633886960198017777692) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866527) (lf 9371954912317672259668) (lf 140200551866527) (lf 140200551866527)) (node (lf 14698504347) (lf 936849887495585812) (lf 14698504347) (lf 14698504347)) (lf 3162383))) (node (node (node (lf 188423) (lf 900805696709787676) (lf 188423) (lf 188423)) (node (lf 11879620745) (lf 9371999926323713490988) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 9150639029324633423974) (lf 1646665) (lf 1646665)) (node (lf 15369781444) (lf 8191291205416773091360) (lf 15369781444) (lf 15369781444))) (node (node (lf 2214731789) (lf 1035933476472012864) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 1026922976333447226) (lf 12819226791) (lf 12819226791)) (node (lf 13758980237) (lf 8781415865796572561416) (lf 13758980237) (lf 13758980237)) (node (lf 69826438324271) (lf 8781559999676346351658) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 270357) (lf 1053962166686400523) (lf 270357) (lf 270357)) (node (lf 855785096216887446) (lf 8634112164368642523208) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6107619411) (lf 8781442889593360089100) (lf 6107619411) (lf 6107619411)) (lf 7986798679)) (node (node (lf 6510092321) (lf 8486457122796149047324) (lf 6510092321) (lf 6510092321)) (node (lf 106115624206496) (lf 1026940568519524438) (lf 106115624206496) (lf 106115624206496)) (node (lf 1008926177527169180) (lf 8781650059574266019860) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3178785)))) (node (node (node (node (lf 548871) (lf 3326257) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 8486529180390187106332) (lf 12013887651) (lf 12013887651)) (node (lf 55531042021443) (lf 1080992560946430038) (lf 55531042021443) (lf 55531042021443)) (node (lf 140202699612367) (lf 909809595080851478) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1663115) (lf 1008900883859898412) (lf 1663115) (lf 1663115)) (node (lf 129204361732267) (lf 8265096207105371308084) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614661) (lf 5534689829625983565832) (lf 114912455614661) (lf 114912455614661)) (node (lf 1071983720075411622) (lf 909817291662245924) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1543675923) (lf 954875280248963148) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 9150539929242110165056) (lf 11879686289) (lf 11879686289)) (node (lf 14966972619) (lf 7674755336560062316552) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485231) (lf 999910180299456586) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143888236557) (lf 1117018060974129252) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 1117004865827684428) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120885333) (lf 7453178241490100633620) (lf 8120885333) (lf 8120885333)) (lf 69826371108926))) (node (node (node (lf 1335435) (lf 3244363) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 7527172396562072010796) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 9371972930014716657754) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101206689) (lf 7453277323980437848090) (lf 15101206689) (lf 15101206689))) (node (node (lf 7527046280383705464964) (lf 1035926879670681652) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741830492172) (lf 8412697181293080428596) (lf 24741830492172) (lf 24741830492172)) (node (lf 58829979607107) (lf 5903651732698609958920) (lf 58829979607107) (lf 58829979607107)) (node (lf 13282196226605860044872) (lf 1071957877524906022) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3557007381) (lf 1035944471588290644) (lf 3557007381) (lf 3557007381)) (node (lf 12148170915) (lf 7822338331533634011208) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298487368) (lf 7674512144379207122956) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129789599792) (lf 8781560015069509140550) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1302559) (lf 1144050653250650119) (lf 1302559) (lf 1302559)) (node (lf 11732696719070832476190) (lf 1080980466318360660) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 991329) (lf 7674584206371291693076) (lf 991329) (lf 991329)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3260783) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 1116987273641639980) (lf 1368227) (lf 1368227)) (node (lf 98530627489893313900199942) (lf 9371999954911015813216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 7453277327278972731424) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695889) (lf 1116994970222804999) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 9150620987438333214772) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 6272640657369000624136) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207784521898) (lf 101166479114282) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 954862087519248516) (lf 131950455947350) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101167217918100) (lf 1117002666804428872) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709085524113) (lf 7231862344203410636812) (lf 123709085524113) (lf 123709085524113)) (lf 2023635)) (node (node (lf 14966579355) (lf 8043618171436002656284) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 9371972926716181774420) (lf 1581121) (lf 1581121)) (node (lf 120410684874907) (lf 7453340371076686266388) (lf 120410684874907) (lf 120410684874907)) (lf 3293455))) (node (node (node (lf 1237127) (lf 981870490002604060) (lf 1237127) (lf 1237127)) (node (lf 101166882275492) (lf 8412553066105004310580) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436416071) (lf 9150666053121420951658) (lf 5436416071) (lf 5436416071)) (node (lf 15369535652) (lf 828755800930730020) (lf 15369535652) (lf 15369535652))) (node (node (lf 3288473609) (lf 1080969473014235200) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 8412697184591615311930) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 891813890416492552) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 7453340386469849055280) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 50029859676187) (lf 1117012563415990362) (lf 50029859676187) (lf 50029859676187)) (node (lf 1107989974287171734) (lf 8855491107652069310536) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14698569923) (lf 999900281742016524) (lf 14698569923) (lf 14698569923)) (lf 17114783975)) (node (node (lf 106113677893777) (lf 9371900838335818137628) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294659) (lf 1144034160575987798) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 7453205264187376533526) (lf 69825498701911) (lf 69825498701911)) (lf 3309861)))) (node (node (node (node (lf 286739) (lf 3309887) (lf 286739) (lf 286739)) (node (lf 55528357404707) (lf 9150620974244193681436) (lf 55528357404707) (lf 55528357404707)) (node (lf 55531042086981) (lf 1144046255204073558) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144037465621479582) (lf 6272613645666841002010) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 80999653353768227677749252) (lf 1080958477897957420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 8855392017465150701620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114362699792580) (lf 7305577260705321746440) (lf 114362699792580) (lf 114362699792580)) (node (lf 62129454243941) (lf 7453250308979743342630) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403094675) (lf 1026932874555457612) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 1116998268757917760) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040845519) (lf 5534689831825006821388) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017710) (lf 122058139566174) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 17594132414476) (lf 1080990363466727526) (lf 17594132414476) (lf 17594132414476)) (node (lf 104466155454618) (lf 9371954907919625748556) (lf 104466155454618) (lf 104466155454618)) (node (lf 794711) (lf 828750302298767380) (lf 794711) (lf 794711)) (lf 140204243271902))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 918828887755554860) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 9371999951612480929882) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 101165405372442) (lf 7181475939) (lf 7181475939))) (node (node (lf 385041) (lf 1116991672695062580) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 8412724202890844700724) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509478091) (lf 6493947543058389352456) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 7674755353052736733222) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801187861) (lf 1053958870366240852) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466515) (lf 8265096218100487585864) (lf 1466515) (lf 1466515)) (node (lf 101553901350691461164236816) (lf 7453160222693544607756) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175186096) (lf 8781650092559614853200) (lf 16175186096) (lf 16175186096))) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 12953575583) (lf 8486484175180238897236) (lf 12953575583) (lf 12953575583)) (node (lf 50033349713947) (lf 828755799856988180) (lf 50033349713947) (lf 50033349713947)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 1892519) (lf 9150566939844758159404) (lf 1892519) (lf 1892519)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 7453340377673756033056) (lf 1876069) (lf 1876069))) (node (node (lf 1433735) (lf 900825487650652224) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 9150666023434607001652) (lf 7449600047) (lf 7449600047)) (node (lf 43985633099788) (lf 8781397851398063046664) (lf 43985633099788) (lf 43985633099788)) (node (lf 69826572574827) (lf 7453367404769078444074) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 86871553228934) (lf 136347495612427) (lf 86871553228934) (lf 86871553228934)) (node (lf 12416606359) (lf 9150566955237920948296) (lf 12416606359) (lf 12416606359)) (node (lf 8265082710607389065360) (lf 7453232280287582666764) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1728691)) (node (node (lf 1318945) (lf 9150449837458353291292) (lf 1318945) (lf 1318945)) (node (lf 35738289045536) (lf 9371981933915436531796) (lf 35738289045536) (lf 35738289045536)) (node (lf 1794253) (lf 8191237155624174780436) (lf 1794253) (lf 1794253)) (lf 3293463))) (node (node (node (lf 9740205138888510980100) (lf 1053928084040663068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882259080) (lf 9150449850652492824628) (lf 101166882259080) (lf 101166882259080)) (node (lf 4899528713) (lf 5460866824533992112136) (lf 4899528713) (lf 4899528713)) (node (lf 57731273252903) (lf 765702103586127908) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 1116998270033264704) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 8486529196882861523002) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449747535) (lf 1071957875511640072) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735787) (lf 7674755358550294872112) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85232590957989897477251082) (lf 1035951068926492768) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 9372062992111659581512) (lf 16711622837) (lf 16711622837)) (node (lf 5704933397) (lf 7453367388276404027404) (lf 5704933397) (lf 5704933397)) (lf 8121139304)) (node (node (lf 1008894837821505680) (lf 1035913683047989276) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13624713411) (lf 1080987063388209238) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 7453250300183650320406) (lf 52232909938767) (lf 52232909938767)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 55528357404677) (lf 9371999917527620468764) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926681079912863791333380) (lf 8634085152666482901082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 720660609754202138) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743109) (lf 864790093830291508) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633913991695749628042) (lf 1008905279020646452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114362699792520) (lf 6272568599774962565128) (lf 114362699792520) (lf 114362699792520)) (node (lf 62129454243913) (lf 8781442903887011250214) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12013723795) (lf 1117004866834595916) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 9150566950839874437184) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843434573) (lf 6124985642184786214924) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372022478413690945710) (lf 891817186803892286) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88521223397517) (lf 1117019160754192486) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 9150639015030982262860) (lf 1564735) (lf 1564735)) (node (lf 6510256201) (lf 8781370836397368541204) (lf 6510256201) (lf 6510256201)) (lf 1148553160883421374))) (node (node (node (lf 1409359877) (lf 3277151) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 9150503889449974857772) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 8634103170363527299168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6913024067) (lf 7453376403172240179226) (lf 6913024067) (lf 6913024067))) (node (node (lf 385055) (lf 918836587893719098) (lf 385055) (lf 385055)) (node (lf 95119165653132) (lf 9150593965840568942644) (lf 95119165653132) (lf 95119165653132)) (node (lf 129207314768067) (lf 7453178234893030866952) (lf 129207314768067) (lf 129207314768067)) (node (lf 58830449360938) (lf 8191291208715307974694) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 99516339626117) (lf 1117009264881107028) (lf 99516339626117) (lf 99516339626117)) (node (lf 29140480991253) (lf 8855392028460266979400) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595529) (lf 828747003226963980) (lf 132505178595529) (lf 132505178595529)) (lf 974947)) (node (node (lf 6375596055) (lf 7527082315773431414812) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 8486511196778003169364) (lf 12819325103) (lf 12819325103)) (node (lf 50033282596890) (lf 7453277320681902964756) (lf 50033282596890) (lf 50033282596890)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 774704907143184412) (lf 11074183301) (lf 11074183301)) (node (lf 12416589991) (lf 8634103141776224976940) (lf 12416589991) (lf 12416589991)) (node (lf 8486430125394151096454) (lf 9371999957110039068772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57181383442468) (lf 7674755349754201849888) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1695919) (lf 105562176667712) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 8634031091878768312378) (lf 16040468655) (lf 16040468655)) (node (lf 14027432139) (lf 7305676339897124077576) (lf 14027432139) (lf 14027432139)) (node (lf 62129856897071) (lf 8781541985277836836906) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214780937) (lf 1008926172627337306) (lf 2214780937) (lf 2214780937)) (node (lf 12416508055) (lf 8486529204579442917448) (lf 12416508055) (lf 12416508055)) (node (lf 8855446076609772716176) (lf 8781415867995595816972) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8121147495)) (node (node (lf 6509830173) (lf 7822338307344378200092) (lf 6509830173) (lf 6509830173)) (node (lf 106115691323553) (lf 9150666041026793046100) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843357) (lf 8191264177221939052564) (lf 1843357) (lf 1843357)) (lf 3244315))) (node (node (node (lf 1138699) (lf 1144000076588236828) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 9371846808334429126708) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120437257) (lf 6051162634893771505672) (lf 44535120437257) (lf 44535120437257)) (node (lf 4353927053985891008550) (lf 8781442902787499622436) (lf 4353927053985891008550) (lf 4353927053985891008550))) (node (node (lf 14026940557) (lf 109960223178824) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333661712) (lf 9150620990736868098106) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6375989319) (lf 7453367386077380771848) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058063) (lf 909831590682116158) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120409073885339) (lf 1117015860944044039) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 8412670172889455689804) (lf 16711622837) (lf 16711622837)) (node (lf 117112082825364) (lf 909804097522712588) (lf 117112082825364) (lf 117112082825364)) (lf 16712122552)) (node (node (lf 1008911880453062800) (lf 8265123215508996046876) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161600707) (lf 1053967664244621398) (lf 14161600707) (lf 14161600707)) (node (lf 69825364418591) (lf 999900282413105174) (lf 69825364418591) (lf 69825364418591)) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 8634085118581622439964) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1080990361923141718) (lf 1613893) (lf 1613893)) (node (lf 140202833862875) (lf 891795196571336726) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1155211) (lf 918828891312324652) (lf 1155211) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 9371864822732938641460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436416009) (lf 7674476113383164837896) (lf 5436416009) (lf 5436416009)) (node (lf 131407143297191) (lf 7453340379872779288612) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027071633) (lf 1080973870792310856) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 9150503900445091135552) (lf 16174686383) (lf 16174686383)) (node (lf 14966989007) (lf 8191246156226359771144) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994831) (lf 909835988728627270) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 8043618172539877081226) (lf 1035953267949748324) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34088820293658) (lf 1008918473160179788) (lf 34088820293658) (lf 34088820293658)) (node (lf 4353854987594686316566) (lf 6051225691885624573972) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 69826908110942))) (node (node (node (lf 1204359) (lf 3342663) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 9150422824656682041388) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311491) (lf 8634103167064992415834) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321425) (lf 7453250302382673575962) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552966797) (lf 1008905281637974068) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055082509) (lf 1116991671688151092) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829040083011) (lf 7453160220494521352200) (lf 58829040083011) (lf 58829040083011)) (node (lf 66528037642313) (lf 936849888703545382) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220629) (lf 1008922873824018516) (lf 1220629) (lf 1220629)) (node (lf 3557187603) (lf 9371999937318829768768) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395921) (lf 7231790286609372577804) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129454063665) (lf 891820485338775620) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805813389) (lf 1117024657037197319) (lf 10805813389) (lf 10805813389)) (node (lf 69823350956063) (lf 1026937269984608340) (lf 69823350956063) (lf 69823350956063)) (node (lf 991317) (lf 7231862348601457147924) (lf 991317) (lf 991317)) (lf 3260675))) (node (node (node (lf 4630618117) (lf 3342697) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 981879282807259180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834057990211) (lf 9150621011627589025888) (lf 47834057990211) (lf 47834057990211)) (node (lf 15369789603) (lf 828753601639006240) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187975) (lf 1035930178205564986) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 9371972909123995729972) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 7453223270889304653832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857656139978) (lf 891813892698193962) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 954862087519248530) (lf 125353386082390) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 99517816152213) (lf 1035937872303800392) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353741) (lf 7453205258689818394636) (lf 132506252353741) (lf 132506252353741)) (lf 679987)) (node (node (lf 14966595743) (lf 8855247889082935050268) (lf 14966595743) (lf 14966595743)) (node (lf 17114325167) (lf 8634103163766457532500) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 999900282278887444) (lf 122610245066955) (lf 122610245066955)) (lf 3211535))) (node (node (node (lf 319495) (lf 918820095219302428) (lf 319495) (lf 319495)) (node (lf 12416491657) (lf 9150666019036560490540) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453701) (lf 9150666050922397696102) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369781412) (lf 8781650066171335786528) (lf 15369781412) (lf 15369781412))) (node (node (lf 3288473613) (lf 1035933476740448320) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 1035930175722405946) (lf 16040452263) (lf 16040452263)) (node (lf 114912724033677) (lf 7453277314084833198088) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 909828291610361904) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 172041) (lf 1053962168901124186) (lf 172041) (lf 172041)) (node (lf 1107989974287270054) (lf 8855473093253559795784) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14698586323) (lf 882806691430170636) (lf 14698586323) (lf 14698586323)) (lf 17114800375)) (node (node (lf 87046201075363972919820304) (lf 8634031075386093895708) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 869299194036617376) (lf 1035947767908483158) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1826911) (lf 1071938082557460500) (lf 1826911) (lf 1826911)) (lf 3277089)))) (node (node (node (node (lf 155659) (lf 3211583) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 8855464061865049227292) (lf 15235113123) (lf 15235113123)) (node (lf 46734412161093) (lf 1117021358502264918) (lf 46734412161093) (lf 46734412161093)) (node (lf 140202699612319) (lf 8781559988681230073878) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1155085) (lf 1026915282369413164) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 8412670159695316156468) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514274869385) (lf 5903624711100845686792) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108012517094375590) (lf 828755801064947750) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812111379) (lf 954875280517398604) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 981890277923536960) (lf 16174686381) (lf 16174686381)) (node (lf 16040714443) (lf 8191264170624869285896) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452495) (lf 111063023288394) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 15944730714125) (lf 1117018061242564708) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 8265123241897275113548) (lf 105015911211163) (lf 105015911211163)) (node (lf 712789) (lf 8781343814799604269076) (lf 712789) (lf 712789)) (lf 140204310388959))) (node (node (node (lf 1597579) (lf 3260747) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 8486403088396713525292) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377215173) (lf 9150621008329054142554) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709957996704) (lf 792718203792261146) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7527046286980976582794) (lf 1053941278180196404) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26391299260428) (lf 8634058110177997701172) (lf 26391299260428) (lf 26391299260428)) (node (lf 99739700883462732043010058) (lf 6051225685288554807304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196226605860028488) (lf 7453340380972290916390) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5704491029) (lf 1035944471856726100) (lf 5704491029) (lf 5704491029)) (node (lf 12148170899) (lf 9150503904843137646664) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 8191020978444014092300) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129386946608) (lf 936857581124190278) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 2214846491) (lf 1144050653854679160) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 1117009263874195540) (lf 12953575611) (lf 12953575611)) (node (lf 991305) (lf 8191093040436098662420) (lf 991305) (lf 991305)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 15503515811) (lf 1144008871808516140) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 9150666047623862812768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442819) (lf 909828290536620064) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302667) (lf 1116994971229945914) (lf 1302667) (lf 1302667)) (node (lf 7449468971) (lf 8855491096656953032756) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 828753600028393480) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071985919098699946) (lf 7453340383171314171946) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1237015) (lf 131950724382806) (lf 1237015) (lf 1237015)) (node (lf 828761849185206420) (lf 1144024264971305032) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132505178546321) (lf 7453223273088327909388) (lf 132505178546321) (lf 132505178546321)) (lf 2023603)) (node (node (lf 12819095703) (lf 8633913981795782049820) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 8634112170965712289876) (lf 35738356162593) (lf 35738356162593)) (node (lf 999919527894007962) (lf 7305793440084505690132) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326223))) (node (node (node (lf 1368199) (lf 1008892087766876188) (lf 1368199) (lf 1368199)) (node (lf 96768164659336) (lf 8633913994989921583156) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874311) (lf 9372026982006338224234) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 7010528450110397169700) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 1116998268757737479) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446959) (lf 8634058113476532584506) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465227) (lf 909828288926007304) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332299202606) (lf 7453367408067613327408) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 50031738724379) (lf 1117012562409111563) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989973884518550) (lf 9150639012831959007304) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14698569875) (lf 101164465848332) (lf 14698569875) (lf 14698569875)) (lf 2089207)) (node (node (lf 123708011454621) (lf 981870486714236956) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033730115) (lf 1026943867054456918) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001951) (lf 7453223278585886048278) (lf 53332690001951) (lf 53332690001951)) (lf 3162407)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 9371981903129110954012) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505150469) (lf 1144050653250650198) (lf 55530505150469) (lf 55530505150469)) (node (lf 9371954918371161129118) (lf 828750302701420570) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 81000833945388945089052676) (lf 1116987273641295879) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 9150539922645040398388) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 936859236700815496) (lf 7453151213295266594824) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500755045) (lf 8781415882289246978086) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013707411) (lf 1053954472319729740) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 8412697187890150195264) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 5682263784414951669772) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 1071978769453793374) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944663597068) (lf 1080990363735162982) (lf 15944663597068) (lf 15944663597068)) (node (lf 104466155389082) (lf 8634103159368411021388) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120885321) (lf 7453205263087864905748) (lf 8120885321) (lf 8120885321)) (lf 140204243271870))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 8412634126500250615852) (lf 12148056197) (lf 12148056197)) (node (lf 125907840311429) (lf 9150666044325327929434) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806339) (lf 7453340374375221149722) (lf 6778806339) (lf 6778806339))) (node (node (lf 647185) (lf 1116991671687872523) (lf 647185) (lf 647185)) (node (lf 96768634470564) (lf 8486511179185817124916) (lf 96768634470564) (lf 96768634470564)) (node (lf 129206375243971) (lf 828747002958528520) (lf 129206375243971) (lf 129206375243971)) (node (lf 60480320979018) (lf 8191264187117543702566) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 99516339626131) (lf 1080980467862077524) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 8412670170690432434248) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 5903651734897633214476) (lf 114912858317001) (lf 114912858317001)) (lf 132507124760752)) (node (node (lf 4228112411) (lf 774704903586414620) (lf 4228112411) (lf 4228112411)) (node (lf 17114341567) (lf 8634058127770183745620) (lf 17114341567) (lf 17114341567)) (node (lf 51683154083914) (lf 7453250299084138692628) (lf 51683154083914) (lf 51683154083914)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 8486511174787770613804) (lf 11879637157) (lf 11879637157)) (node (lf 127007083520195) (lf 9371981942711529554020) (lf 127007083520195) (lf 127007083520195)) (node (lf 55531981545509) (lf 8191210140623480274976) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695879) (lf 918839886428602432) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 9372062981116543303732) (lf 11879702699) (lf 11879702699)) (node (lf 42336164282380) (lf 6494019600652427411464) (lf 42336164282380) (lf 42336164282380)) (node (lf 62129856929871) (lf 7453376411968333201450) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214780949) (lf 136348770959446) (lf 2214780949) (lf 2214780949)) (node (lf 12819308711) (lf 8634085142770878251080) (lf 12819308711) (lf 12819308711)) (node (lf 8855378520966094717072) (lf 828755799320117260) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 135255098540210)) (node (node (lf 35736342749213) (lf 8412616103305648078876) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362469408) (lf 8855491114249139077204) (lf 4362469408) (lf 4362469408)) (node (lf 1794205) (lf 882786897804951572) (lf 1794205) (lf 1794205)) (lf 3326231))) (node (node (node (lf 13490004101) (lf 1080949681804935196) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 8043681235024925491252) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 5534653800828964536328) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029808136231) (lf 8781415881189735350308) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731940489) (lf 1144019867529101376) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 8855464078357723643962) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5302214727) (lf 7305766411889671651336) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090831) (lf 8191264192615101841456) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 85232590957989897410068490) (lf 1053965467167572064) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581241) (lf 954875276960628812) (lf 1581241) (lf 1581241)) (node (lf 5704818709) (lf 7674737324360576057356) (lf 5704818709) (lf 5704818709)) (lf 2040054)) (node (node (lf 1008911880453079196) (lf 1053928081825906716) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14161584323) (lf 1117015860944044118) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 7453277321781414592534) (lf 69825364451415) (lf 69825364451415)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 9150666010240467468316) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681115941660810297348) (lf 8855446081551400173658) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338129) (lf 7453223280784909303834) (lf 6510338129) (lf 6510338129))) (node (node (lf 95118293082253) (lf 900818890849321012) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 1026919677798563892) (lf 1417261) (lf 1417261)) (node (lf 114362699776136) (lf 6493929528659879837704) (lf 114362699776136) (lf 114362699776136)) (node (lf 66527500755017) (lf 855785095410728998) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161207443) (lf 1117004867103031372) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 9150593972437638709312) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843434569) (lf 6272559594774731063308) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 7674755366246876266558) (lf 1974385) (lf 1974385))) (node (node (lf 10805813403) (lf 1144040758518464614) (lf 10805813403) (lf 10805813403)) (node (lf 35738356244527) (lf 9150666036628746534988) (lf 35738356244527) (lf 35738356244527)) (node (lf 8120967253) (lf 6272631656766815633428) (lf 8120967253) (lf 8120967253)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 954857684774584364) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 8855464099248444571744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024035) (lf 7674755346455666966554) (lf 6913024035) (lf 6913024035))) (node (node (lf 647199) (lf 954865384912748602) (lf 647199) (lf 647199)) (node (lf 96768634421388) (lf 9371954894725486215220) (lf 96768634421388) (lf 96768634421388)) (node (lf 8043708269824413548682) (lf 828750301493461000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 495454789460115498) (lf 828759099868315690) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 117110136348821) (lf 1117009263874179083) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557179428) (lf 9150539933640156676168) (lf 3557179428) (lf 3557179428)) (node (lf 132506252353743) (lf 7453178237092054122508) (lf 132506252353743) (lf 132506252353743)) (lf 974931)) (node (node (lf 6375858207) (lf 810733700605444124) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 8634085149367948017748) (lf 12819325087) (lf 12819325087)) (node (lf 14967070923) (lf 855785094202769428) (lf 14967070923) (lf 14967070923)) (lf 3260685))) (node (node (node (lf 13221666949) (lf 810733704162213916) (lf 13221666949) (lf 13221666949)) (node (lf 11879637129) (lf 9150611975841031946284) (lf 11879637129) (lf 11879637129)) (node (lf 1035937878814244998) (lf 9150666049822886068324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 55531914428452) (lf 8191264183819008819232) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 7600842271574581133446) (lf 981890281211904064) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 9150539925943575281722) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082829) (lf 7453250292487068925960) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 7674755355251759988778) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 270359) (lf 1026940568519524359) (lf 270359) (lf 270359)) (node (lf 16577405079) (lf 8855464086054305038408) (lf 16577405079) (lf 16577405079)) (node (lf 1728595) (lf 828759097855049740) (lf 1728595) (lf 1728595)) (lf 8121147479)) (node (node (lf 35736342732817) (lf 9150503880653881835548) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115288670369) (lf 9372026969911710318676) (lf 106115288670369) (lf 106115288670369)) (node (lf 1745101) (lf 8781559987581718446100) (lf 1745101) (lf 1745101)) (lf 3277083))) (node (node (node (lf 106507) (lf 810742500255236140) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 7822338320538517733428) (lf 58827831894059) (lf 58827831894059)) (node (lf 7047028805) (lf 6272523563778688778248) (lf 7047028805) (lf 7047028805)) (node (lf 131407143526599) (lf 909828290805055524) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715081) (lf 1008916277022687304) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 9150639005135377612858) (lf 11879702701) (lf 11879702701)) (node (lf 7449731143) (lf 7674728314962298044424) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 104465953521726) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 102815008776339) (lf 1117015861950873696) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711688377) (lf 8486457149184428113996) (lf 16711688377) (lf 16711688377)) (node (lf 6376054855) (lf 5903633724897170210836) (lf 6376054855) (lf 6376054855)) (lf 2039992)) (node (node (lf 1335331) (lf 8634058096983858167836) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1080989262411497558) (lf 15235342531) (lf 15235342531)) (node (lf 105784551419033653416149022) (lf 101165136936982) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 8855446047466539712540) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128323) (lf 1117019159478976598) (lf 46734412128323) (lf 46734412128323)) (node (lf 140202833862863) (lf 7674755344256643710998) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1269899) (lf 954857688331354156) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 954862082821095476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 8190984947447971807240) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846534) (lf 7453376408669798318116) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 14027202705) (lf 1117002667811340360) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607919) (lf 954868679890862144) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040730831) (lf 891787499989942280) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994799) (lf 1071965575314260038) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1286173) (lf 1080989263955099748) (lf 1286173) (lf 1286173)) (node (lf 32438948806682) (lf 1035940071327055948) (lf 32438948806682) (lf 32438948806682)) (node (lf 6510272597) (lf 6272586620770541846548) (lf 6510272597) (lf 6510272597)) (lf 69826908110910))) (node (node (node (lf 1597575) (lf 3162443) (lf 1597575) (lf 1597575)) (node (lf 12148056227) (lf 8043645201829859950636) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182403) (lf 8855464095949909688410) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321377) (lf 8781415875692177211418) (lf 15101321377) (lf 15101321377))) (node (node (lf 6346382602072256233604) (lf 1008905281906409524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26391299309604) (lf 1144013269855027252) (lf 26391299309604) (lf 26391299309604)) (node (lf 58829979623499) (lf 8191029983444245594120) (lf 58829979623499) (lf 58829979623499)) (node (lf 13282160193960349040712) (lf 999900283486847014) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 29139004465171) (lf 1008922874092453972) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482931) (lf 9150666030031676768320) (lf 1482931) (lf 1482931)) (node (lf 62128917192777) (lf 7305577262904345001996) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129789796432) (lf 936856481612562500) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 10537312397) (lf 1117024658043895920) (lf 10537312397) (lf 10537312397)) (node (lf 11732417495893935505438) (lf 1035944469373567060) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 8120967241) (lf 7305649324896429572116) (lf 8120967241) (lf 8120967241)) (lf 3293443))) (node (node (node (lf 2483200005) (lf 3162479) (lf 2483200005) (lf 2483200005)) (node (lf 1324114368157466630) (lf 1035922479141011500) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 56630687883331) (lf 8855491120846208843872) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772475619) (lf 7453232291282698944544) (lf 15772475619) (lf 15772475619))) (node (node (lf 1302673) (lf 1053944576715079738) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 8634112153373526245428) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 8191093033839028895752) (lf 1679437) (lf 1679437)) (node (lf 130857656139946) (lf 909828291207708714) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 954862087049461892) (lf 125353654517846) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 1053952271081717832) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579089) (lf 8191075021639542636556) (lf 132505178579089) (lf 132505178579089)) (lf 64877763379250)) (node (node (lf 10671579287) (lf 9150395794262824747036) (lf 10671579287) (lf 10671579287)) (node (lf 17114325151) (lf 8855464092651374805076) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066907) (lf 101165002719252) (lf 122610245066907) (lf 122610245066907)) (lf 3244303))) (node (node (node (lf 581639) (lf 954848892238331932) (lf 581639) (lf 581639)) (node (lf 12416589961) (lf 9372062976718496792620) (lf 12416589961) (lf 12416589961)) (node (lf 4899528773) (lf 9372026979807314968678) (lf 4899528773) (lf 4899528773)) (node (lf 125909249589412) (lf 828753601907441700) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 5435957261) (lf 1053947875249963072) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 1053944574500323386) (lf 16040583343) (lf 16040583343)) (node (lf 14027432077) (lf 8191147077034557440008) (lf 14027432077) (lf 14027432077)) (node (lf 110621361578709332567834670) (lf 999900284157935664) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 270345) (lf 1080983766665396314) (lf 270345) (lf 270345)) (node (lf 1107989974287270038) (lf 9150620998433449492552) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14295916739) (lf 909828289194442764) (lf 14295916739) (lf 14295916739)) (lf 16712130791)) (node (node (lf 106113677910173) (lf 8855392004271011168284) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115221553312) (lf 1080983764853276758) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690034775) (lf 7453178242589612261398) (lf 53332690034775) (lf 53332690034775)) (lf 3195173)))) (node (node (node (node (lf 286731) (lf 3244351) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 9150611967044938924060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 1144042956669141078) (lf 55530505183301) (lf 55530505183301)) (node (lf 1144037465621479630) (lf 1071939182069088278) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 42333143932933) (lf 1035922481624170540) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167038635) (lf 8486457135990288580660) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614601) (lf 828743704423596040) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365720617126) (lf 7231889380094826070054) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812127763) (lf 981896878281670732) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 1008911876090413120) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 8781559980984648679432) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 1071967774337515594) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888187405) (lf 1144039659006836836) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 9150566957436944203852) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510272585) (lf 6051252713483388846100) (lf 6510272585) (lf 6510272585)) (lf 140204310388927))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 9150485875051465343020) (lf 12148121765) (lf 12148121765)) (node (lf 117111478853765) (lf 8855491117547673960538) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859683) (lf 8781442897289941483546) (lf 1859683) (lf 1859683))) (node (node (lf 7527046286980775231620) (lf 1080962875944468532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 9150566944242804670516) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 6125012661583527231496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 7453367402570055188518) (lf 1925227) (lf 1925227))) (node (node (lf 5704687637) (lf 1053958868151468039) (lf 5704687637) (lf 5704687637)) (node (lf 1532083) (lf 954873077937373256) (lf 1532083) (lf 1532083)) (node (lf 101553901283135817486237712) (lf 666609717644263436) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 1071965570348154950) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4228128799) (lf 1144050654123114616) (lf 4228128799) (lf 4228128799)) (node (lf 140200686117051) (lf 1144030862041071700) (lf 140200686117051) (lf 140200686117051)) (node (lf 1794139) (lf 828753600833699860) (lf 1794139) (lf 1794139)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 1433767) (lf 8265123224305089069100) (lf 1433767) (lf 1433767)) (node (lf 98531217821732469624815622) (lf 9372063005305799114848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772442787) (lf 999900283084193824) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433739) (lf 1116994970222805003) (lf 1433739) (lf 1433739)) (node (lf 4228243495) (lf 9150639001836842729524) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 7453232278088559411208) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8781505956480817807402) (lf 1957999) (lf 1957999))) (node (node (lf 10256777031044682629126) (lf 136347495612423) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99517749035156) (lf 8265123239698251857992) (lf 99517749035156) (lf 99517749035156)) (node (lf 132506252353681) (lf 738667311682322444) (lf 132506252353681) (lf 132506252353681)) (lf 1859795)) (node (node (lf 14966579351) (lf 9150422815860589019164) (lf 14966579351) (lf 14966579351)) (node (lf 4362584112) (lf 8855473099850629562452) (lf 4362584112) (lf 4362584112)) (node (lf 1843419) (lf 7453367392674450538516) (lf 1843419) (lf 1843419)) (lf 3227927))) (node (node (node (lf 1630343) (lf 1026906486276390940) (lf 1630343) (lf 1630343)) (node (lf 101166211170440) (lf 9150422829054728552500) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453641) (lf 9372063010803357253738) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029942616135) (lf 7305676355290286866468) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288604689) (lf 1116998269764829248) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605713) (lf 9150566947541339553850) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465223) (lf 999900281473581064) (lf 5436465223) (lf 5436465223)) (node (lf 110621361574202983892762670) (lf 7453376415266868084784) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85231410240267290920763402) (lf 1117012563684425818) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526453) (lf 9371999941716876279880) (lf 12953526453) (lf 12953526453)) (node (lf 981901281160872082) (lf 1071957875780075532) (lf 981901281160872082) (lf 981901281160872082)) (lf 2023655)) (node (node (lf 123708011454609) (lf 1008892084881113116) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 1035951066443415638) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701903) (lf 828753600967917590) (lf 69825498701903) (lf 69825498701903)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 8855491083462813499420) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042021381) (lf 8412724223781565628506) (lf 55531042021381) (lf 55531042021381)) (node (lf 1144037465621381278) (lf 7453205266386399789082) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 81000834017446539126980612) (lf 1116987274648551468) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 9371900851529957670964) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936859236700815496) (lf 5682272789415183171592) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731273498697) (lf 828759099599880230) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161191059) (lf 1080976070084001868) (lf 14161191059) (lf 14161191059)) (node (lf 16174817457) (lf 8486484164185122619456) (lf 16174817457) (lf 16174817457)) (node (lf 44535523156041) (lf 5903624713299868942348) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762365821102) (lf 7453367415764194721854) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 17594132365324) (lf 1117019159478976519) (lf 17594132365324) (lf 17594132365324)) (node (lf 102816283967642) (lf 9150611993433217990732) (lf 102816283967642) (lf 102816283967642)) (node (lf 712777) (lf 7674566191972782178324) (lf 712777) (lf 712777)) (lf 140204243140798))) (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 8486421102795223040044) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 9372063002007264231514) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806307) (lf 855768598575562778) (lf 6778806307) (lf 6778806307))) (node (node (lf 385035) (lf 1116991672963498036) (lf 385035) (lf 385035)) (node (lf 792728653582860428) (lf 8634085131775761973300) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129207314784459) (lf 7231817306008113594376) (lf 129207314784459) (lf 129207314784459)) (node (lf 60480320978986) (lf 909818391173873702) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 117108525670547) (lf 1080980468130512980) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824083) (lf 8486457146985404858440) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595533) (lf 6051225687487578062860) (lf 132505178595533) (lf 132505178595533)) (lf 132507124760752)) (node (node (lf 6375596059) (lf 8264916049926136627228) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117039) (lf 9150566961834990714964) (lf 140200686117039) (lf 140200686117039)) (node (lf 51683154083866) (lf 8781415872393642328084) (lf 51683154083866) (lf 51683154083866)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 8634085127377715462188) (lf 12416508069) (lf 12416508069)) (node (lf 127007486189767) (lf 8855491123045232099428) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 8191237162221244547104) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1433759) (lf 954868683179196480) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 9150449853951027707962) (lf 11879702695) (lf 11879702695)) (node (lf 43985633050636) (lf 828755799051681800) (lf 43985633050636) (lf 43985633050636)) (node (lf 62129856929839) (lf 7674737340853250474026) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1543675913) (lf 139646433148935) (lf 1543675913) (lf 1543675913)) (node (lf 12819308695) (lf 9150593976835685220424) (lf 12819308695) (lf 12819308695)) (node (lf 8855446076609906966672) (lf 7453250294686092181516) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023543)) (node (node (lf 53328528793629) (lf 9150485866255372320796) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691389105) (lf 9150639019429028773972) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843413) (lf 7453376399873705295892) (lf 1843413) (lf 1843413)) (lf 3162395))) (node (node (node (lf 13490069641) (lf 1116978477548142603) (lf 13490069641) (lf 13490069641)) (node (lf 58827026571307) (lf 8633977045384704884788) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436416069) (lf 5682227753418909384712) (lf 5436416069) (lf 5436416069)) (node (lf 4353927054535982596166) (lf 7453277329477995986980) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 10805715085) (lf 954873081225707592) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 9150611983537613340730) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989323) (lf 7453340364479616499720) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090799) (lf 909823888732012592) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 102815008792731) (lf 1053965467436007520) (lf 102815008792731) (lf 102815008792731)) (node (lf 2039993) (lf 8043735291414593568844) (lf 2039993) (lf 2039993)) (node (lf 46734747664404) (lf 8191246158425383026700) (lf 46734747664404) (lf 46734747664404)) (lf 16712122552)) (node (node (lf 8265006124671624773776) (lf 1116978477548617756) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15235326147) (lf 1144037459110920278) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451407) (lf 8781442895090918227990) (lf 69825364451407) (lf 69825364451407)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 9372062967922403770396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115943860034904068) (lf 9150593986731289870426) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689952801) (lf 828753601236353050) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552868493) (lf 918833289358835764) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131685) (lf 1035926877187522612) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 828744803935240200) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 882806693175001126) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013756563) (lf 116557292945492) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 9150611986836148224064) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 6493920523659648335884) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 8191264200311683235902) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10537361557) (lf 1080992562758418538) (lf 10537361557) (lf 10537361557)) (node (lf 35738356244511) (lf 9372062994310682837068) (lf 35738356244511) (lf 35738356244511)) (node (lf 794709) (lf 6493992585651732906004) (lf 794709) (lf 794709)) (lf 3195139))) (node (node (node (lf 4630585349) (lf 3342687) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 8265096202707324796972) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172896167501956) (lf 9150612004428334268512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 8191264180520473935898) (lf 15504023779) (lf 15504023779))) (node (node (lf 647215) (lf 981886982677020730) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 8486529193584326639668) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 7453205256490795139080) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962059) (lf 7453277332776530870314) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117110136283269) (lf 1117009265149542484) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179412) (lf 9371900862525073948744) (lf 3557179412) (lf 3557179412)) (node (lf 123709085556937) (lf 6051252709085342334988) (lf 123709085556937) (lf 123709085556937)) (lf 974899)) (node (node (lf 10805829787) (lf 8043591149838238384156) (lf 10805829787) (lf 10805829787)) (node (lf 17114325179) (lf 8855446078252865290324) (lf 17114325179) (lf 17114325179)) (node (lf 14967070875) (lf 891813891221798932) (lf 14967070875) (lf 14967070875)) (lf 3293453))) (node (node (node (lf 13221798021) (lf 837755301926486044) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 9150620983040286703660) (lf 12416508041) (lf 12416508041)) (node (lf 1035941177416278150) (lf 9372026978707803340900) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 57181383196708) (lf 909815092638990368) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1187857) (lf 1026926277217255488) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 981886979388653626) (lf 12819226795) (lf 12819226795)) (node (lf 13758980293) (lf 7674611221371986198536) (lf 13758980293) (lf 13758980293)) (node (lf 69826438324327) (lf 8191264189316566958122) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 188425) (lf 1026940571136852058) (lf 188425) (lf 188425)) (node (lf 12819161239) (lf 9150611991234194735176) (lf 12819161239) (lf 12819161239)) (node (lf 5839167571) (lf 7453277316283856453644) (lf 5839167571) (lf 5839167571)) (lf 8523800679)) (node (node (lf 53328528777233) (lf 954848888681562140) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115624272048) (lf 9372062998708729348180) (lf 106115624272048) (lf 106115624272048)) (node (lf 1745053) (lf 936830093333495828) (lf 1745053) (lf 1745053)) (lf 3293467))) (node (node (node (lf 221195) (lf 837764098019508268) (lf 221195) (lf 221195)) (node (lf 58827831861283) (lf 918833285802065972) (lf 58827831861283) (lf 58827831861283)) (node (lf 4899512329) (lf 6493884492663606050824) (lf 4899512329) (lf 4899512329)) (node (lf 131407143526567) (lf 936849888569327652) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456905) (lf 1026930672914726923) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 9371999934020294885434) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449862223) (lf 882780300735184904) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735759) (lf 909834889216999492) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120409073868947) (lf 1117015860944044043) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 8634031101774372962380) (lf 1531963) (lf 1531963)) (node (lf 6376054807) (lf 828744804740546580) (lf 6376054807) (lf 6376054807)) (lf 2089087)) (node (node (lf 2617548835) (lf 9150566931048665137180) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1117018059967332438) (lf 14161633475) (lf 14161633475)) (node (lf 105785658228184424664121374) (lf 7453340372176197894166) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260715))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 9150593952646429409308) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 1144040757645852758) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202833862815) (lf 8191264178321450680342) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1400971) (lf 981879286095626284) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 8043735278220454035508) (lf 102816082665643) (lf 102816082665643)) (node (lf 7047028745) (lf 8781280757807751200776) (lf 7047028745) (lf 7047028745)) (node (lf 1108016365720846502) (lf 7674755351953225105444) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1204243) (lf 1117002668079775816) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 8634031095177303195712) (lf 12953460909) (lf 12953460909)) (node (lf 13893198023) (lf 8781541966586139164680) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485263) (lf 936859785516154954) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 18143888236565) (lf 1080989264223535204) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 1080976068271849548) (lf 105015911276715) (lf 105015911276715)) (node (lf 5839167561) (lf 828747003763834900) (lf 5839167561) (lf 5839167561)) (lf 69826907979838))) (node (node (node (lf 1204363) (lf 3195211) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 9150449846254446313516) (lf 15369281699) (lf 15369281699)) (node (lf 117111747322053) (lf 9150612001129799385178) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025113761) (lf 828759098794573850) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7526974222789667537028) (lf 1026919680415924276) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26391299309580) (lf 8265123228703135580212) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829979639883) (lf 675614717875765256) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196222757368004680) (lf 101166210678822) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 46732801122323) (lf 1026937272601968724) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 9372062987713613070400) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192721) (lf 7453151215494289850380) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129789796400) (lf 909835983359918150) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 720662262378037388) (lf 1117024658312331376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732696719620923834398) (lf 1053958868151484500) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 794697) (lf 7453223277486374420500) (lf 794697) (lf 794697)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (node (lf 1324114368627269638) (lf 1053936877918928940) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 56630687948871) (lf 9150639026026098540640) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007363) (lf 7453250305681208459296) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433745) (lf 1080966174479351866) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8855473082258443518004) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 8781388844198808289288) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857655943338) (lf 999900283755282474) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7822230220957683957892) (lf 126452897726550) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101167217918116) (lf 1080973869248593992) (lf 101167217918116) (lf 101167217918116)) (node (lf 132506252353737) (lf 828752500785184780) (lf 132506252353737) (lf 132506252353737)) (lf 2023651)) (node (node (lf 12819095707) (lf 9371756723147742019612) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 9150611997831264501844) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122610245001371) (lf 1071957876316946452) (lf 122610245001371) (lf 122610245001371)) (lf 3260687))) (node (node (node (lf 1122439) (lf 85771235803164) (lf 1122439) (lf 1122439)) (node (lf 828759099600830600) (lf 837768492509249588) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259987013) (lf 9372063008604333998182) (lf 57729259987013) (lf 57729259987013)) (node (lf 125909249589412) (lf 7453232293481722200100) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 2214731785) (lf 1080969472745799744) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 1116994970223034426) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 8781442887394336833544) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110620845065368920025317422) (lf 101166881767472) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1269787) (lf 1117012562409111559) (lf 1269787) (lf 1269787)) (node (lf 1107986675349635222) (lf 9371981927318366765128) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14295916691) (lf 936849886958714892) (lf 14295916691) (lf 14295916691)) (lf 2040055)) (node (node (lf 123708011454623) (lf 9150539909450900865052) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 1117012562409111638) (lf 1597507) (lf 1597507)) (node (lf 69825498701915) (lf 828750302432985110) (lf 69825498701915) (lf 69825498701915)) (lf 3227941)))) (node (node (node (node (lf 548875) (lf 3277119) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 9371972895929856196636) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 1117024657037197398) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008928926708908190) (lf 6051252716781923729434) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 42334217805837) (lf 1053936880133685292) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 8634031088580233429044) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912455598217) (lf 7231790284410349322248) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870067985174806694) (lf 7305676356389798494246) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 1008918476045942860) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607917) (lf 1026926274868330560) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040714439) (lf 936823496263729160) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762366017742) (lf 114361558171728) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 17594132414484) (lf 1053968765970890854) (lf 17594132414484) (lf 17594132414484)) (node (lf 104466155454634) (lf 9150593979034708475980) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120967255) (lf 6272613642368306118676) (lf 8120967255) (lf 8120967255)) (lf 140203773386943))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 9371846803936382615596) (lf 11611185285) (lf 11611185285)) (node (lf 125907571875973) (lf 9150639022727563657306) (lf 125907571875973) (lf 125907571875973)) (node (lf 6913040483) (lf 909828290133966874) (lf 6913040483) (lf 6913040483))) (node (node (lf 253969) (lf 1116991671687872519) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 9371927873127721943092) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 6272586614173472079880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801099) (lf 7453376409769309945894) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 29139004465157) (lf 1053958868151468043) (lf 29139004465157) (lf 29139004465157)) (node (lf 1466531) (lf 8043735289215570313288) (lf 1466531) (lf 1466531)) (node (lf 101553901350691461298454544) (lf 8781316788803793485836) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175186128) (lf 8781650089261079969866) (lf 16175186128) (lf 16175186128))) (node (node (lf 6375612447) (lf 6641602571436743295004) (lf 6375612447) (lf 6375612447)) (node (lf 12953575599) (lf 8265123246295321624660) (lf 12953575599) (lf 12953575599)) (node (lf 52232909840411) (lf 7453232284685629177876) (lf 52232909840411) (lf 52232909840411)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 8486484153190006341676) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768226848774) (lf 8855473108646722584676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8634112179769926238370) (lf 101165808025632) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695883) (lf 1116994971498381370) (lf 1695883) (lf 1695883)) (node (lf 7449468967) (lf 9371999930721760002100) (lf 7449468967) (lf 7449468967)) (node (lf 43985633099844) (lf 8191102041038283653128) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129856929895) (lf 7305793452179133595690) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10671546515) (lf 136348502523990) (lf 10671546515) (lf 10671546515)) (node (lf 101167217803412) (lf 8634058121173113978952) (lf 101167217803412) (lf 101167217803412)) (node (lf 8855446076609906966728) (lf 828753600296828940) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1859763)) (node (node (lf 14966841503) (lf 8486367050803601473564) (lf 14966841503) (lf 14966841503)) (node (lf 4362584096) (lf 9150621005030519259220) (lf 4362584096) (lf 4362584096)) (node (lf 1794261) (lf 7674728321559367811092) (lf 1794261) (lf 1794261)) (lf 3277079))) (node (node (node (lf 1122313) (lf 1035913685531148316) (lf 1122313) (lf 1122313)) (node (lf 101166882275464) (lf 8043645206227906461748) (lf 101166882275464) (lf 101166882275464)) (node (lf 7047028807) (lf 9372063014101892137072) (lf 7047028807) (lf 7047028807)) (node (lf 61029942616103) (lf 7453250307880231714852) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436088337) (lf 1116998268757737483) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 9150593969139103825978) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376005711) (lf 101164197412872) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090855) (lf 8781541988576371720240) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 85232590831888008332066826) (lf 1026943869671735392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515701) (lf 9150666034429723279432) (lf 1515701) (lf 1515701)) (node (lf 1744981) (lf 7453340366678639755276) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 864779649745649808) (lf 1026906483659030556) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13356277955) (lf 1053965465221333078) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701855) (lf 7453232285785140805654) (lf 69825498701855) (lf 69825498701855)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 9150638988642703196188) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 8486511200076538052698) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1144036915530023070) (lf 8191075029336124031002) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 81000834017453136398098442) (lf 1116987274916986924) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8633913990596238000266) (lf 981883680853770292) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 110514207752328) (lf 5903633718300100444168) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642343) (lf 7453277330577507614758) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403111059) (lf 1117004865827602439) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 8634058116775067467840) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412365) (lf 6051198665889813790732) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762097385646) (lf 7453376422963449479230) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88521223397525) (lf 1117019160485757030) (lf 88521223397525) (lf 88521223397525)) (node (lf 855786745484361882) (lf 9150621000632472748108) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 991319) (lf 8191075026037589147668) (lf 991319) (lf 991319)) (lf 140203706269886))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 8633995055385167888428) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167502018) (lf 8486529217773582450784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7181492323) (lf 7453367395972985421850) (lf 7181492323) (lf 7181492323))) (node (node (lf 385031) (lf 864793392365174842) (lf 385031) (lf 385031)) (node (lf 96768634470540) (lf 8855446060660679245876) (lf 96768634470540) (lf 96768634470540)) (node (lf 129207314800843) (lf 7305604282303086018568) (lf 129207314800843) (lf 129207314800843)) (node (lf 60480320782378) (lf 8781559997477323096102) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 117110136283283) (lf 1117009263874179079) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 8634031099575349706824) (lf 1482805) (lf 1482805)) (node (lf 123709085573321) (lf 6272586616372495335436) (lf 123709085573321) (lf 123709085573321)) (lf 16174940336)) (node (node (lf 4228112407) (lf 9150359765465805717532) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117023) (lf 8412724220483030745172) (lf 140200686117023) (lf 140200686117023)) (node (lf 51683154018330) (lf 828759098391920660) (lf 51683154018330) (lf 51683154018330)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 136348770959367) (lf 13221601413) (lf 13221601413)) (node (lf 11208532105) (lf 9150593961442522431532) (lf 11208532105) (lf 11208532105)) (node (lf 927851487757353094) (lf 9150639028225121796196) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57181383442500) (lf 7453376406470775062560) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1695903) (lf 954868683447631936) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 9150503897146556252218) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082885) (lf 7010528434717234380808) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 891806191687614506) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 188437) (lf 1008926169741606919) (lf 188437) (lf 188437)) (node (lf 16577454265) (lf 9371954905720602493000) (lf 16577454265) (lf 16577454265)) (node (lf 8855446076609906933904) (lf 765688909446594572) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8523817079)) (node (node (lf 4362346525) (lf 9371846795140289593372) (lf 4362346525) (lf 4362346525)) (node (lf 106115691389089) (lf 9371999948313946046548) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843405) (lf 7674755343157132083220) (lf 1843405) (lf 1843405)) (lf 3195163))) (node (node (node (lf 900799099506311300) (lf 1116978478823964700) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58826892337187) (lf 9150485879449511854132) (lf 58826892337187) (lf 58826892337187)) (node (lf 57729796874309) (lf 5903588682303826657288) (lf 57729796874309) (lf 57729796874309)) (node (lf 4353927054535982596134) (lf 792723701350400036) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 11879456909) (lf 954873081494143048) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 9371972912422530613306) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731147) (lf 7305793433487435923464) (lf 7449731147) (lf 7449731147)) (node (lf 140203907735783) (lf 8781560002974881234992) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 102814874558611) (lf 1080987065200279648) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526453) (lf 8265096220299510841420) (lf 12953526453) (lf 12953526453)) (node (lf 14295802005) (lf 7674755338759085572108) (lf 14295802005) (lf 14295802005)) (lf 16712122552)) (node (node (lf 1008911880453079184) (lf 1144000075715493916) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624729795) (lf 1035953265466703958) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451359) (lf 909828289865531414) (lf 69825364451359) (lf 69825364451359)) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 7822230229749414133804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853827) (lf 9371954915616207143002) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510223393) (lf 7453232287984164061210) (lf 6510223393) (lf 6510223393))) (node (node (lf 95118293049477) (lf 954862086377865268) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 1053941275965440052) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 7231799291609604079624) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454227529) (lf 891813892429758502) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161240211) (lf 116557561380948) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 9150620994035402981440) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 828743704692031500) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 909831585313407038) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88521223348365) (lf 1117021358502264839) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956091) (lf 981901273039814740) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120868937) (lf 828752501322055700) (lf 8120868937) (lf 8120868937)) (lf 3227907))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 8634031084182186917932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 9371972933313251541088) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772459235) (lf 909811794104107034) (lf 15772459235) (lf 15772459235))) (node (node (lf 81605370723245044590002182) (lf 1008908580441292858) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8855464075059188760628) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478226456714) (lf 6272631650169745866760) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962027) (lf 792726999885283370) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 810733704834072708) (lf 123154362794070) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 29140413874196) (lf 1008916274136924232) (lf 29140413874196) (lf 29140413874196)) (node (lf 132505178579145) (lf 6272613637970259607564) (lf 132505178579145) (lf 132505178579145)) (lf 811091)) (node (node (lf 10805829783) (lf 8412526031313100505116) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866543) (lf 9150593983432754987092) (lf 140200551866543) (lf 140200551866543)) (node (lf 14698569931) (lf 909828289731313684) (lf 14698569931) (lf 14698569931)) (lf 3326221))) (node (node (node (lf 73735) (lf 864776899690758172) (lf 73735) (lf 73735)) (node (lf 12416589989) (lf 9150638997438796218412) (lf 12416589989) (lf 12416589989)) (node (lf 1035941177349128326) (lf 9372063007504822370404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 125909316706469) (lf 8781559994178788212768) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1140957193) (lf 1026926277485690944) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 1008908577555529786) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 8191120055436793167880) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 909820590197129258) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214764553) (lf 1035947770391609434) (lf 2214764553) (lf 2214764553)) (node (lf 16577454231) (lf 9371972920119112007752) (lf 16577454231) (lf 16577454231)) (node (lf 6107603027) (lf 792710507210866700) (lf 6107603027) (lf 6107603027)) (lf 8523800663)) (node (node (lf 53330676293661) (lf 8412670146501176623132) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624272032) (lf 1008926169741606998) (lf 106115624272032) (lf 106115624272032)) (node (lf 1679517) (lf 8781587009179482718228) (lf 1679517) (lf 1679517)) (lf 3326235))) (node (node (node (lf 352267) (lf 864785695783780396) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8265060178308352278580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 7305541231908302716936) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941383) (lf 999900283352629284) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940553) (lf 1035937874518523976) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 9150666026733141884986) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448523) (lf 7453376393276635529224) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735727) (lf 936856486981271620) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043492070650799079562) (lf 1117015862219309152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 9150539935839179931724) (lf 34638576050203) (lf 34638576050203)) (node (lf 5839052823) (lf 7453160227091591118868) (lf 5839052823) (lf 5839052823)) (lf 69826975227999)) (node (node (lf 2885984291) (lf 8412724189696705167388) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1144039658134208598) (lf 15235375299) (lf 15235375299)) (node (lf 105785658228184424395685918) (lf 7453367393773962166294) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p32979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cc16182830f8a0bb40c2903ca13f37bc08681b31d220dfc03f82c3213e06140b687db10961ff414281ff2143399c1318ea0a13f012c03380f300ee020c16187a9014e1f1414d87f910aa200c17982f507920f2c72281f31d6a14f43918eb0a09b00bc2ed8146902301f482647c580fe020c142828303fe0a6c3e28e66901f203c7ef814d0bea1f4440883a8901f17cc2f8880ea13b01f40c2819f02da042c6bf445f80da117a826c17320530a1481487da902320ec408480d859a018c0d9904d101a3f0281cd0390fe5426e16681b306fe3f041d4880d8fde2144406482d902620b23eac8530fa93e1e7e082791f0d426603d80e305460104048509790a221543f387ef1006087c12190958d220bd2849c02f087542460df80daa00b40141424f43810e3d0a7a4c0511e91423e16f8718a11b1d7c3c2508b88c214ba2d8c5b10e89422630c80f30096019c0f18185014e14f403b508780c6090a842c0f109de02fa841c26305651f1e3e380be8f43018c3d05081820a140406d507f8ac23d1283ec10520f7140c06d4ff79fee025283cc30101b541de18180daa0eb1c84296481b90361eaa839c18503dd41c605f88270f8541be1f69054a0db0b1c7e05069820a41a2835c81d104f21544135069810e0b4c06d44bf811212fa3e0c05f017e1f0442987ab00e200147e250678622036a832c10103e1418e1ed81ee89870224261505d836601f482e50618a06185a82fc1fd048141760868fdea0b700dc04a5059905e14b23e5c7cb017d415e05f87c110a61eac03850558d6212ba829c61d1ead203e05f87c71096203c1d450518f8202fa827c37f07513f167e28242a09b0dfc1d2504b87960bda824c84b101d3f4600a80bf1fa21e72823c83b0ffd41160879040a0870b6438c504180d207340a8503d836601f481e503f90a2205a411c813104540f61d2816d2077204481cc83b0fb93fde7fb80bea06f1f0c05f4fd386fe02fc7e9816c9eaf02fc2978f570f8140d616c872ea0671084115503186a60f8213fc37f04fd40be2b085e50b6940b616b83c6a05701fc13f502990961ff2813c83710261efa812c7ff10761ef2811c08301ee0ac43e25021a03e2a3c09589c0a03f04a409689e2a03b1b34343501b8f9202fa7c2c31f06791fde3fb8f8505e540661b983dca02f094c1b1501584b20daa809c75f0bd21e1a808c25506d53f6e07a8fdaa01f141406d500d81e61ea27ddc0c501963eea805c3d701f607ba804c31f0675401e1409005817e3f443fc500390a21fba3d7c8510f5d3f7e03080bf1fbe0532800c7f91fc60bd27bdc04d1ef51ede42a87b69f7b3ef417a47c580aa02923d0c0bf0f8a1e843f782469fdb01fc03182011fda0a043f68fff90aa1fe27fec1eb07c93fee0318fec9ff306ac0c480bf01263fde3e088530f693f7607182a305e91ea6041804b01491e9e41180bf0f521f2a3cdc7eb0fe61e6c3d387ab10423f727fac7c5017d3f767ee80709fe7214440f4ff187d23fb42258fef8fe620ec4104fed8402090a7f5c19f03dd3fa606d802702a13f9e04882f31fcb1edc7f1c85510053f8604484ff01b51f3642887cc9fbf1f3442887c4900f1e9c4034fdd800e112a7edc083033e3eea7ecc84b0fb53e1e7c382f29faf018c7e5cfcb017d3f367e687ea9fab214c3f547d790aa1f5a40dc85310353f4e3eb8fd190aa1f0a7e7c3d9078d3f2e7e587c8830302140c047cf8f9e212c3f84fcd90a61eaa7e1c0871f853dc60448f709f9709047e4c7a70fe53f1e31886b29f8b1fcc05f87a70f913f0e16e8294830702140c14fc1840209020c1c11703053efe1798fbd817e200442987c09f77014c0524fb98eba1e127dbc08503053ed63ab87709f671bdc3c94fb183a20f927d7c16b031d3eb63ab87869f570b9c1e64fa9864a0d227d0c7671f413e9e0f083ce9f4b15842da4fa383be0f3a7d0c37b0eed3e7e08183e49f3b0e441c9833305253e6e7cc8752860b0c6418280da9f3300b4017864e9f2f082c16f82929f2b0b74148455985b60a4a2a7c54f01921562102c20504060e527c9c391072a021c10182dd05253e461d683909f1b17547c64f8f8bae3e360f981f103820f727acc4ed0e463d627a9c3f71ea53e2e044850707ee130a7becf7d1a1e11bc6804f8985ea3e1e3f58f8590a620027b7c0c50192183a3bccf6f0ef13e0e2868f81839a183a7bfc0c901ae07c27bec48108d2341222bc06d08ad3dee03380fb00ed3de642587ce9eef0c9c1a34f75819e034c0194f7380da141c22b4f718a12130a7b7c7630c193db603687730eca117a7b5c0fb037e07ba7b4c72f0e6e0b647b3c51101b53d9608a856c9ec7070c3074f59800e000423584491eb214b27b0c7650ef13d7e2f386209ebb03ec0df81f083f3043c0a041f383f203140f94f5b8ec61dda7acc81b1eaf214c4174f5585b21c5a7a9c0890a0e12ea7a8c2350cd13d3e0e1862503e11846280806d09120fbc22c460d8c22035c3064f4d8386189c28186129e97019c280848d08b13d2603380ff091e01da7a3c501091a115a115c23d045600ca7a2c4a50b653d0e16f82949e83081c1484f3f894a1ada2a4c4a50b7114de29b854901b53cf608f817e9e773cec5de858917e13cee2c7859b175115962b2856700653ce62f28f378ac216ca79ac2ef05493cce28f8525171d) (ReplayFast.packedGroup 6 0x3ffc142828106fe1faa3f9c3511f821fcc6fe435185060d4440fcee91c523af43edc2c90f930dfc10087c3850a1ea63fd8369a00609021b0c3610e960da21a8c04b01e60a0c03182c106a2388c765807d03663f040df87a9030a01dc23087c90f860f2476281f720be18643fa8fc91faa3b7c41b901b100242ac76e86271db61c8c17a85310536131405447c988c20b0405980f11db63d242468ed11dbe3b4c1f486710f8b091c7f7844a8f8706fc85b8db3021603cc02580771d8a06cc03e82c100c6417c3f687f11f923f5476f87d72092406c400816f074e42ac17b85ad0efa3b74391909686a30a0c160820120da1fb47ff828505020a741a8837f21450d4602580f300ee01fc3e442839c3e3aac7488e9706fe0b241a88d51053e038c14187fb0ffa3ffc82387af2092200c3de90bb07920f2c7228ea10f86333401b884f012206140ae8def037e07bc0818eb105ea147c03847c39aa2038c748829f1c3e1f0c1318f6b1cce06140ff87fe86a3387c75581b31d220b241bf8e9701060d44666815d1bde01a43e28e4507960e940af880b1b5e3ffc029810f050a0a0c0fd801103fe0a6c019903d1cce0614056904d068a3a823e2ce1f06fe06cc0ae8def037e068c07a82c903de1f141e487fd20920e921a8c0831c3e3aac0d98e9105920dfc74b80f3103e3f8c0258e45037e1ea485b80771b5e042c85781fb0fb60d44750480f8376203a7c3c0631f0d1fde15f87f68fff0b243ff504d803e41327f3c07b1fcd415604190889fef01ec7fb4fc580c63f127fcc0e11ff11e6e032879aa0530b24814505180c6426a13fc07f04fd412e161904a9fdb020482a4f8f810241ba7c6c2cd20b93d660788f5890ab177c7c748538bba3e32428c06d2101213e03d905a909b0b1c7f6407180be01c20b6c07d02d909060318240812b01ec04a428180fe0a020b7c07d02dd05ce03e8172889b0194226444b80ca112a048c07b012112b604084ac88930194224445180ca1142227c065089d05c603e8170848b018c122424780c6091a0a6c061029912ae04084aa812701ec049409780f6025a425c521099d0a1603f8284895f0204257428380fe0a0a3cfc8510f3d20fe428883e8fcf21443f3484590a64142421c8531089209642988249027204c42748419026210a41ec813107920de40988369033204c40c483b9076213241cc83b10811fa641d87e8902b212c41c47e390961f8a3cec8550f391f9642a88148f4b21543f240158f4a00523d1c7a300291e7e3cf80148f3b1e7400a50bb86fe06cc16483a4a0db018c836500b8382402a7cbc0871f2d156604385589f2b021c7ca4f4780da3d1a25dc089097502b604180ac8153020c05444bd811212f2260c08909810a6604382988523021c1484293810e0a4a14ac08705293d060438f40852f021c14b445980da116203bc06700ed029e04180a6814b020c05240ab810602aa0a8c06902a13cf60428f3c82ff02140bf445b80da116a22ec06d08b942e63b287729ee70fdc7b950b7809642d60cf90b0a13f1c7c3918eb71d620b948074ff180ce13a406d82e51d6e13c427d909e8fef1fdc14047eb8fd63be23e4c7c908c20b0403180b301e23c6c7a4848d1e2a3c7c78b86711fe11f263e48ef8a167192c01950af81ea020c8148185215d42c607a8083215f029c2eb81f0a15b098c73750ab89de13e476d848d1da5425e7a68eda8ff3018c3fd90970ff142a614f8d64a14f429c0c481871a4d429e6a1818b1b2542961318d4a8fff01fc1bf82850ffe20ec3de902900060242121ce2f040201fc16182631c360a7412182808fdf392c0c38dbe84871fe442a88030ff621443f7804b01e6018c161806900ee090c85280f101da396472e848d0ce2395a852c2c305e60bd41e58e5d0ce21c8c72b848d1cb1421614087f90ffe215441d88030f7a0bcc04883c920e5420e14f829d1a9540a603f81b306fe40a40b647a981f63dac3d4908307b93f8e1e580ed06fe0b0c750807f04c6399c0ff829d0fee0a1240bcfe30ff11f6e23080fb00fe06140b687d90fb6214442588170ffa0a141418013000a07fc14d8e670152098c2628349047e194421484191d591fce0ad8e508fd70a741318e828f93012c07d82010582019c1318e8300ee3c7c14e8fed0ce20a0478b87f9091a215478d88030e460bd2221ce6f04c63b1205fc0e300c6019c0fe82a3008209043f987eb1076214c3e487a50f7a1f4440080bf002a02540a682f507ce110c28c8ed31e8e3b6a3e1c2c31d22387c6f78d5100fe06cc1bf8061021a038c14f82830ff21ffc42a883b0f86200c3ee80bf02da06140c4818b1c8a36bc07d8f7b05e60f240f781c31d66421427c909f9d6212347574fc18586207c7e08e231be206cc84f815b1c8d427e03380f3009601dc08680631d8a417c84f87f301e220ec76d87d1091a05342bf8ed2a13f417c76f87eb10a6200484f819f02ae36ca84fc04b00ce03cc03b80830f52029c14d82f305ea0f2439181f30a7a3b6a82fc06304c6417c7374fc18586427c100807f00c63f043f788510ff60a0414e90a39c36098c717509f840201fc161837f050a1fec42887ef00c60b0c7e0481f809603cc0338e911c3e37bc030909f016603c475890a30ff6214440f80771e9211842468ead1d5e15fc1f48448a14737bc086837f00fe)) (q (ReplayFast.packedGroup 6 0x12c0798067010601dc13184611dbe39bc39190bf053602a426283691c8e06ac82c90ab1dc2073c76e5059908a4162770c4e909e2036c1728ee086d307f439180f1058207041eb81f70c320da285fc1fd05820bd440287e72006421c3388ed309163b440248655043d417e8588e1f1c76080407882631c7e386c391905ea16301bc1a8509f85ca1c5a686c02d047d0d4640f8283017e0d4406280c901e603e468480ed0356080403182bf00fe3f2c27784f11a1634343c78617210b173430a4e89a10a427a1a8c0bf0506207c1a881a5017e0a0c40f83511d1242c4135509fa036411c140909b85360694052508589d213bc27684f11a1633fc6869055839e01b482a4e8984c60694744506f89de056c702505f853a4002744c2b320191ea60e7860e86a30d440798c9302a642ba1a8c201057e1ea4140829d05363a241a88cc29d13012c82f4e5b87de117a40fc283040201fc05f8399103e03a472d909f1cb6207c14180bf20de040c0748201057e3a247838d65053e00dc14090010ff6411c3d787bd00e2147c4274e8981d2080403f839906aa426c7444d71840235c2837ce5b103e0a0c05f81c10402397c6b283551d1305746984e5f81d20afc03f829f006e421272dc81f01d20a0c1008063057e01fc05f8e89217e364c725835520de37a406280c901f206c40868e5920da1fb47e487d71ffe406c14084ef1cbe0a6c14e8e5b1c82185c1a2904d0b5a4302837ce89017e0a0c40f90bf20de364a860c18502dd41be0d2805301d2080415f80a521620a6c7208281007641ba85fc1551bd20d5472550b1868a015405385db0291397e27884ef1cbe1e3c72d4e89850602fc74481c11d0e39ec02a81a3216142de7e6906ca15317640f750838f5e01c275ac50f07de1162744c1c107ae03d4742c1ef1aef17640fb4d719faa090240fc283040201fc05f83991d1235c46a1829f01c6207a6b8ce8501e2038c6408d771e9235c46b28201057e098c8418d4b050201243fd87e7043e19546bc4e85840201fc1cc8e8521363202742c39901f63a1475a804f00ee42dc783848d215242f685a884ca16f42a410090010e463c2a742c0fb04020afc131900b2106061414090470f7a3a1401a80911d0e352a742ce8500ed42d678586711e0542be1aa8ca2a15b36fc0ab8df68dd31ba468650a38c5207da850c50108bd427e6a1909b853e207a742c2012106400415f8281109a3a1481e8d790ff21c8c0248d771e9235c284bc5470e6d4206172850f01b53ad610083cf00fe3ad43fb829f1a953a261418e89210232f2844c53f0e6d400615f9001050142068408e871c8142061318e4a9d0f080415f829d1d0d41be3fc8e5ca0bf4034756c5df01513a261418ead1d114176417852a9d1303d4744829b053a330c02a81a301493ab6756829b0346403282dc02d02320d2411f505585ca036a1b4c53106d220ca756c2831d13080415f8e878f520a02742ce890e4619c4743848d1d091ea610082bf0f510a0e1418e45017e3ab46668ea106aa05646f7504d80a605242ed80ac9d5b0a0c72280ed057e02fc7568d51053e0624850903d808207fc7f8c091204a0a02756ce45009603cc07681ab00ee3ab47504eb580fe0a740ff87f69d5b03cc04182bf00fe098c1aa8e671d6a37bc14e81ff00c20a047ff8803206e0bd47f88723039e3ac4759848d09f23aba141c0bf05063ab47504fc1820607c2756c3991aa23ab4733835504c637bc0ae8ccc9d5b038c14f81d100fe07fc40fc3cf0fed0a0e05f82831d410fd61fa83f30ea51f0e0da8844850707041aa87eb1bde36bc14181551999110e3f387fa8507019c07a808303820afc1318e671d6a0a740ff8045213e0a043fd8fff0fce200c10f82f50caa03c47568f491d6102fe14180bf103d0e9e1bf87c28487062c77440bf84860a0c05f83a71d963b146aa8e470796388c0c484431cde3f0466d815902be37c46d9810f00b20d147f3c13f1fc717740a24fc19aaa391c1e58e23031242b4221c2c101c601041518fe6817f0a0c1d38e230486355405f844319b606fc0b18db30fe7043c0a844438886038c160804103fa0a8c12087ed1faa1edc400809105e606141e48f6a817f3b2c1b08df100fa06cc08680bf02ba336a21fc06304821fc47e48f790f62406c0a684e900e20054230843f07ce1fca05fc2c104c602fc73743a7850608041608243074e34ec14f8fbb850238f63fd87e3a00641b21d3c20105821ea4142828106fe0a7c6b742438506207c12183a719b61f8c719c1651c8d1f8e3f181bf0fd6202e0b18db28fe7115c76947eb80a642d23f1c15d1be10e9e14182430fd60e9c67a81651ca117b61428fff10150e9e100807f0582018c83687ed0fe23f247ff87e320920a14140837f053632e470a80e902be0f2c0ac81ad1b120e9c6f2901b021e1fcc0c281e30bda410471e47f3821e3eec0a847eb84020b0407a87eb20da1fb47ff828105360a741a88e828fd703d410082c120da1fb47ff828505020dfc14d829d1c360d4602a80a90bbe0292121c283103e0d4414187f30486391c7658ec501e6012c03b8e2300fa03b40d583cb0582018c1318e6f1dbe07f412087f11f923f543f19049203620041d384e92156412c3be8edd0e46073476d90550c29090e3f582431c653ba608590288fd70804160906d0fda) (ReplayFast.packedGroup 6 0x3f40268fdb033e0c1c86981f2a1bf068c6d350dd80a614a27c4c2011f123f6a86dc655088543660e08feaa1af03846b246e99aee3daa058c0b3016203743fd884705020a6c18d871b0e5a1ba286ace4b01de3c1a82ac35f0c0a41b43c887ed0dfa3ffc82a831aa1a7175c05350d19df208048314ee999ea3ba464950cf9926061c65e50cd8dfa1e42865c55f0b650f5e0c281891c8e04046d3424587ae0912864c325068d431e1328ec4a18b13bc42250c380d2072c06d4e09890a382285fc62703ed418e85f8d649b4f06fc83142439a96090c6d350c19a62090c6bf50bf848636fa858c7070f2142be651835519d542ae0c48db304be330a852c63f0cc1426e37886c6a12b13a47eb50919d0e0f1a7ebc2c7040201fc7eb507d836a3c2282ac29b05014136033807f0106403406d829b09d2401a81ed0011971402e1ed8e2ea00309947174ff1874e33d27f7c3a71add3eee77c82012052042c6df4f8985363eea7bcc2c704ca39ec7858efd0caa01242214f67860e4032786c06921213c0e0d981b11bf93bd606a81ee9de718bc32d4eed820218a42a84eeb8c4e07d2770c3c921753b7e12f8e669dbb0dfc0d9816c9d2f0f640e081ee9d0f0cb41ca435186a23a8272fc2d7039e41f23dec1cf0f79110e0ff82810886087a724c1410292044c1a34e298e2e1c54705c6450d9137ce30f852a9b730fa42244d5d8de6036a1a8c265017f0d447718351017e3b1240fc50d08bd1fe6160866f0e3e1b9a3dec2e51ecd1846286845c8a3318fc36443d79fde113a141c6450d1502fe1a88e2f0506080416080bf053e0a0482387bd01c601fc0318351103e06ac0c4861120361fe404b804319d63bf47a48f070a32400205fc3511c5e0d446b2881f06a202fc1eb8ceb02be05646df8df719c7072c3f946a787de143422b43d78106207c0d580ed05060b041a880bf01e6012c03b836982b6019c03f80631bee072c8368fc9203613a406d82e51e1a13c427d8f07091a3c0a1a8c0bf06a20da475e83d71c9235743538ce29abb357474b82c71c5239240c480e11b66098c73a4db3854240f21ebc3d719c60d540ae8df28ff300dc06f8ff087af0f5c0e080fb1aee402a1b4c351017e0a0c1b48db306aa37943fc815919711fe60768e2304020b0469d829f0502098c70d80410ff238fa6d9cdb31b720d540ac8df09c030c7c1c04db9858208046dc80370c2136e61aa81591a6136ce0768db31aaa336c0c482631b7201047374dff899a024a6dcc2c104c63b7c73781fd054602443dc87bd0fce400c403821f212a421a6d9c1ab00fa03b41608063040236cc0ad90af1b720a7c0c4804305023ffc81b80ed053e08041608281208e1ef404b90010a32133a6dcce87214936ce10080ed0582184464090a504020b0414e82810ff235e2308c0ed03120a7c7f8436985060b041a880bf06d2388c69d8e1504020a7c07181c105021fec82387af0f7a184465c803700e2213c800851f1cbe040c71d461184c6402c70d818520790da61418351017e207c6aa8e4706d2336c0ae83551be10da607182c104c6402c737818503fa0a8c02080910f721ef43f39003100e087c84382f50d223b7a141ce1f05063a421a8c0bf06d20d4467186110d4e39223f5c50108ad1a9e0ac83551be518461aa86a71be605546dc435186d202fc1a88cdb0c2236cc1aa8df10d4e056472346a783821faa308c35502aa37c2294c0f9034a1394053435186d202fc3538eeb1c161a9c0768529017e0d4476e835502b238241aa805301f2426c10082bf0502213480087fb0cd619c434c87af1c0201c4308803d1bfd382e70580f506d202fc7768eeb1c1603d47768529017e3b841a84ef187de115a770c1ab01ba08040318edd06aa05647028ee11bd63bcc14d8ef09de7080480087231c113bc61a281a520993bb640f8e149c170da405f86a71c163bae65c835502b23792705c6a70a5202fc1a88e0b00a63b72770c2bf00fe0a7401d828120021fec7ff87af206e146c0384e0b86aa382c0ac8e089c170d540d580ed0402018c15f807f0106056470284850e46400414d80a9098a416427484ed09e213bc7008e0b20aa381a76ec15f02b20d546bf46a786d202fc40f8cb91c2a07043f58d8906aa05546f2436986d21a9c74b8ebd058e012c07980771e92098c230848d1dd63bd473a8eed0caa012433883e9109a3fec14d87ed01521f9426284188d4f0da402580f31dba3a4416086a69da30b04337871f1f12421a353c0771e92098c230848d1da23b7c7378ed3009219540fe867107d2421c3f687f50fca208c420841b089a16243534edd86d2012c0798529216201dc131848d1c7e386c71c829d0fe319c442645298506387a1b4c0bf06d23a5c778808300ce03cc7708e2900fa3af4163820100c6012c03b84611dea14a472481ab01de1fc414d80a9098a3f144228edd105e073c295861d1de53b862778ee1039e3bca3f8c2c70402018c140884d1ffe3b7481b81cf09de3bca294c0f300963bd403b84611d7a0b1c7148067010607041eb900b03ee067c30c83551b7237cc08581b11dba21347fd829b0fe21fd40548f79106e131477085290e3a3bdc17280db0a22143c7798eed20bf16040a64ee189d213c406d82e51ded3b7633786711dee42047764369817e417c7488edb01e2388c03e82c100c6))) (q (q (ReplayFast.packedGroup 6 0x1fec68587cd074f15f40a6435ba15a06960d2815704ca328a0d2c265192505c61328cbc8073069401c817102ca38520b8c039034a05c41d38ce306b519ee0e58150874f0d440d2803902ca0b1c10083a71ca10a0e38b82830e2917d632690b286b705941ad45ed805e044c08a845f088719ec33f875286b705746f4417182c605946c94039834a0d4416380bf0072058c6c4900b02e206fc0ae8de482e338bc08081ef030a067c12f8d3b1b66386a01cc0bf020206941a880390886214405f8351034a00e422185ed06b605c40d481bf03863be4163820100c601fc1bf8f09101e37da0b8c101040207bc0fb8185033e189c77c81711aca0b6439687ff05360c6a1adc35b037e1f6c0ae8dfc86b70404163820100c607bc0fb8185033e189c0ae87ef06b61e5466181b3200a05c427482d90e5a38a20b8c2c70402018c1bf81b3200a0a143fd87fd20063f64824908702e20ea42fa86e31e5d110e163820107b2110a2f6c0bf06a2069401c81010bda0f64428c1c1034207ba2f6c5ed1aa20b1c100806300fe21440d481c30fb63c6c78e84ef2036411c140829b1fb635bc12f82a11d05214608082c703de06140cf87db19851fbe6988db304be37aa2f6c2c70402110e1ed85ed1df1090e1ed81011fb6067c02982b11c6d00e6080803910a238240df824307b2428a121c8511c1206fc121803902020b1c10080631df20dfc0d99005050a13a43fe8fd90fde35c4221906290a300e442883551aff058c0ae8d7e90a30f6c08082c70402018c6ea81ef10a20614041825f1b5d37560d481bf0386058c163820100c601fc6e48d7f1c3e3762428cd71020207dc428862702c637246ec8dd5036613e48024d718202035416c81f70c4e058c6e48ddb1bb206cc27e90048073040416380391c0e0b5c1ec81c103ee424471c8d65006e35c43d580711e0e12147854e399c120b5c0418eb3218538261218df69c0f00e46a8c7db1df11fbe10082c70bd9090e0aa8dbe8073090c163835502ba38146bf80391ae21eac704807084870b1c10087ef048637246b7818b1987097c6a84243820205748608da7030a097c12147ef82021f6c6e4815521be37f2221c08303de036c034909c834b0d4410080bf0886069465c8cbd06d233ac65c87ef058e330c2948e388fdf33ac68487ef19ea0b1c70380f71c71381e1638cc30356381c71cd0ab1901381e163820100c601fc0418e889987014c02c8c811c7e330a3f7c1ab0402018c80284ef1a161fbc8228ca28fdf0804163837f050a1ff4824810d2052075c85d4369997a324c8678153215e3ba20d2c351017e0694800826101fa0b1c3f7804d04ca01dc2468d7706d2020c72447f19a86390472e8e5705421fc21b4c0fd04ca0da26bbc2c7040242d477c8ffb06fe43843f647ef84c20b1c13287ef05ae35dc07e804b00ee123485e829b201a02a4703853f063521366df81611c95069605f82651c5e02fc1a8826504c239ec05f81a506a10da60268077058e392c0d58368834b21340d2884d04ca098471c8e7b858e39266b28e4b1cf638fe0c48db29c7303f4026826504c238de05385db1c91213607e900104ca21343f781a705ae020c72590ad035642548614e07834e0c1c756484d84c203f416382650fde0b5c4268d77a14e3aaa426c7ef058e0804031807f201a0a6c1408fff1c9606ac0ad904d206e072c0e7906f1c0d1fbe3f78fba88870d441638201017e04042218d771bde32e44268e39058e0804031807f035207040df81c319ea328c6858e1f86fe203e086880f102137be1a880bf04c209947bd8f49091a37bc0cf8e1f1c8a1f6c7bc8e1b054234ea70fc10105ae0f640e081f70a8e0c6c14d90bc9bdf098416390d31d2e34ec70d8e371c7e010415090da9aef08046bb8cb9192637bc0c28ee902ae42ba6f7cceb0202369c70f4d77a00204046bb818504ca3eec1ec81c1214535de08082651aee07bc0f981c121a2012c053853d00ed35de1ec8f6721a1110e05f810106a20b1c10080631aee110c65c8d091bde213471cc1ef030a067c6408db31986097c675484d87b233d42f6c37f0bda3b82221c351058e02fc1308f7b1dbe386c71f90d31a7601041508443109a19543388e37091638e276fc0bf04ca09841a882c71d2e06140cf8eab9aca36cc73d4e979ef6098408090d30fb63a5c722c2c71ade3a0c78f80410542110c42686550ce23c542458f169aef02fc1a88e4519d602fc1a88e451c5e02fc1a88e4502023aac76f90d107b207046bb4edf817e0d447228eab030a040404190ad037e3ac416b83d92122430c0fb8eb389d2181483e8fd69d633eec1a84eab82023aac74b90d09d573d9c7b590ac9c8b3914733c265197139161ed8ccd020208040318265192637bc0f781851dd20d5470fc157194537be0d481c1038633d48718d0a9b5f090c6a8cd6f1b663a0a121d0290486042c6d98d26999b34241328f0686a30d446668d5102ca39121fcc3fb07f21d4a6a8c351199a37bc07580df1d6235440b190dd1b5d37be75080bf06a233340b18daf00be387c7338d511d66061476f8eab06aa37ba76fc2c91b663b7a759c1011b4e37be0ae8dee9ccf0f6c0808fdb033e43641588f4f03de07cc75586291cce3acc0d48eb103fe438e27790049fa701fc1648fd2a00b01fc164837f200943867ff8284a1a7) (ReplayFast.packedGroup 6 0x399a876c1b1021a0532875c0610372406a874c3ff0ea5439e0f6837307bd277e8738129025a277a873c9bf02562a2a7f4c0691fd143960478194a1c71d8c3b950e18dee437e3b48790a143125c850849aa1bb103c86dc6310cad43663b583b30f29435e0e08e58a1ab433c39f86b2a1a718f43304deb8cc6198402e8deaa1a3023c26a50cf8bce16ca863c6cf0c6e1aca860c421085e00ca849c01b212542f602b80ac9c1702240438e0a8473020c0438239057142ee7648d6b053e3b9a7d9c7691f6542d61cc87929aa70a8c6a950b38c5e1d12857c5250e4942b62088656a157085c80450a3862a1cda84ec60f0f2d42563668784a0fb08d433150739b22361c0c48d1ea0df165c4a2506784620ad2831c083010e0c3c15b50558dd620ec80d504d9b1a062468b44a1893e12847e84d8f84f236160438d85209a06240c58d8ea09b361404180871a36061c69f5045894a1aca81ed03d025604a444f503d90b604b4432500b8c6209e4800c4a50d713f8e0418027003202147f181a69c4309e47104d858106021c0428d371c2206346c2443f806e13cc21f4fef810e020c7f74ff18112021c84d4fef860e0ada7edc22d05713f5e26585749f97020c0428e131a7206346c34fbb8bce16d2054c05701513ede36e8fb89f1309e41c04f798412082c3a94f4f80fe0afc80d4f2f820a155278fc673089d17fe30d85fe9e3b040478dc1c101b53c5e0808f158386036a784c50f08b93c0e16982ad1df3080c1484eed809e01da775c6a10d3a2d8a774c6970d361a4c5ad4ee18abe16d276fc69d0cb93b6e318865a9d67396406d808507293ac626484c71a453ab617783cc9d5705746884e97820603d46944e89853a40aa741c5af0955399e14f8e669cf701640a24e67812240948154e5d8abe3d1272cc08705ba036a084c109021a344a72bc11d1f6d394614f82012055392e02e80329c9307fc150902a9c8b191c720c76d0ea5205e15f82f3102e40aa71fc2bf03fe0a741404e3b89f619b42254e398e420bda21ec50708791dde1c58f9486e30dc43bb4e378d6a38ce1cc8273071d38be39c87829c3f03dc0544e1b83420f7a704c3ab1c0f0cb41c74e058c5e19626fec30707c937de116834682931d9c3ba41438292006c0a14df18da21e126f7c7670ee510f61fb8458886f10dc00f843c9bd70fc421c4de98ee637963a386629bb70c9c1ca4dd9862a1cc21f9c74d0cc6198402e83f308710d2e192834a9bab10c43334dc9851a0e526d9c6d10d6d36be31f86c29b4f07ac1ef4d93885619826bfc643006535de2f385b69ae30c541f24d6f8c8619040194d5185fe419a698c6ff01b5342e3b5879499eb0bbc1534ccd8262064a661c235068d32f614686c4992718fc3314851851a0e3a426c30f0e65206e18f83849023080c149480f810201fc3f7480b860e0f723ffc1df03211fc6281854d01b51fbe31886b88fc7157c2dc47c980c620847f98fc91fea003484346e3810603d406d467f80ae029a2e2c5d7097d14a60818eea8a2b1edc40e443f87da11cc1edc44b103601c21ebc1c3020641ea1b4c03d01d211fc038435b8c8a1b0a1a8c04b014d069616c872d0a0a1c4a0b8c0850c0a180c06d802302fd039e2e28f3c817f191438a40b18e3a19b43734039817e00e474890c719b638cc76290c719b60f6c07380b101d6037c76d83691aa902c607390c719b6388c0b88d55006e06946f8835507ae3b2c166825f1cde07f412080b10fda3f2427487b70f62024c03884c508c214547768eda834b431c66d8e2301ce05c46aa803707b6040403e81b1021a06941a888511d950d46166843e834b07f412f8e6e82e30f6c080807d1fb6067c86c82b11b4e3b2c7378df11e060b340fe803b021a10fa073d0c71016336a058c07d00c60b340d98fca807302fc1a880390162039c07580df02e239646a190dd02c6364a0b8c171034a0d6c6b2824384860da60cf862903e50d6e0d281631b7d06960d28d3b06b6058c6c441a5858e08040d2835b02ba34c41aa8fee86b70b1c7c441a59afe0b1c1aa87c902c637220b8cf0702e2057470241719c760b1c1aa87c91e3502c605f903d016200e41a880bf02e206941ad8ceb007203741a880bf04c2013403b848d06d2435c3f84369809a14a21adc265197a038486e8c80834b08041b48265109905c60588039017e43540b8826501de3422058c039017e06940588cb921a637bc69d80e51c7502c60d280b106b637bc675435b817e0d440d280b10dc607043f9835a834b02c471780b1007203741a880bf034a42b40df867f0f9b0f64742467f99d643440258077091a35da0d2c0b100720d4405f835b034a03743f781bf07b207dc16b9091058e080404190552185069601c80b10fde02fc0588ceb06b606940c28eb0834b3d9c7b540b186a20b1c10080bf1cce02c41aa82651fe102c61ad8039015e03741a88201017e0f6c0d28def194619fc16b81c121221df43f180b08cff04341008cf50cfe40a40e1907286b700e405f835b01de333233fc2c7040233d4685837f050a20443fd87fd0f9a41240a685f307510d6e01c8351017e0d6c33f81711c9519fe06e867f0dc60f640e081ef033e1fbe78380e51ac91b8e67582611d2e3dec0cf87db1c8919fe05780dd058e08041328ca31a1204340728c811fb6067c14d82811e9e)) (q (ReplayFast.packedGroup 6 0xc1c1bd81f107c92b166d987ef0b322d6a50ad1f1169d11fe2e884c3005e007c0a383f107fe47a48f2919b1f1609cc24e85d709c213647d0866118aa31ac5b48ac508fe2d4c6208c391776280c6248c450d3e1b5c0988de288ff1dec61681f3203e2c8c5658a1516c211fc2928ddc98d71d943424c55892a0524616c26304ca0aea5b4d1cd23be30ec3f791b31b6630946278a0b0bce1b740988de0942b31545b48bd3185a374450a813117a52c8e6358b231432077c6ca4acb9596366223fd12908fe3242565cde10c3a377a562cacb159e2b145558ab514ea1b5c2f385251e6147a63b187910a16130c1fe83ff23d147c62af90cea3df3d943a951ed86161cd28f5cab50b362b325f7c58917dd47a63b18753070e1e528f3c0f120b1479618591e49ba3179c2078dd0a3cb136439b51e38a161cca578c7ef0d6e2bcc3678af0a3c30e7c3c24bd19b661adc3678bd08ceb110433a46bb8c6e1b7435d51df8fde317462986cf0d6d47761cf8af4a3b71d6c55251cd8fde473435b4b6196c22da2635cc6b0a4a2db24e5ce01139547662a18736a3af080c33151d5a37e2f0a8e7d1cf0b121fbc62f8db318b5474e6058bf9237e30228e8cc0d0b1231b28e7c7ef17f636cc5ff51cd95861b4455f51cb8866472611d86669b8f36ec6e387811b85471e3a0833ca38b286c0988bd8a3871b5c7dc51c1837a036a61dc7ef187636cc61f51bf8d3a3ed24ffc7ef0d722edc4ff8741237b04c419e51bb8b0a302a8dcc131068146de1188666a36b08c433451b38fde2f246d98bc4a36308c433151af84620aea8d6c1df031d46ae16f8730840f081c16d82988f371e5c3ca87690f3546a63b18794a34f04440a351a583be2c928d1c5990b3616145a451a186161cda8cfcab10fde2ad2545ca8b0fde2a3a8cec7430679466e16f8714a3331ae43a08631070a29a28cbcad315a236cc566508381d6420a001c2c300053f4e0d98fd2a00b06cc802505b821e416a3fbc07f0fed46563498ca69c7303c471c45ff89de17fa827c2c9209d02c627d80b082e307240b845ed8a1e17b28c9c74f072144960209124a25311cc894513b88e244ea86ac6d121a943be0da90ee874f06e41d34f1f89f63c7a775c6931dd537fe0728dfe9e3b0b5c78e427f859209fa825c0ed20953fb627b8fec9f1f13cc7c7515189d645428c8c1c9228d44be01f912ea31f06fc0a85101822e44028c6c6911c0914a60e18528909f037c427518b864e0e3a8c4c1c901cd3e5e35f8f969e830b6c7a0518785260b7c1698734a30b19cc00251838e7e16e28c0c07d00fe206a8bfc51105be036a8bec6370d7145ee3a5838ea2f3085c15451778822134a8bac32d06c545ce3af8782a2e30eb43c9516f8766399a8b6c3991ccd45ae3a7868aa2d31d441b35167864e0e428b2c3e908991e6e28582df0d821c4a002c0050f35458e02c8146a2c3104476d515f8ec21d6c3af8c66a2bb0414080862aa25b1a7c34c86a318a12d8636b86d116c13df67be84712259456e5e78411172d4566348869f0d3a2d92774cb5d1dd22d62120c1fd059a09021a8c0f306a1455e02681f8a2ab03942788ff6a2a71924019515187d6131c2554559840e15627f5c1bf01ea3faa388c04908ee195420c470f8e1e0364388514f851a0aca8a6cdb7191a09846cf4f57858603c43918f56a29701f408681b11fa143ee2c585910b2e2efa653c7590ee1247665389230b1e2472653c59b0b1224fa650c67321f50096650802508e201a4033846f194d45263dc87e7043d451e2e3817e9e9f40ac8238f4e804b055c01251458e921d441b54e038fd2087a650c0251942055403680691c05372e17783d288ff372c23c847f1e55450e12f866299433284012512f831a03840494ca180ce01b40348157194144a62359128a24b0a8c04a4dcba25e3c823e9c83d0fa5323e0fe8240804b11840128017224a175c2ec85d50872008c00b814100da019c6478c9108fa372a647c47108ca323a8a0c1a103e144fe2ea81409c07121c701513d88de11ec67b513b88fa121c791513984023f127fdc2c71ff544de4d282ef11d9200e3d28802a26b0a8c7de4d059a0a119467e51338e021e4a898c179220544363b5910ca25f1214791512b8e7a0cf2892d1251bde44ac4bd512d8906121c795512b8b2624fa894c46719f53fe631e86628d1b01f47fc46898d1a1d1c3445127896a1b0a892cdef0b4a16344a7511383fa441a654c769222531de1f684aa87b70f6c63b818b19510f6e0c6818718e90016009800507b5448e3178656a2430c3c1f2511b80d2019c88d45158a2a024a05fc68b017e1a3288fc15b1939446e88c911b191a01a4033911d82a6327288dc0692232019c65d5119a23205640af8d7ca23336440aa8de6829b421c3e7814ca22f0564726511585ce09aa889c06d00d61bdc34651118bbe07c2887c3ad07c144360358069077a0cb41b5510b80da01ac884c63d0d15441e1608fc48f371e6c84351058532440e1968390a20307140a850ff87d2119422450fd83fa43ee1679086a1f3177409f50838a56420c419404b809603cc03b50f7803e009401580310aca15e287ac50f08b11b2e32286caa1e7137c878c3f10975399e3b5879280070dfc14f90f102da000c0088e66a1e31f747ec90470f7609fc0028090a1df16bc0b94e67857e) (q (ReplayFast.packedGroup 6 0x479631e8de38eda378a8f1c5c90ea5477e18a9088a3af085c8dc51d59bde315a8e9c167072d47466f791cfa36628b42cc872f0a86295a8e6c341067a1d0c39e85750caa1dc28dbcdef159941de18b9076a36714fc3975177811e45da8d5c6cd0e5d467e3c886cd0d65467620184911f6a11ec59b519b80aa02b28ccc4030ee211ec2488b32a32f1b34874c51317f30b9c39a44d388221fbc26982a122c129661fe90e8946f28dc52c84110aea15745234b939726023c269841117f12e4e8b68b92a3073fe434482530e6945ee1078ff8a2eb166c61f516d842e0d02894c6370dba1aca2dfc5bf0b823a1a80fc5470e5d3e4619683ab07213cc63b691748b7f16fc6ca84bd0062284e50982928553023c1544e63811e134a730c055014d37766ee833e9cab0c2c1594e5385ce0aca2dfc5d10ba616fc6d94de384a21a2a6f0c30b17a5377e0ef8395071e059c1cc87ff07a2022c17382b69bbb1d0c2ba4dd182ce33326d9c30b1b330acc15b8737045e03e40534d9589fe142c3974d8b841e0cea648cd8b1b3206246974c4189fe478a614c3ab203130963a58f908b7f16fc60ac3bd1a1530068ce857497f3315c2c48bf88b7f17442df830b0e6e13fc25e8731211e0cb47224bdb87ee141c25e4bd384620aca270c3f1236d0dee1bd84e116712f460bf8e86979b45ec3ca4bc5865a2ef61dd838e97670e545b4c38f038e05fa59cc30b056d2bf6318865892c3022c3ff492f80fa25843f1892e95ef17cc2d94af38ebe17cc3c34af186e60d82575c5e9073e394a572c0251209234601288d086f7177c1bd4ad99e72301255bc5f3153d29ae2c4859b17d5283e2cd8c148a83150406d4a0b85ce0f4a504c58f1745275e3f78c5e9397059c3f149bf8e860cea3cdc30b05751d8e12886888d7700bc00f81448d1f0ef43cb437b8ba20dec139849d0d761d8c3cd868f14d61fbc4df8a0f1b662a2c0b58af68d1f1e6c55b82071f1609cc24e8a6b0fde26fc54586b70d721b3c316868f15e205ac50449bf978a282c4eb8af28f3709cc24e879b14d61fbc6128db318511e6e55b82071f1609cc24e8a6b0fde309435b86b90d9e18b43478c208ec717441bd89bf0d76127457587630f36278c50c855f192216ca3cdc6bb0ec609cc24e8b4515fa2b642af85b30be62b923b1c76304e6272c1cc879a8ec71d8c1398b39168b05ac40d4b3995b22bec2c48ae495d717441bd89bf15d627ec5d98ac582623e1235dcab70e621cbc16984ff0d752ade28582df0d752a2e8c186b8937f17441bd8a6b137d1a3e3b4868e94d7270414c80d9098629a61ff8b6894270b4c8d549c18416475a4dfc273093a2a2c4e087ef233229a4554816b137d27065358aab13ae2702502c6cd22d9275e0b587e28ec71d8c8d4879105ba142c35dc2990062130a1bdd1e50ba20dec5628a0504e612744eb86bb14262adc6d98bd10d72311439c8b3d0d461dc255bcbd717662adc2eb8bba956f179c2d28b37188a2c8c5e54a1397aa36cc5ee46bb84e612745e98bdb17b21aec5e68c451672164c5d449d7956e47942e8837b158a2814139849d177a31045a28db30d6e1ae436787410b3e284c62291bd13ad284e8de8a12968b47446008c450b12167c5a24c918be627ca600c58918021a5c7da46db863a1b6a620c49d188232446ca8c450b12167c5a34d958b121aec6014c918b1230425dec273093a2ef46ca8db30d722874316873f0e8204c46484d9598da30bc8f88c498bae311a5dec49d18d231bc35d8c63188a2dbc2c38c0e956f17448f2837b158a2814139849d156e2a3c54a8db315212ade24e827323ca0dec2e88ac5140a465c5de85d7156d311621490d2956f2adc6d9859b15752ade2cd8ab6977b175c8f54bb186ca2d3e0e2811702fd28165a785d71f1609cc24e8a0518922ef435b86b90d9a1b3c3168c4517722ec479c8ba4977b2ef42c78ba898932f6435b86b90d9a1b3c3168c45179d28165a785d71f1609cc24e8d951892281435b86b90d9a1b3c3168c450b362802502c59b140936565a78f8b04e612746248a1b0d6e1ae436686cf0c5a31145084c49893a09cc5a78c4902621ae4316873f0e82324619f8575041e100c3334c49969e3e2c139849d1892324454886b70d721b34367862d188a2a32648c5d70b3631562c48a9898931ae435b862d0c6e1b345648c458ed21a125a7c5d7169e175c622859b17dd31162eb8c3ba376311a5b4c3f10cc12b161bd91e50ba209cc24e8ac516d2473c8d94b6998822da461d8c450d3a3ed48e84c4598b216248e94c4197a631a42c48c08941f1fbc6d98a0e987731b4617855f0b6617cc6054b6997ae47545ea4b6198da47c46174b5f8b362a3a5a7cbbb17aa163c5d34b07a2561dc2562c3bd0f3524b621491b48db7059c1c84527826213760ef819488ff18bc348865686f711fc28584ff09d2035c06485d123d247947c5849d098a175c27084dd06f646d41398527236630ec62a87ef158a16645af452783ea0a6c5b48b4f17a62eec5d989e3160e24b42f381df1cc2398c72a8d450a4e1b6c39080431fee0e8c1e84b4f84e62d845b48c55169e2d4c61c8a031832103c618c131185b157c2ba4b4fa3e216645a74b699862312479c8c0c96c3467c5458acf23e22aaa1bdc47f01ae03241bd4b5b860e46ba591c75d15971b5c3c1437b8bae) (ReplayFast.packedGroup 6 0x47b62d48597153147561ef825f07c147465538a7f0a922ad28e7c3910726021c89b51b38b2229228d5c5e3184946760428087072546662c88be6a2ef44dc0198177098129ae5c9817714d545d62cb85ab167d29ae5c98a6b02ea054289bc333066a00ca612cc251b49225689b8894a2e715248178b88a1bb0b4c14950d5846e1992798c2df0f2529ae19683bd0ed629ac1b54e538a221e4a71bc32d0d1e0ef43b58dab871e3e5c3a94da9877a47ea6d2c3ad0f29368e2528a149b2b0ccc321875298d7129486a4c598c6e1b7471b8fb8989317a48b94a2b84e628aa61fc76d04a218f43434c39894a44a261bc5f322e5307e33091f30cd12f2e34586870a1e115a50ac5e71aee433c0b3873f0e761ae43c3827314292f262f9878295ef158457b4bc38da21acc39c8784976f059c5c9c32d077a0e425bcc32d077a0e3a5b3c2ef15852d86107866496b3148404784d0966718f43324ac383be0f4a55bc2a30681029602980a49567179c3c34ab183b2063a555c25b0d112aa63b686490ea52a362f985e717e529ae2ac838e94c30cb4501d20902220e52260c39507220b74149416d940629840b685dd097e142c27f91ed098129862ed816c94ab1d5c3ad8be8947f09cc35c44c1898200c425f80d9052600bc06b8bd088df120423d846f1e4128de3a7838e9407173c0b649fb8c86089c331492f8c8608a433145bf811e1ffa2a1c76d04a20daa1ffc32d07720e3a1bdce53079905b62df92010b7e27ec0b6854317860dec5478bd507fe16fc4978c1517ad24be51f82171f161d5c19d87710e821a8432d8b370a7e46721ffc5bf098229a40b685430b7e13041ff83fd1786280c4978bd49407150c0b685bf098212fc1f884ff1f1646545e590e117ae3ed424886a1166d150e2a185bf13f7365426183fd07fe24be19687670ea51dd63ba8a948a8730542df9201125e16fc2a189fb093a46aa4fdc5bf125e150c0b68bc9178e175c3ab8f8b093a13045bc83f10922466459984cf09023ed2497c16d0b7e27ec497849d14062ed45df8a199e722eaa504c32d072d280e24e8a09140614fc50c8bc123ee3ed250cca0f1e723ed43508b2c940712747c58a030c621ae47e382730d9a28645e08fb523ee1cd4344825b0931286650785e71aee3eb40b38a1587320e4a507cf39175928262d48bae940746545dc858f174927ee0b68bc7139728245db492f9f1612fc26084ff0a160fc449789cb176a2f745df8b7f0bce3d144ebc5611755272e3b19195177212442d28b34925f2f1c5db84910b4a2cca3eecf3915091dd68948a8c8b8b157c26cc55d17cd05b660a85bf0b8a16fc0b6892f093a1dd426c8a0323e227ea3baca1909b3177c902416d82da16fc90284d91f161cbc39b90350a161c64261876507fe1dd412c868a8a8713fc2a1416d82da175c903416d8b7e48040b6477fa2522aca2b8c6dd0eba1e0a19cc2511e6105b649785bf093a05b43ee85710abe0ce45b386311f8e1fbc13985b30fc61dfc0b392030e890ce62af875714d618c419c91cc8ae33e2c24e857116ce3f1c36686dd0ec630aa2b8c757141e18c48e6857106731d142b983391db51f763ee89cb23e22ae24e5c55f0eae166c55886310d721d14139831d13951f76553859b155905b624e8a3714aa05b450a89d682db157c38d837d22ea3f1c3f791cd0596049c2d987e309fa06d40b687dd107646543754a55983e166c61a4a478e7a0cea51bcac3155e1fbc50ac273065a272a4ffc31d071d24be2df9201125d150e2a184be925f06144ff849d0b7e24bc1bd8aab0262298451b876f1b2a130c25f8031005e007c1f8823f028e29542a1853f23aa291c10b8da3081e28545a94a559b2a130c1f883e70ede04c47c585c523aa291c10b8da91b4a368c6d584ef00ca105419f832306421e742bd881d21fd291e52a8585148d17166ca85c4946f127451b8a5f18ae45dc5b08c49173128de0988a371552175c8b6859b14a92aa62eb8aa8946f04c424e8b93146d298662c916d14c12aae24e8aab159e157c55b85b286f716fc1bd92049553166c61c4a2f882215d2515c167072527fe2df920113fe481c1bd8aa90b7e28bc2eb8131093a2d647e386cd0dba45b47c591cf1b2a46cc26183ff18d628ac2cc8a5296b33e2c24e8b671b2a130c1ff912916b21b348e386b296b346cc6358c370b322d625b3cc3d23e2309a517c9ff240e0dec55485bf145e175c61f4a2f826206147c5849d1f8e1b3490584c3006200bc00f83fd028e08fc517872f0a7e474410b8edb067e3694207831d0cda39145b34a2f95fa437410b91b3145d482e24e8fc70d9a14d43974c3f987e16145ff49ff8b7e12744ff86cd0a16130c017818524161ada4ffc5bf1552481c9008185093a1cbc27f8543098600bc4ff920b84e648261968bb293ff06142cd89fea40f16fc9024aa98b7e4814554849d1f8e1b3426c872ea40b365425f49cb93960e52901c31d07292aa62df849d155248065348d9509852aa65548ac30abe16cc2f98a9aa3ff151c39a4a37826228da8fec131082230028fdc7490f2946ae8d58fc68b7f17442df4d7f8c6e1b7433a44338cd2198c2198d7e9f570e647d551f9862a0f728fbcbb70d422cc28fac58f150940d681a8736a0871cbc8218736a3e71d3c7c951eb8eda0d9a8f4c20f0cc5167e2c4859f167d))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7e2cb8b9e9c5f38bc2d0858b16913e4e5ec858b181d3d3e2c58b109477168c2cb8a3a9e63165c5d34e2f9756165459d4ac78d261a745634c3b8eba301260fca5d042e2b2222dc3ef08b52fbe29d854d1d652fae1378eed04d12eee34a8c629773151c24c4b9186ee35c25c5c6af068d2d362088b4c8ceb1b3c33a4b6d94c6085c5684b578bb206725a9c0c90c2d2d362078b2a93af157c4eb4b3f8d221b3c5534b37877e3cc41c74b358b2e2faa598ce33079929ae3239152833b17740ce8a6b0b462cbe2cb8ba09653059c3a185b495070dcc8fc4a6b8b520672515c5e3187506762ee819c942b0e641e746af844a08cc01945b18eda094432384530d1506761968a831bde06745358c5f187a2f1c62b8b29184e285451586af0b622ff2594c17907220e648098bfc950737bc5978b290ba6177c5414b2f8b3a2ca66f78bd50c622efc5358bdd165237bc5358bdd02f22f54196839509823164139855904162f3c4b4876d20392ca65da8a150b622eaa567d02f17f92aee34e8770956b1bdc87087311cbe1cba3dac4ad104a1ed2553cafd0e4e0a744b44aa5857e3d3a547c0f10e420b147de4a898ae60d02543c3170a961cd2541cc47183a295c2698b8e94ff0e6457946db8f8e20542fd45b18ebe404c81785b107321b6a269c4a509a50dc63b3837094f31cec2da4a7582c20d02515c5e71c5e28aa539c3991d5928ae2f387891f761ad41cc8a2a937f44ac3c34973937e16d24b4c6310d691506284860e8a6714cc2a0456d806215b248ec2170675246634a8e0491eb129426748a38e6e098424a47dd87f2117a321c5a70b222cb20cec5d3033908ae2d0858b167d0676535819c840b1da43c9419d8c861dbc102819d0bba2474115477586de0d22321c19d0fba190c3ba8ab512e608aa3bac6431bde1d962ee91bb17a9190e3ee87650eea2a9c3218c1c8eeb1d940ce8775040a25a411547758bba1f743218a870b0a2a5a3b2c5df0eca06743ba820512f608aa3bac5dd033a1f743218a890abe228a3b2c5df033a17743b28775135a26ac5ee8bbb24291dd63ee85dd0eea190c54a47758fba157c3218a83154a3d123b2c19d0bba1d941028775127208aa3bac765040a179c0ce855f04563d1448c47658fba17743218bef159e307a321c3270ee908ae19392070456190c5dc86610eca198a3bfc509097d1dd61bc8cc28ecb05dc819466582ce0e648b3419d8bba164c2ef819c847b0bbc394419d833a1f742ee823d14fe2ddc5c88b8b064e157c3328b8302ce17cc2da423d8bba06742ce85a7165106762ee819d047a0fce5d08595166108f611e85a1169908f62af85a116a62d5c59f85f31e89067626285dd0fba1dd4193866502ee481c11e83f30b4e131459b8b3d11ea12948948b350eca06721f9c5dd098a1f743ba83270cca059c11e921116d908f62ee859d165d08ae09c823d069906760ce83f3069a1d4c320822a8eeb1dd455d8ab5154e129485c877e8eeb29cc53a8a8f094a42e43ba4a758b3229e453a4a73950e16645394a79894a28542cc8a7896db3eec2cc8b6c8fbb0cdc3ee4b2f8b4e2cba71bc5210e5136a686086608fbb37bc3ee4d8b863a362a6d1c3f90d1536561778726983f0cb43b384c1006236525ebc6d70e4d2dee096833c96bf47a479a4aaf8a1212f23eec5d3040b08143ee8aad0bba2a1c2c48a968fbb177410287dd1526177c5408ab90abe2b345578f448fbb177c1028b5f17ae177460f8b7b14f612943ee4c558bc6467a61dc6cd0f21307e2ee8b7b151d2d7e2ef82050bba2f5c5af859b17dd2b3e0b38ace97df29ec6d18a9497af17745e0cc551511228e45188a523a22eee0b38bb9a3f6307c19983352181242637e85390e5d08162ee85df040a24245d7cbb5183a28662c28be6921324242af8c3b14322ebc5c9816722e52ebe50c85dd176e3e4a50cc9091876157c50c8585171212948f88c1294332e3c6268a8d1e8924262ee8bbf17aa2dfc2528a18840b08144844b8183fe1e7c3fd902a96fb080c86e49098b5217745d7858917bd08162ef920d040a166c4844b7b9726059c77085e31b5238da507c4c90e5124261968bef0abe484c2c48b82840b242450782050bba2e4c5bc816704e640bc5458ba6941f242410285dd16f6129450a8a0e96f70cb45eb87570bce1e1c1cc839102ce40bc5d34909840a17744848b810bba2e4c0b3902f16e5248e0f083d29213242c4848b7d0bce15c45bd90d3085e10849028ff8840b17745bb820517822e4c5bc816704e6483a102c5dd17761294492892322522ee48698ff9085e10841079177040a059c4df8548a35716cc8d585b8a407178c2d94acf9f761f8c54184a5159d3e4e5c79203183a15246234665a4123e4c260801d006210e433252159f761f8c5ce84a518d9484e2a4816723f548462af8548a41f2ddc5d78bbb15171294545520d8bba164a720c63d1c813eee2af8fbaa41708dc33446438c8619048bb52098e9e190c2605203983a157c5df51a3810a00848e74d95805a15b46ca459fa26e0e3a2c9c593234616a487d8baa8b27164c2cf92028b272e845df85931661481e0428029098148161139176a4072d542c38bf2a40305441b051fb898227041ca51ab82ce46aa8fbc6370d9e1ad2557c5e515452a968fb8aaf0bca2a928fbc5e90bce2a5a8f9c4a515ed) (ReplayFast.packedGroup 6 0x3dc053438d871a1d4a97bc323024a0cf297ac41121b5427e285909e958f4bd45494abf81f63bb255ecac7157a1a5c55f52f588222a02979c74106754bc61cc8fb8a5df0c2c84452ed8582421a271c4e30cfd1456072927909921452975c02b08bd4ba62649082a5cf281c0988bbea5cb279c09689c4a5c71bfc39852e1841e402296fcf170e5d49d62a58736808f011c93a52dd8eda0daa96dc6450d894b660de9064984b070c0de8c24a5271b3c94990c6a5af191438086c4a5ab1b344b452d381360aea968d10106d54b3e24e835aa59b0f140a852cb8b86183a963c2510e02191496352c986c60d9c0e5920702a14b1e3b48686a58b0ecc40550b58d9a42d2961c21714610d36192834ca5831c0434252bf80a602b209ac053006604d405652b98e0245ba78bc5111e2d19d634c8674a3c70c8419e51918da21ad2737d1e3072904761468393071e1d3c08e91910d91384e3228e6e9a734ae47098d388c670a8c00980070fda1edc3d28f87043e18cc2038656a1930dbc86452bd8dde0d6a95dc08705be403a95cc18d1a714ade602858b179d467e3a4919e8f8b19c416687c4a30b13ec8c252b581be01c2959c70f0e2614443ca52b185be0a62794c3731d6f09441344a798bce29e43c14eaf881a195a6a0cd411d5e19b475b4d418ce219bc7944d399a82061c69c4e138316384a957c98b112e085c45a514980820a8c8a48f86a55b0b9438a511f82ca447a64dc16502b6326a955cf79052133b62d78ceca553340c2d78cfea54f142487852a58b5a05fa951c29f057e0bca950cf791f29154e06280d70aa5205e0ff829d102d1f6e6908d131a321f6c68d415382a6347a94fc2bf05ed28060c480410125273e50081e1139d4a7607d81bf03ed43f602681449be7141c1fb845e946b19bc87e87f510821a923e4c7c90896003c0098fc4946711a46f946ed89fa1bb2518c7710e721962514ca311bde165c51c488389d614b2440c88106e228e2440c32506de220494e8a3491030dbc192888111061db41288367198628cc3508a290b620d1c119905b0d5d4a763498cc314654a6e28484baa53329042ce8a56947b16a42d18a3ca52f070494ac0fb03e14a4e2638724a52309443b6928f8c8a1a1a946c2731c014a2e37986c4a5130ec41f15287846a49fa942c39307c206f48075283842a4022940c36d1f5149fe1b690c89f7f03c42778fbea4fb0c3c1f0522180ba48826a5c2730542352a83ac0f120e91e8e1f580490f453f3e0e08fcea0af017c82b527b898e1c4287fc4ed0afe43fa83dc0ff00ce073c83d527989e60fb4224527789121a9a105c2950522082c361505f8372417a93ac3e908ca15cc20b52738c7e1b12938c6f10e6149be2908620a4db1bc4362526b847e09aa934c58f11d9106681f8418a4cf083c13652658c8a32f2931cdef222f497c4a78591127d37e66fc911719d9498624e86c2a4bf16a449f525d8d8212f292dc217231949660b5902e92f70c7c1c1493f92f624fa92bc74f0e8e0d9a4bdcdef0b2e25ea92ac5cf0c1d494e13982b2a4a30c3c398518f814e0aea51bccbd051a28da892c42b21a538e61628e38a09f06cc8274f8781c6449255bc10f231d128604084a084f709ec7c3430d956e0f4a17ec30d05fa036a927c64708ad49361188ff8a4971da43868792a49319844fd90c0a01f040c8074b378f260b7c59b8393023a05fa1e8c2ef07a134c637e8d309e2f0b6478b5247876e0ed406d524583da0f8283ec63d20f94356198832f0eda442c31e85b1218243548e8524381aa035c38a5011a0220d92920c25706cd468e18186fb0e69424604280870196033484891a2a47f18f491ec76d04a22f2a91dc641084a198291cc1eb1ae1000e0718002887319a43318641087110fe06f843ea46f10d490548fb8b5216ac47d523586c2094c33192338e9e1d1c1b24c3b8eae30ea340c6810ea548c63b6868aa45f17742ec8592a45b1bbc37d8298a2bf016c0a2511d806605dc8e74c07a2be301a5bbc5a916ed446613c82a49d033a046b582a11d9139d688c8cbb223a3232737c6ef0d8939a604280870729352e6a58e75053e39ba6a9cebb1aa639a2910c089244148ae1698294a4530b4c16c86c4a44f0b4c1484dff808637fa912c203052d488e1938348a4430fc4019521f89921a32534c63f0d8a1b243798a690975487618782baa4370b7414c4acd959a28821fec3fd097519ee1b3867b06c548665468be70bd230725a9c0c516a530ee8af8c3aa0770b9438c4edd82163b7481d904ea3f747ec5325217873e0f3a26cc9d709b22ed290ac39f15ad154639b85510e61484e3b691d10ea5483e57785e915cd483614b832b1b5d482618f8f88a2eb16a48ba520786ce481608d8752959b29b413c8acca3f731b413c8b0086571b2437a8290826704cc019432986520cac01951d1865e47428f4c0c701921c622a8c5050aa147461988032a377140c2a84f4f95f61b7457c49c193820a62582cb051e9d467e3a8836287030e7c1c046438b3a190a8bbc1cd06c1044e08981150ea545ce1988362a2cf18fc8d8515384024012895c39f238544a628f872a980f1d64603503384620ae2815c09b056d13862e985df051a18fc36486c50a16138425d4f4f9e9e2c22582c5a316092e7e2d18b9ea03b143424c4f318b463cc2582c5971609)) (q (ReplayFast.packedGroup 6 0x266401092fd1342033c06680870e26269c36781a5834a3b6203cccbf00424bf406780cd010e021403c8fa11f220c5418389a11332233c38989a7112e09e43678ce11db2096c0d2c6711d2501e665f802125fa021c0428def10ae26844cc88f1198a1c6c185889708a2198c3a78395119e09e464a807904b609946604079819e03340418079010e021463e8caf18f6336433684f319c2069438c8cdd0c0211ac07284c9073a0e6c82c4451804237bc65f8cc50616225c4cc92fd1342033c0448087010a094c1308c7d04f2233c50483db207626b46a086dd08a219c46834c958112021c66d825b1929332650483db07323edc4d64cc5819a0304041808720660c6a660ce8b0ce23b0a65fd1e5004131f666c8671199131e60418087197e330463c829d18f9330614f82a1198132d613186629963020c043906698eb3a643388eee8fa71d2c8b540bf853a347201ccd170caa348a010cdef00421f4c4c58039134e1a444cc876d017d00e601087d3131626b4044808718ea1ab470986c70d922664366874d0e9e1a544838cb1196a00e46624cc7a122233a01cc0890106021c04285d7212e151c48d826104b60c2c1328039255e351c2648e7c998b23c4043808512fe078490b8395119d32d60138019062a425c39b897f091e3f9c2bc8cb38b3a24f2658c0cb018232c4478831517224a0484b9140996332044678ca5135931d601087d3135a033c0668087010a268463a8cb11412233c1cf8cb306de0c946fb889704f232d412889990e3232e636e8ecc996b032c0139200996702140438a09119e020c00c8029196608fc13082b69967020c0438cb306160ad2659c087112e4abc13c8e6a99630f2406680cb195b328c1e34caba2c21294981893c98eb268401087d3135a033c0668019010e00a404288f11f220c5483188cf112e09e463a92af047e3ca44cc87190dba39ca63ac08511e23e444679063112e09e4010898b172249fc94082571ef6477c48d8c7513324b543444b3984ae354a3e9c3db1bde233c3b580cf019a032c06087d313320944918874f1672327e7f483669673020c043826504c60dbc15a88b5255e40223e9c3db0106021c4c588cf0d22269c7f889a116721f4c64cc98b0d22269c34a890718ea246c29f92d50e5d31d664a930518e9325604480871da619c47484c75898a262c0158019010e24f421d84111d9e19c47464b398106021c12e825b04ae0ad444b82791aa50f6e043808507b500860438085193e00841edc3bd1411008664f83db0042021c64a86710cda37bc4c588cf0d2a1a4448389a71fe2268463a8cab167218046644b398106021c3e9c2791672225a300c77d0112021c66d8cd719c213cc1ae878f1932337c08681b10b0216bc30087d320bd31d60448083010e02146578c75197209e49848897196a4bbc265891a99570dfc4b44c9f87b6325465180210cda327c3488def135a269c655837325e247e2655c9ad119e23c4652c39f1f71328e04380851d0d327e6f7898a992b37bc4cc4c738112021c364445199921ac466840bf84a2033c06680be87b70f6c0108def0afe254a1edc3db019e032c228908507b633ca228c4510196009c0a84451804232940448ca307da021464a84f90b5e020c639866b08a212bc25584c5099642e49838c9e88a313e44148ff30af61142643c08719a932163b6868a87b70f6c642468b84a21a2c3a78362990b1da406780cd01960304128868b0e9e31fe7f4836a87b732dc1ed8f5b134202240438cd519d631fc3588cf098ff0f6c0448ceb010a32cc7ad898b0f1e1bdc4d3869f120e31fc676896c9903021c0428dda87b70dd41ed481d9122267413c88c687b732dc010898b134218c464086cd0dee269c34f86b3196e2684640878f0dee241c63f896d0cd6020c27983ed0896207441087b71f920f6c7fd84a5190e16bc6428ccf04aa09646628f8719c9321e0418085195a31d412a825919563e1c65843db810e02141ed8cae9903020c043868904aa096415a88971902321c3588cbf98f632fc1518cd2990f321c67382a3198d32060448083010e32046a58cda996f1da432292c087b743844d38769019e03040448e0b134231fc4b683db0baa176c4bf8555123614842528d0887b7032c0608083004e00640428cb70bae177c4bf887702d6233c6d28e6911e207d419381df07b6051c6454cb7927a262c044802b0032246c21d8411094a33e263fc0cf018200ac00c85cd0b9e17442aa843b092900860448087010a33fc66c8cb718fe42e44c58e0b004226843588ce91a0e1e3c954896d0b9e1744980893c99e7033c06586168043021465b808719b20084015801919e6473c1bf88cea603246c9839300a61717344b68d03894a175c48d4ce9810e33640448cff0d62341c4c580cf019a340c71485d71772246c9838907081a33da63fcce91bde020c63f808919fe262c34a8691120e269c5dc8d031fe226849848cf7092a132c29f891aa6134c1c29f8498a60f00ac00c891b08764c1625293038b9e25b2681c9ad019e032c4bf86151a054c062088cf69a07340c2f4895299d326641ba8ce8a45b0944185826b00960ad439b873101fe48b400e8076855f0abc16b8395038e036a97fc63f005e0a3419a8cbd0a320e54285817d09754bf604380890a31472621a91c8a5f70a348a792f98572) (q (ReplayFast.packedGroup 6 0x9c00c8085030a07640f88c7b1342037c4d686130bce351470b818b02d631d46cb4c7b9bde00844bf81d9019603040c281f10106021c0428c7b1c22321c64088cf04f23f6c44b4c87830a009c00c8085116a04fc0948d8098f725fc0ec80cb018206140f88c7b0b5a033c01380190b5e05ac4678c81116a04fc094860f1b2d31ee0c280890106009c00c80851c2a05ac8538c75919e320409f49a7861608fa345c089010610a427340df9bde4bf47f8898b134e1a444cc87010d1501e6150829f1b39008601080cf00563db4010807901be31d444b8c7b190e3254015801907b6424264ac5d71236021c70989a1119e09e42e6896d094a215c46788f1019a032c0448087135a0f1c1cf8eca990f00ac18a87350a8e1faa63dc0df00f21bdc2eb891b010e384c4d089ad12a617348f9896c98eb037c2eb891b010e01e470989a10042418c42b8c750b9a26b4478802b003225b42528cc7073e31ea63ac0df15d70c2c3984857819e00ac37b872f0a8e115a06fc0df112e3fbc42b40df810e215c70488cf00f2008406780cd0196030406f839915d631d44d0868b0d063fa45784c75935a176443b89a7019e033404180270032021c04286ad04f21b4438a8e251ab205ac0c5896d1b6a173c0a04aeb8bb221dc0438e09119e0224042916f0b9a1c044b689a102d609e49858e2281bf215c2ec8877010e38244678079010a037c8b785cd07661c044b689a102d6388206fc079135a037c4d0868b0d9a42344a940df934e037c4d64857819a032c42b8cad10ae0e6403c8e0b134223c44d380cd0182022404383db119e2bac63a85cd12da01e42eb891b12a6158463d90df18ff178c7a24c7b8d9a31ec7e3898a98f708e46434aeb8b9a25b403c8e0b1a06268242bc0791c1623c43b68087010a282446788570b9a1e544b685e315d531d644b831b05de09e475e4aeb95d63b842ea893c95d705ac2ec887690af26844d389ad073e037e6f8875f12a501e601080cf25d5008603c8371004201e41b780df133223c4943898b0d22269c8fc8399076626b46ec86cd1f71008603c836f064a37dc06f8c81019a032c044808707920dc44678999112e00841e3885713161a4434a89a7120e426c4d0827919320d1c10782532112246c655917c90af01e41bcc36f064a330a010c07906de0c946fb80df06e2225c4cc8c81119e033c066808710ae0de44d6839f00424bf44d0871904f232e2010c0df13320084037898b0d221a544d38bb9120d0de603c836f064a033c06680cb01821dac1bc485780f20f241b8897f1902233c192836f019e032c060802703ee07844a9815106ca1dac4d6861515d51b2e0448087010a391c1bf8e1486f33fa41b240df80f2037c1bc8f6081bf01e4010806f01bd1a2e04480870d95037e64088cf06de0c941288df7246209bc13688970c8a0b9c1079119134101e6010806f019e03346f7807911e20dcc06f88570eda094464a868b0d120c541d9828290af00846f780df00f223c41b9806f019e033400c802910ae0c54138823f25fa376438c83b323f1215e6f7899901be225c043807911e2382446789a70d22262c97e89a104ef18dc367827584f21ad206fc0211bde01e4478837300de020c1839063235e09bc4d3898b04a21a444cc40799bde22d4041808701be01e4651830b18f6233a03cc0df079237bc45a802b003201e43b682510d12442437b92af2012331a03cc0211bde225c06f871b010e266463f865125fa09d442b89a105ce31d4467827900f20a9c396827708e6121476a4c7f9bde037c0448019010e00a4042898b255e08fc63f89a11fe226b436386cd194a233c9788a0898ff37bc44b808718ea233c13c8e6d0cda25a263ac087010a332242bcdef112e194497e89a104ea0b9c12c885704f2328c467485781be1c6c0108087054e09dc2398ec284ef00dc35592b510821eca13acdef13324bf44d0863701be215c46782790e621b3435a40df879200846f7805f00de033c06680c10112020c0438085134e31fc44b831b05de32544cc869113164bf44d087130d9e3bdc7778ec11c5a358463a84f307da09e413a827701be00dc8a588cf1bea0d745044c95803200a43b68251221249aa63fcdef134e0f2464a898b0d222664128876d0fa6033c06680cb018232bc1cc8c7e995f37bc6518c87119d32566628cb0990f22d40418087079a40241738c7d841e0ad263dd2e1056931e60418087056d2ce671486c692c70dd46c84601a09a360a228cd3d1c1e062c6c640219bde008212ac8bd04f2258a0d2c279117a129445c4079834a19bc3368e8e8043008403c8cb1197e4bf404389a11332225c12a8ca3119e09e463e84510e6e33041318f490cd1095630088f1004201e46588897197e266497e89a1019e0334041808704aa1c4c4d386cf05de3b046b08ce70542095c73c4255804201e4658889725fa268465f8857119e09e459c8c7904aa321a59cc083010e097459c4857819e021c0428a0907b640ec3984601804201e4658889725fa268404380851f220dcc467827919aa008403c8cb1112e4bf44d080851f22233c13c8cbf1332033c0668083010e180412b88570e26269c3678ec11ab20a8c73948578cd23d2439b4601804201e4658889725fa26840428f91119e09e41b98cbf019e03342288dd90e320ecc1ee4451997e) (ReplayFast.packedGroup 6 0x10c443285df0042218c365886b14511b2e0418085034e26b409d85d910da020c04281a7190204ec43c84a50106176404281a70276168c49281e10d960f3a431c86b10c521e62d188ba90d30694218808310ca176404281a70276320443488bb0b3a22fa434c1a50862020c43282390bb202140d3813b10d222242ce888490d30694218808310ca177c2ec8085034e04ec4d6802110da21a4438c90b0b3a243a436c9210b362562434c2790862022404384a5010606944328085034e1ae43168663068a3b12432c4311fc6069606f8021034a2194433c5cf0b46227a432c1a5135a184e1b78fa8869b10c464089ad0b9e22ec09581d706de364212ac8e511b6234c34588b6834b10c41a681a50c26219412a886b1902218c5c888e511b6234c46f900b116d218e5c8887e84ab10c41a681a50c2621946408089010a21ac43182551102223c443887910f9095612a8087010a243445c886702d6075c708425581060214047825510d223140eb816b1a650956041808704aa075c69f4869811e022404184a503ae350a431c86910ba21b443188712016216243cc16b03ae129470a468b84f21a2a435c083010e3f6a432cc8100420224043909b1c261b1c44886cd0eae2e4442fc7850042217c34988c1073e237a42fc8c3073e238a309c1a5069a037c2188021004e0064043813f114e14fc3498e13115106961a680df0862009c00c92fd034a04fc29f41a5834a4bf41a684310112021c64082390c26219442e886310e2216413c84a51c8e175443581e10d721adc42f873f0d9a433c8b7887890cb32042188089010a2194440888f10fa12940b58e1503b222962ea888890cb3204218808901062194433808f114a23142528d4303b2175445f48a58862020c042816b04f234cc0ec85d51255219e45c8279122521966408087010a1a2c45c816b1c2207642ea890e8d1702240418087010a023c6aa8d37094a05ac46246139902020c0438869121a221c04782551a7e07642ea8958834b4bf41a680df0862009c00c81410a7e320411c81a510d2221c12a8d84834b10c406f834d0032009c0a0853f1902022404381a510ba218c4388859094a09e41b78ec4834b32042188083010a361430981a51262244c462888f0256023c0b58d12834b32040d284a5110114fe450885b113a22ac2528612869b0d342eb80df114a00842ed859b113d0d362eb80210112020c01380190a7e139c2ed840302822194214868b0042021c34989011c2623dc76d820f0699219647d80208a7f00842eb853f11f5037e43380df10ca00640138337030a04fc218891f0c2524ae010808712ea4bf4709896f0d2625c248fc5cf0042176c2d485970baa256448f84a5121d247e0108087123e251434989751c2625c248fd2fd0baa25d2309c0890106021485386131c2a063469d4867866e10c40108fe30b2e219a432c3370032009c0a288650862020c04281a7207a0084345833d063e473465188ba9203168c49548918042266c349898c90cb008421883370032009c0a292fd010602140d3903d11ee22442d1886491ef168c49848918c26361497e80cf019a020c04286b119220cf43a1831f0682083c7fc86690e32100c2ba83db1175184e0448083010a429c6c440df8042184c06f468b8b46249a309c0210d161a7483785d511f610ac06780c10056176c2aa90d308be1242218c61308621a2e4a5802088632244010869d0d461a5c837868b120218f433084310b4623da345c0cb01821a2c29e911091330084456869d0d461a5c453889b188a22a2448c6131122247c0e880210112020c01380191282321c45688a1113a1a7434b88a711524bf431e88ab2362129443d889903d604fc42d85d5011e40f4693489991320bbc64c4c879282032c0608c872151245601089650d3a2572488c021122a1a74488494b8b2e252a643c94103d6321c65288910baa40f2652c019004e22444a081eb027e247c97e8089010e02141b98d871b6236fc65283d9072636ec1bf88bd117212944624ca58106347c0448dbf010e36c497e8db719620a7c4478887094a28a2643c019004e22444a081eb027e184c48f8089010602146438965122a21cc09483731b0e36fc68f816b0b5e132463a8dc31b8246741d68f4c990f25040f5891f03a2008434e886d12ba04a419e8faf063a39a44604941804216a42cb89408c27224401080cb0182321c0fb81f1194a184c2d488a4994b418c734819d0e9e31ca309c61305ce032c0608c8703ee418c0108083010e0dcc2d488bf11124024107829d1aa5184e06580c1190e07dc831891f019e02240418087010a0c541b991f90766184c75d8ee31c4e3b946ad85af110e22f4150900899330f4c44c4c958106021c15c49a7803200a44d34c8781960304854831500322244643802920c608fc060909700ee0dcc1384c87990e325418a92fd019e033401590970e6248fc38c4c958c4a4362643c0cb018242a2448c0cb018222447424c7b8abe28ba63ac02111821a7446349938d261a744c9489198ea4a02445c02111221a744454c75819603040138019034244fc0f8491f819603042e985cd03e1037e2cb85a3123d00860108def12fe037c4b685cf196526b62e780270032174c0a040df9bde008406f887712fe16742ee893c81bf16b46f7802112fe033c06580c10106)))) (q (q (ReplayFast.packedGroup 6 0x22b2008c0210ce219bc69290811a5d00361bf8172801706dc030800b1fea3f7c8018011210d002e005800d02991f3e84387cf21d922f639091e69177046490248b99a4e37cc692447388e634b245bc4ef20a51bae6948e9701fe1baa456c6a51a2d22ae03380fd01b522a60d682c31089229e03f82c91fe922967e6824691430b041638d1d20d2346a44fc3f71e8d226e1fa8e4a86b3347c1ac8d109133045c0a8484188d634b2225c44b104319c469640b181d601c2007c02101f611a403384ed00ca2104007801307da349c05888210a1622643388d1905c6036c0d481c3038234ac690861b1eae224244cc0fb08d2019c276844f0afe15ec6888d2b037e44047f48f170f7a344c1718d1d1a4206cc68c80f1220d210642080b19a5e02c4448484181f611a4276882108961124338857f0af634646888d2b05c606fc2888fe89043008407d846900ce13b44108ff31f9220cc44c88471a3a210442148999fe620cc23484ed0a2234ac30d884311233474423c2651a3d210e07887230a5d210630d8d2b0386036c15e82df05c6346c68c82010ce2421a17ac29d05e920e61ac8d1e8eef0d4c68f46e780c61f2c7e2882d002612ba372c07f227117be057866f1ff61fd440986e50d5a1ac469385ef1f151b961cc871f0cde008416087f90dca13ec27884fd1a4a34a4695806d0dce080468d82dd07ae41ec375cd1502ca31c2373c71f0cde0b0484387f510823eb435442958e3e19bc16086eb00fe01f40068d1b1a263b44843838b05ba0a6c3fa829510261ab437346eb8582018c7e2901b1f7a07ec100883b0536346c37387771f2a1ab41c384c08bdf06a405d85ef0a26135c74b8d15035606bc37544d78a0e01b438f866f0582396468d82011ff63b443fa8fd5053a204c3d58d170dce1ab45ed84d71a460da463886a584c6347a2f7c0bb1a5202c469286a5107217bc6904839837606cc375cd2b0b8e344a352c3f70a0e1c7c7a984c3098a1ab429687f9107620d22f7c5ef1a2606d42dd8d2a8bdf171c69581b91a2217ae1aa8d1e8163226471c866d08d60b1439080f109da01942f5844b10423fcc41c883b10661a9435480b10dd614bc40785ef1fe917ae39082c501e219b423584ed00ca003c2f5844f10423fcc41c883b10663fd435486eb0a5e17be1d185ef1f5917ae0078721058a03c4336846b09da01944218833108e3fd429786eb0bd61d7c1d187869087004c0038721058a03c444c82f5053619b423584ed0f5e400c41f8071210e1aa46388d1904ae345c14e8d1b0ab21ab40588843105e224244cc66d08d60b1439080f109da201440088091fe6210c41b8e3b089e02c437590750a5e0f9c1f685e90d5a13146938aaf1a5522462c7852e911f3284692488d81b634c486685030e65222e1a38fa900b20502442c5a31395220e69c90729103477458e487f997605746f3487b82ba058c0b28d7a90f32c244e8813114e121ce51e929890e321c44d8812d135d21c6094812b143d21be7588dce90db21b46eb84cb1a5121b626684c71a4d21a61f48e3a90cf456c628486589da187c234852e90c71814866486180ba10ea42fc05b028d2176263888290b7269c15c4857a04e14b240ec6ef251d1a16096812b138d14fe37a873089a737ac21b448982623002218c63720890d3631e86f70ed2215c34242558912198211cc25104dd0696047827919e9037e00c8029047e269c63c40218042020c042843101be069426992fd04aa0d3411c88a1115a22ac4d68697034e22a442d863d1b0a46c413c887a8473095426981a5004208e44d6886112ca1a5c7fc895e8473134c11c834d06fa4bf40d28431103a00821a6c2550a7e320445e89ad0ba64a0442e834d116d14fe12a80df0042219c45042558862009c00c85ad04aa14fc7f1813e84ab095426981a500423204463869720fa230a12ac5ad04aa217c29fc431010602140d384d325fa069406f88990a7d217e218825506fa134c97e81a5004208e440ec81d0d2e41f40418085034e21bc4c78d8f111909560d280df0042095442f88ad10e604ec2ec89350b3625da42fc25509a6037c010802700321a8c34b885f028a21847fc890090c308d4269485f90be22a4892889a90bf04ec430886f046a1b2e2158b3284ab048c1be84d3004e00640c2816b027e05047d785db0b5a4bf443581d90d964a1c12a46cb84722292269c1a50042033c06680cb01821b2c4318c8118ea219448a88690d3a134c439816b10be048c43588e906ee0c943b68251193d21ae0eb818e90bf0694432891510c6320463a802110d21a74269887302d610c41b78fca89a7069443480210d3a219448a88630d9610c40418085034e382c435813b0bbe2674445885f09a62442434d06f004121960d280210b9e168c42f4863834a037c01088ad0d3a229a40ec083010a069c439881d1b09217e01089350d3a249a365c0210d96261c34b89828d97264c01041a5834a10c404188650bb21b2c4958085034e04ec42f92fd10c5217e0d28431010621942ec86cb1256320404281a702762e4442f88638b3a24c242fc0210112021c84d8e130d8e2244366875710bd1b2e0d28431010621942ef85d9190202140d3813b135a008443488790d962e4443188db11a6235c26988de90c721c443682790112021c252900b1c8e07844b746cb834a) (ReplayFast.packedGroup 6 0x212441586ed1f1e054e35680b91a3502ce0758d290a0634ac27f8d270b5e02cc7ec881502de17f40c2861903ba3dfc68a40bd9a5e054c08b8d1300fa02d40d988391a32018c120901b1076091c69580bd057b19bc69640bd8f0202d437686ad0179091e120802f103e349441c8d190ce6045c689807d016a06cc3d0424189f613dc45c41538eda054a05ec1171a2606cc1cc88391a32018c08c80b5005a02f20a9c66b1a5e045c68981b3073220e468c80630236046405a802d0ea6191405ec0b91a3608041bf80bd050a1ac469386e5005e008c013800509d213c427d84bd1a52349429987ea817b01f405a81070ffa3ffc7ec903702e613ec27b85ad1a4a3e2c69340b987220a6205ac0b509ae34741618776816f19f434040b59a320b3469082c11a3a001401382bd016a22ac63880231e3a059468a40b59a320b1c68d82c11a3a0b3469082cf1a5e0af40168005016a02dc7e783c705320cc468a83d50d7e481c1af81531a2102de1678d2f0a16349c2878d2507da14446958023048e34a41638d1b059a348405e810706fa0e2c68990ef0fb23fcc420844a816b0b3c697850b1a4e143c69283ed0a2234ac01182471a520b1c68d82c11a3a0b3469080bd017202dc05a82bd020e00b43be870705260a64156837d0716345c68981fd0b5e43bc3ec87df0f3e20f401d85fd18e218741204247859e34bc0028505114104263c686bf0ea502fe3c887470d8500e60028150801706bc45b40058bde31c40058461000a02fc692400b807234a400584ef1a56073468881c3001f056c68a400b801e34540058d210396056c68840bf81ae0314084400b807234a407580bf0015042622b801f00ed002e0848d19007234a4075800b03520b343d0400b807234a407581091a3201f405a8d13038a071c0e48d111a4234ac2be800a801f00e469480eb017e042468c81a9001e06f40e08c711a26348403e82cd0f8103ae07580ef0fa109060a68d14817f19ac0028d25007234a42f78c71029a3454120848b1a5a348c30f80bf000a34946f980391a52042468c806303520354693886d07d614ac4198831105e40fc413884524f612b416382c11a2e1ab468d8d1d04060ab41494241800a349406b845c817f02043fc40058212346405f8d110396348416680391a5206fc68a80ef048231c423684ed000a19cc69780391a5202fc68881bf1a2a03bc27681c51a2601f40d481091a32018c0e58d21059a211441781cd1a5618741208c7108da14ac26288b70e361f1c40a80d701aa19ac38b877d0bfa16b42d78d2720ae43c401e8d228483042468c8063007234a405f8d11037e345407784ed038a344c03e81a9039634841668ff52006091c12042f788c636e2123c0391a5213b405f8d11038a344c03e81a90212346403181bf1a2a03bc0e58d21059a1f1c40a8ff51fe6073469580d701aa118445b871b0af617fc2278f1f0efa19ac38b8d2e8483042468c80c51dda090205fc0391a5213b40848d190afe056c68a800f037a07046388d131a4203ac7c64039807234742f7884718e100e669685ef18e2053468a81091a3206a416080ed00721184246848f1a4a348c33883e90f92091c27c87f51a56208c0e6844d0afe344201cc0d7018a00e42ab85d70aa500e62f78c71029a345407681091a320b0469680630352031438d86a51a2e02fc0fe8f4900ee00e4334801f11fa0bdc40288012006211484382470cd63d2c69242f79a2a03b40848d190582412c17b8d2103ae071c0d389d2817f1c6c2f78c711e9234b401c81091a32345c0fe85ef18e2053468a80ed058234b40628d23017e01242338d1b1a4a01dc00e801f1e9619ac84387ed20061e94402821f20960a6c69083bb1f2909061208d1690073de414c4247817a042468c8671048d1fe66f98d268213042468a814d037e0d667558c70821304240ac83588fb703b407487d19a2a05346384485858a12123bbc7771a4117be7558165037e3452084c10918e1135e12c8d1e890b1c7c17b401180da008406d8e59057a0b8416b8d1b1a32347403f82010022421c07491070fea17bc40984850ff234a435884d71a4d1f3e07590568f8b1a0c1d3c50f08bd0bd60808f0c836f13ac1f584ac829b003c084c25d1a3d00d6391885c801f053468c8d2d004203ec03381b71a4611ec0078d290a0a00d469283e90212346c86b82df1a420f5c69584f90f89042668c8d2d006a3494338814d001e34a40db8d2308f6008407d8067021203541728d2105ea3fec68887f5104645942bd91011a56344c85f83c910190bd683687f5104615fc8b24035801e34a424680348213346410082c704e6141480783d71e1a0e9a007c1b7029a3464696802101f6019c0078d250a1e042468d82c704020bd406d8f0d03860e9e0e081bd1a2234ac6908d130fb615f43e790510d5a19ac3be871885eb053468c8d2d05b2347407887230d4a02fe10082c71a46345c01c8049053a0bd4401821e806b34640a681091a36080469681b701f63bb403b8d170072007c01a90f50cd63fec3f687a51a3e087c13280be829b05340dbc0511a5a03ec03b8f49091634a40078d24829b34b468c8d2f1a4606dc23d86a5029906de696871f1121053668b80391469042628780fb00ce021c86b82df1a42036c78682cd038606f46888d2b02120e9c3e88fc9191e)) (q (ReplayFast.packedGroup 6 0x205e03f9006867f0c7c19f48159c8637b40ac8cca902718bc856480587660db23cdc79b0f291ff61d6879b1b491fe6290872a8feb37bc52447eba5e619623edc62d0e72425436244fb80ca13ea3ebc39f20251f4618283e08f930c4c1f242838eda0a0a3e0c59711f11eee3a78331065e36a23d3c7690c0a1c2c3c847a1885219a23cdc3df07ba3c5c3c9477787f2115a37ac01d005a0502376c0c71de91bae07a80aa8dcf1bc48b746e58ed21e5235ec4ff09751a9627a8e8283eb030406581f48d430a3497f84e117651a06847903b071d19f6088817e8ce703d42ffc053014d17f636482b90a1643ca2f7d219189900e601c912d0bde1a8434d8c4e8bdf44b462d8651225a2eea27dc86909f61e9a2f5c1cf1f65155e14682b88aa714843924541845e1e6a299c6f10f25135e18192e2898749244fd8d6f2182482a25ac30f0e6d12be37a8d5c891f49fc02c9280890b075c1e74479861209aa239cefb1d920dfc718444f8eb6113c5ef4463845a43221b6c32524fe0db480b83dc88bb04a419e444f8baa2e7a226c607078a1e52225c75325ba046c0a84443805e007c09f43d587aa04ac09689c287ab27940948a9086d3298c52b852114710b6e87d82db0b4616a45d043598112142478a40bd817a357c6a6829d1aad0b8e50d812915a10b6e87d8bf321f616745d542d5837a4a52169c1c90a810b3e1678d7d02c63272167c15d02ae323215ec30f07b90a5603d82bf053e3ef2142c6910e49093e16386e4848f447c43f4241851e43048524201851a1b220b9c4b50d91054e90c8782829b0b9478d4119828639d2075c4ef01ca13242d7816f0fbe3f6441687bb0956001c04940bd817a3afc1508e76817b0a8c14f8e7081770b64396831a817303bc86240b38ba23e2a01ccee91dd645645b7400f8e1e1c5c28586c8801b00f423c80b0800b00e40068005001e02ca05ac63f0ccd02ce0a88d10807331c4755800d007102be36092b080231b04261400d801a34441ac800f829a003a006c02f015e34bc05c82cf001a02bc69782e31a320b7c68d8201016a00444109086802300340578d2f05c6346403181171a260b9469082df1a360dfc10082d91a3a1f6c00880d900fa02d4083802f0fda400c7ff87d71fea0a140b984f30d5a02ca05cc00d015e34bc1718d1905be346c10082d91a3a1f6c1728d2101b2045c689811b023202d433584431a4a0f5481c9086815f00340578d1d05a60b5468d8d1901721fb405d866b1ff502ee05c87ed001a02bc68e82d51a320b4c68d8201111e003406c802f08bd02e608b8d13001a02bc68e82d71a420b4c68d837f05aa3464100801101b202d4083802f1ffe1f5c14281730d5a1ac4059c5ad0986349a057c0b31a4a02bc68c800d01b200bc127845e816702bc68c80b318e2017c08b8d13001a0b8469082db1a361f6c00880c700fa02d4083800509f6406c7e98807030a02e41e483cb03de345205cc7db090a34b2059c1171a2600340578d1905c2348416d8d1b06fe34840a68d1507961f6c40b82571a2d02be3ed8011022e344c03e80af1a5613f40598c71057a1f6c88988ac815f02d405784f109f613dc1208d291a4a349c3359277113e348c6388d2d114a0da2057c0630fb6004408b8d1300fa02d480d8807015e34840598c71029a3454825871f1a5902ce00881171a2601f405a800d01b200bc0598d250ce61e82059c45f08ae19ac23087c0815f1f6c14a8d2c8023003406c80c7022e344c05a8023004e02bc05d81b5035606cc6958d151a421ef40a682e11a5e31c468c80111a4a11cc8c24011800a0044696400d801a17ac690400d9072346403181171a2601f408c80b5020e00b41cc81b3016602f41238fd9001a13a428785110a161f2c6928d2b1a4e20b42d790ef07da0dfc0a984ae801b091c7ec80b3017a045c68981b3073220e468c807d0236046405a802d000a003433584431a4a0f5468d80b901d61ab43608d2b1a4e13e42d786e687ab06cc05a8107005e08041bf86e51ff605cc27987ed0b5a349c7ff84c30d5a0a12075c0b90d7e1c043a99085089d00360138023000a036c1238fd9016602f408b8d1303660e6441c8d1902360464083802f005a03ac22683d51a4e112c05c8f711a3616b400643d5805e02cc22683a71a4a02f408b8d1300fa02d40d988391a32018c08c811b004e008c00280db01d61f2c416824720920e6401683ed07aa02e438c8d1b0efa413a1eac063000a1ab425785ad089e1d4c35f83d4889f1e2c30b444d816602f408b8d1300fa02d40d988391a32018c01781190236009c011800501b603ac3e5882d048e3f641cc8107005a34ac2268d270b5e43bc1bf8d1b01721ab425783ed059d1136689844b0986174425e444b80c61ab436083d5a2a6346a075c0eb1a5613e4167c3a71a4903ae00283a71a4a13b469480eb09e6349a075c0eb0a8a153455786f10c29091e05980bd022e344c0d988391a32018c03e811b023202d43e3824709da13ac6928d27088637ca123c0b3022e344c0d9807d016a20e468c8063017a1f1c0138023000a13a437580da81d71c4c38b86bd0f161d4a05ec023004e001406e80eb01b6141469440b3822e344c0d983991072346408c80b5020e008c013802d000a34bc05e80dd01d6036c69485010a0613fc6928d2b1a4e19cc3c085af0166) (q (ReplayFast.packedGroup 6 0x235665b8f531091170e3a483fd0b8642c2468c7692265232e208847e917702b485e8055016922c659d8b4d16b91f063a985f5802e17d233ac70124c918ce00b8b8a850b192c94d427f8c662792099c70121bd034e1c581808123010415081ff0122409413f406b9c7a247a034c017027204ca033c8bb02a1009631b8674802f005c142802500d2019c0698247059e0f6470d40238d3a4b0a00bc01700461f0409f802506e60a14012806b00d2446c1ec83608f830094035806915e20ddc14283d911c1148e1f48416850b01ac03380d304dd0a0e1b9826e81a70dcc01240d18a463f42061c20f192501b62d684ba804b0094036806701a6030c24c87c08187034c036806b01860a1406887690d121b3428982830b2e23cc39242838b2e2522069c0c3050a0344871894f0b22162c49f85d512710346035806d0d12034c0688282912b08d464940c3850a030c012806d00ce23fc4c884970932144c44a89290b16251a44ac403004a23fc2158981112a37bc4cb489580d6019c76f869d041e4454395428581860a14012911711da1f045724285804a42e44b888fe8187030c1ba88d48187239c481802511a20344061806900ce24144c482851266078449f88ed0636225464d428580ce01b401289050932144c335806b128609ac107822d11620a144b889a4850b0a1480489ab221a232a4a1c2e7061626944a1872a92672624317806711a201ac4998a0b04d524ce4c4806700da009448284970806083c32d48e7920601b40338933092e10ac6f788e7129d25c647692629267240c6f78ae492071d648ca893318e2240a499c93311da497a499c0250f81240e012806d00ce240c4c284970856168c49949438d3a1a444cb48f38d3a442c4a148ed80da019c5dc48e78b1624e246ac8d500d22386033824691ab01a40358361073207441e788d1a4c6234446a897111cd2376367872491b310ac85248d591aa23cc46c90e311d9236663a88e111aa23cc3b488dd11b231de3ad877091bb01b4035869d2212237263ac75918e31a5c3b848d591aa31d447648d598e22364468806d00ce162446a8c770d3a125c21588dc98ef23643af877098eb31c446c871b0efa234406980d100da019c85c88e10e2e31d4348849711ba10ac2c588d498eb1b5c03680691e5a15fc7064c7191b2239c63888d112e3151c033897098e324fc6f79268924f0a3c1ca47fd875a46743fe460185ba249a228c4510c01313e04291c088a311440c681871a6930ee0c48002980f023c0024bdf87de122c064845697a715844564bbb8ea6170e2e1850907f92ece0658c81078d2ec627584c90a56409c04a456b882213522b4c7530ad615a401947218f26185a297c4f10e4214ba5d0c10107b20c6a42fd16310be199a5cfc76b050e2dde9598e66966f08042858cbc965b15343994ab59e76312c607858517b12abe14682b69553142c92e403581e211dc01a4a9f810e45fa3e1c07d0f852a5626386b29523014421d4a8f94c629948e18a5c8fef0a7c3fb48bd89e222f203cc079000928f66338c6f0d22317a51aca5d14c61a4452d4a298ce2091250fc7931e2e1e5203fc07f057e3fd2319d1750b222d5210ec63304392806487906b24f125de4bb892f218127a6146927293cb45d45a485a717e5274e3a5874f0d0d272e9708ff8938f032406b81ee9387142c87849b18ed6180c3ca49af8786492a4d6c75d1565269e1cc8fa2933b022c63e499b8fc63f5c0c949939f0e3f947ee498f893a21224b2c0e512c925864b082b4931b08c44c3c30b0cd21cdc27182ba9307056c644497792ee1982342c68513d204a454a49779ade08ec3344975925e36a24b8c06d093223424b7c223045e00ca4b2c4c909d63fda4afd2e5025604a4549494b863e2dea4a2c5a316ed15c66218c470ae231324a0cc4b234a286a49ac187242d24c60ef921692570e7c4bd49278e961d444014925a43230d2490d19d1f39227e081889e923f0b04728486581de219248ac0e32545244e0708a00922313c483a48f791ee3eca001c1b30005243e2798c7685ef13b417b40bb820a02ea486c3732589242e01b92b48eaf0b5c7e746738efa30ea0e2c76f0ead067e0cf8672830707140c144e381f2138a480c3bf166d23f6198920691f713c454748f983663b7247bcca9156923a62d4919891cb006c82d47578eae301a471c6431c5d237e1978aa885a7171c16948d781c644d2469c2df0d822042463c74922d123160dd878120a91be629c86f908aa460a238c8c508e211a42328cfa918b231423e84751a012316790848319ed1b6617586d90e4d230e1b9879a91831b5c3924319863249d241dd251107612d245fc609219922e624d8e5b093122ae45591b68e2709341288712916f1dac5c9832d077a2ec2456c16b0b6922ae2cb8a9e914b094457848a1873e2bca44fc5050299224634a862f1d5d223e1cc8d0a90ff04ac8724869860e2f4a3d2c131031d1e7610b8e048c6718cc63186dd18d118ce36886d718c108766338c6f0d9e31b2031c1fd00c60a8c020807b0fda18cc3db87a50f3a426497b821c90bb023c15548498e020d6a423c76b06c64b341b348418c8a192414c483b8a0a47e46b88103029920e631f922f105710a433048218b462eb2142c6d70509190e2d585970b462cb21f9d2df0e6d08ae321822b07e5) (ReplayFast.packedGroup 6 0x337e1b98cdd860e3ff266dc32d18b1331e0108bfb9ff2231e4fd82370065112e31e876d22121a1c22a844a8f77031c06c855488971db492192ad089510d631e843516191be67978f9f0aa9053e18d83790636331c66c9097062e151c80f802109861eec81a86f917f6175466d8c93095e097c129814f118e0d840e38cd70241336e82180d70a2217640f7862a99af17640a146f9862e130c3b68ff90df2094412f8cd701b5336632185d5198d335e0a7836697f700841b98315150737645418bfb0e6d331e66a85dd19aa45d418d80210986006c4fd85650856335c7a88cc70af1335e66a9175063600843dd84c3005e449421586692142098c330866921421d1c9204cd58ede0b6a669c3a70e5d2eb63ad8bac99a3122c12b9108939f075c4e74cc7821e04fc02c8cc6999f398415b4cc989c61cd2663c0210cd2198c21a8bee8847108c33044338cd2108c2194545a4a212d444f82bc8a6b151429a80da99673e64089444d8ed6113218dccb30baa0c6c5d1c5970b462e8a18dc693063633162d185971749238601086f111c1330e378853317221cba659ccb30f913306281872e99671a4c18d8cb18b52165c5f64caf87562a0a601c5050e5a152c62783e097f7227c1f24bf7956e0d825fac1e507bd082e10586c68f4f1e9c1b34bf1a2be43f424d4be18dde1cba5c8c3c507862afa586c56518e12afe29c854b01b5210616e8840950f0f0c06d43b987720eec06d47a7864a0d540a8810f06911dde311872e8a0304f43d344578d121a1c286924e878f14ec06d431b878e0c6c22b85010eee1dbc4eec5d511c50f1e18d84570a021ddc1e389dd0baa29ae2d185971509277618d84570a021ddc3b789dd0baa2c124eec31b08ae14043bb86470bb2175451d85970b46277441dc1291043075c65046478616425a319c59710411406128876d00420dcc18a883b1e5208e402786330a022afc5c8823e8c67013c1b982510eda16c46578501047d115e128876d00421bdc8708fb3078a0f0c34386890c8e143422b8a8701b50f1e128876d064a0dbc3198367078e0d8a3bbc7770b2e16a458647778ede0b6c3b185970b521ddc1cc85dd090a27b23bbc2510eda17744f681d7242e32e456f47638b2e16a45fa4501805a0cbc1b18a6b06cd12362808776878f072c81683c704721bec8d1848d0ec52b862cb8c0286370c6c34e8ae10b2e17545874ba9a1b214448b74ae186361a745704b0f8b462ea2570c5a90b2e2fc250accb104d90c6e18d8bfa935f0fe424b47a7826e00ca18dcbf70f92008450a87a7135e0c6c1d990d90c0e439c06d431b8d46285464f87c9135e1db46598251258e17345a0859713de2c3c5f08ae103ae3ebc1e7812907322a6c1b7831a96830cb41de8c1506d6181c8808151072e00b48824a158eda1a8c6598021142a165c4f78b4104a20dcc19c85b115c232bc4998a9a997f0eac1ef4bff8ac217cc4564a158eda32cc2cb89ef161e2ffc12881d7242e2b8450a8cb8997709443b6832506de0d8c1b381cb02a2043c7d44bf78d2e165c5fb4cb9865a4b441c84cb38bb21f225fdc59717f529ae1d88150863709441b0876d06c645cc01085b1132e054403980d5018a08e4136896f063511e603a847886730eac1b983388c673ddc1198463065a00843b6825106ce23943198a6b1b4532c638585b104a21db40398075132e0d8c1b383c321851c2e22a870b0ec532be19292810d5e32b60878366966b0ec406d47c98b522cd2357c6af24fd07b60f687c8995704440a0470589720802381c7030e0a036a654c32d03920e42652cb4f06d5170e37885c30a65328618681948b87170c1424b478b2e2d1a64fd0e3193b24a413f46e587321b9264dc06706c124a62ea8928940316bc5004c999932326c26484c71ac5326e77e84cd1ac932666b38f0709963bfa648c5e50c41150e8808542991f17744944c898276184a643c3ad233a230a5dcc31317712a7e07b80aa802f005c54f4c4f802e313a2b4c0170ad11ff600b87fc943f005c50f496f802e25ba4bbc01712ed25d600b8974913f005c44f479b802e1e6a1f9c01707e520ee00b883a9903005c83b4241802e09023ddc0170f750d6600b835894d7005c53547d1802e1f42257c017095d31f600b8fe09137005c44d4c75802e48820a6c0170299223600b888c855f005c1574c71802e484a5f7c0171add2ee600b9078826b005c09a4b8b802e4aea2cfc0170b3d0bf600b82fc969b005c9234af1802e34c2572c0171e2d130e00b84c293cb005c94249ab802e4472194c0170651269600b8bee932f005c8e846af802e1aba4c8c017226d10ce00b84329313005c72c4985802e3aca4c0c0171e3925c600b8d508dc7005c37147f1802e1fc21ebc01707ad1ef600b87bc929f005c72f4305802e0c124a4c0171ed1036e00b80da8a6f005c29b4033802e00ca2b2c0170ac9251e378828d128d0b4e3788cbd051a1d3c3a3909b072a0b4c3c84947850a1e42301c6031829250e0eb83d2927f0a345bc49398bea32f2499c1291f09230e3b588c2925337bc471491f85324ac416e8792920b085c3f548c3802e0ecc46148058ed62012481c0a3057123fe2b98b0691e7178c45645c385ba082c2e192a0850b426c142926c91db1b347e348e7894a3f1a470d2710e5e005c3b58e671cbe1e422b6c02d0ad9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20163a68c730ac91abe6338c430bd2301222cc45921ea10f406c820a86570cac36140ad900a02b22aac55514c51a6e86e855904dd1a5e62385e91815141e3398152891f087478942b185621a5c34e8c5282770a4400740ad8b2a02b409d8377862a425a1a1cbb5208a2dfa116ca5f142e2f5443f8b9882774a0405685d9015a175c1bb86af1116009c2ca80ad24fe0d0c0fc836d075e0ec429b81ed01b60e647d08235091e141c1168233041e424c248850d08aa18ac7cc81d10d361d5409d8a8f043a1e1425f448f8baa123a283c0ad0bae49fc1a18235045a08941bb81ed0b2a1abc44581f9004e424c1b683b1075e3e5406d85370922143c28386c68d5f1754056455597362f6443f8a1a897f2e745ee887f143904ee5198b0f231a2e8a056d2810b2a0ddc05683151ae247e41d89275228102b60568fa102760b6a243c64b198a3dd438b40ad9f4202b416d436d86c2094c1ee40ad815a0eac2aa40ad8bb63e8409b837706da49fc1198235045a089405684870e8e1d542aa839907620ebc7ca835f0b9e15dc00784bf00ce28f42f78786897f3e8493f8235045a0ddc64c84bf07ca32cc5534555a4fe0ddc1ee91d504a62fda243c37706da49fc1a18595090e0ec40a8836704ae1abc06080cf0aaa22e2357c2250b2a1abc44d89ae896712cc3644c9984c20f640ac4487890e2adc1b24c5d94ca287462e90e5173924962088bd882b333bc72781591bf517be90c85ef124a17946094aa789ce32645c1821d173228e45ca8aa717352e0e2cb85a9170533c62598518890f0d8c12983e288f733c4243847b090233ea3d3d13b227a1e9a437c86d10de3732678ccf108fa11d46874cf199fa120c7924ced96de2cac2908b54913f1cc41f2889f07b933ae7c883ab19d344041b045458a8a4482673cf731e1236ba670d28b097511b62368cca8b2b33842ea8fa104ff165413f44bf8b9e176c25f8f7f07c916568ba859482bb05746f6466f99ce19bc3388f0499cf3a7c3368ea899c33e844714cd99ad239fc1508ec688db3a7c2368ea2801f003c3624ccf85be0a42662c6c50d8e02242fa4cb38c523f022a2d0630a89123e940848f19563e42654c02f003e0502632c0c701aa07c25bec2ad16f91e9e89d8d048d633cb479386b11dad169e5fe8c270be6317a2cac5a70b2a2fca031c1fd00c64bb21b6c3250eda0db41d882510f4d317662681d91439304613c8a40869314745cd41f9868e0d2402c81f89813083c8c64a1584a2285222bc76b04a2438437b8456926b24ac49a8f849797100c26a4b8180ce3ed2333c42b0cce1d342bc40d1880e034242dc0870106216c15b42cb894a0b2a407cc9512e24b4c06d42cb901e3f1c3f782cb170118063a592b10c021e4a0bdc17b087115063ad8540978332cc0a04bb38a4a23725d0c6ed0dc52cf664f8b3c970f2afc39b4b85877632a2297c0f10a5d2616077898481a7071c06942d785ae2e821a6c34d11ed108e32084228c030e1c30045fd8bfa1b124f2d19d13c90a56071829491170c9444548bd858a22f2157c083055d240606a89008483021c12048a981da22a205cc1af017103ae0da80ea9467331495b4135810604d24c2c4ed14651e8e04087a28b3f46742cf40258ec2009217dc2bb05720bec14c405b80b610ea46bc07b11ad231691582688d2703345d9459b87820efc4c2454180ce1dc2125c231060e09c2106c24b04190d3e3688c48856331743498c6485170ac470f420d85160832194cbc10b3647d2111c5e320fd072e21591b482431d343a78747024207340e5879482f7027c2a0401d803a088c8c74139866a0f040bd839680d304e4119822500d104e61a3834f02720ca2034c06906520d2227ec4fd11892b7e2cb8ade96c7333c1594b47969a40ea21ac0f5056d0c6e0108434829f050c00240678636019c66c842b00422d1c11382370aca15e418d8b47046e00845c28bef0c821d3c0a7806719b2089c5b1842b0ed6043c850825704c60d9a5c2c31b19b2364c0334b638c7a16c45864b478636019c66c8987885619a2431c2310bba261a033c14f19aa218c0338cc50d2e2c3a570c75b0eb22a721ebc73707ae0f8a431c44d0ed6008426b8863086b10d406d43a7874e207c3c84067829e0c6c61f870d0ed60944010863d0ede335422688c300ce190c86a853725ba0e643c7862b03a20f3c5824aa18e0e12ea34dc11302810bf617e92448ad318f488483ef17950d4e138835304d5112e18b9274886b3204212c54d0e6d053e18d814f0ad21a6c212842b214a3d4422584350d2e165c54e4a758b2e2a8234dc569029e0c6c21a8697084a10ac85291b5089617742ed842b0b2e2e1452289f10252023c0ca8a750b57083c3344425886a1a8c34b8569063616ac212923f0d3516ae21a86a30d2e16ac34dc597168516ae869831a886b15a40a7831b00422b84852923b13f610ac21a85ab0d362d1a2d5c5ab16c52b860a7856915c2176c2cb85cf182230245c38c3917c92b860a78ce715c115a66708697198a0c6c6748c93046e083c4fd863f236242942b48ce099d3338434b8cc519cf053c18d876d0c7a09442259109247a33961f78660998f0b7c77c456980421db4128910907de331c4cb923d11fa15a462283731ea61464139876f14763cd4582444b84a2008486a844a99c3053c587c597161d) (ReplayFast.packedGroup 6 0x2dfa192c27305ff127428c42dd818e0bfc16e8b63056e139439942478a12212211ac5a90b2e27b2119cabf10990896524808f171107e62c28b8883c32efc2088b8e807332ec01c41418ed219140998bbb109100e61b88038827b175c2ed82da822b0a3450140bb8d22365201cc0bb0c8600e2084c317165902ee2ed8038815b176416d4069a03a22e202dc0c100ed00e602d80391bde0b6a01cc5d90071016e64480399bde00e42e682db0b9e00e66f780bb021204f42f0806900720c9c1b79223140609cc7bb82251bee13041198235041e02b465583910732045402d9096822b2c145478f350aa9042609e85e100d200e41b78f77044a0c9c6fb9223098208cc05d80ad140632ac0a08391022a0e64084901f160a32c42aa413d81760dbc01c83271bee02b491181230baa07cc45b860d0bde32640f08e4c80d3238c2ea827e807337bc01c85cd0b9e0b6a01ccdef015a0dbc123846306ce432411a80bb0072184c1078123065601a409e8325097e07e433983790a8e0b6a1bcc49b04ae09841b0873507324252195c4011a0e0cac67983790d2a12045088b9721a229721b3c0bb048e118c30992bf024602b42ea85ef0c1a07cc64c81e11a2a351462e8d13011e19cc1b387868803341c195867306f210345cb8b9917121a546bf43798ce634042004367a42a2c0a195cb9d16e222446334137881622c2034c4031a2e341a01ccdef007202b405d824706de118c44a81370c26048c864820f027a08cc1128b0f064a32a40fc806904ae0caa09ecbf706f2219c8c683f480730dbc0a486132192083c09b836f048e118c44a80ad017600e421e80bb08c6089421b80ad064a32a40fc84bf06563d0412b813d0f4e48cc5a48a7f16a10cae1b383610e8e3e5409ecce1065500e601c8ccf10ce38145fb413781760dbc1238463064a184c09e8137015a1a4c2fa85010ece1d5495f81230baa17bc30681f318ba32640f08d451a261e1c68a839f011e2b5a280d2c90ea60924402440196e22d245e48b5087f3220462f43f5924a2e6a1bcc65b0e7e18bc2ba8bce86971f7462b43478d921b0c3848ef8848f184c1a3834b064a1dac2e780ad0b9a07cc1b7837915762f0400d804d0eea0d74123434b86de3d6c1a5876b068e0c941fa86f519523d943a983790c9d0fd605d834708c61a2c1a58123015a1dac1b783250cb204dc09e884704920fe4280856514b20fd420086410d621dd413f8b91092a095c86447758ed60d9482087948d632cfc0f08d151a2606540478b9b172e2b5c13b8b988d17268443b88cf112e246c345896c86970dbc19283c30ed602b432c81f3068e0d2c11a8abb04ae39d41ae8e670f2a2ddc37e8f808cb317541bc834706de0c943b58abb0492184c65486588b8711043584347864a0dbc7ad85c31a1e0d1a2e1c5cf068f0dbc6fb87751a121bd465485c3112a3d6c1b78df7015a02ec6818b050aaa28cc8c6820f068d34263ba812306de02ec0568137027a34247ad8877119e23c44b681d71f5d346e5208b7f011e279a68cc71d0d65345e32d8edb0c5e318235ec6bd0e5d34564fa8591140d344e8d98a569a231d1c93645559436075c2aa4d03978e162c5fe4cfd978e167461e4b3f964a2c7459f8b1e99d33d0c7e18792993332645134cb19d5a33f41e74c9993a22c0c68190e4830306040e381c90f2902ee23180ba954326bc36486c5003e2a8205dc379197602ea40ec76d04a220721fdc44d15e102ee1fd8067017643241078f3115fa2e8a55dc76b108e3e6496446598c9e47ba05dc0bb0bb602ec3b786438bae0b6a24bcce9072102ee05d83fba192083c32c40bb8c860dbc8648cb124462aec3b78c9900b7089413080bb00b6424c63a864b0d861bcc39688b8817709840568497093642846f983fb01761b0a658cabb219208941198b0f0ede34444718261092e32c48504d1191c6326684b82da80d3428424b8c9900d232a2658cdf319312c3e849843b18ea3262553c76b129f1bc47f885330f221cbc4a792708b871bc455385c30e661d1c913926c954f170c35e8aa6957732ec864820f1576196603386588d27032c3498c7302a248ca32cc5d50f9219643178cb0957732ec55d43c38ed60f0c1268362838b019c0e2877095771dbc5d18b0f14661d6455d4d0f8b9a0b6a684c76b0bea1d4c96482490ac9170e37885c30f2133e63b4870119f107860f081d7140d21fe43f8d0303c2281a683cc57172a314462f8c39184d34168f48b2c9a032dac36e8b6489831304680867c9a0721fc4e84d0181aa0a4c5de4cffa3ee2f5259fcb21167e289a67ec1d7136d33ee04782a699f319143628f410d0d33165878f92897f28745328b2703ae12fa22cc0a1006510f621e845900623262243c64d090d1f7657a827914b5121e2fa8487010e33121fcc3f91eea1f7267bcf4f160133ce89190db18c130465ea8c1115b501a604483f700d133b606380c90e2d121e38785f50d7e03342434ccf8cba2fda64cc64b06550a5e360829688df1b34398446588de119479284691e45119623a84651e55316e5ec86d117b917162e28574935f4be4159440b935e102c5e34c538dde407a5fbcaf518b62c7462f912b18a12a9e3a3832a947b1b2466786c28817102c2078b94935f10342078b7e91373ccc676488b84c2126a158c2b1147921fe0ec81d71635)) (q (ReplayFast.packedGroup 6 0x1db486a82510c7a4b22283c2db0856429424b9125043a165c2e785068b2f31b48fd895518cd14263b586f10a66165c3c88daf078a0ef49508509259526ae31f800e8ad31db42b490d292ab18dc35a456984a215a214bcf430d7e0a5c90643d789ae0c541d983d721b11c565d490d90766255447146498c921c524aacf63039a48d494449478d322eca38ac76d0c7a30fc12892310a1e251c18087150ad242924a3c2510c7a1db447e92311d6e339446347058c7e449a08ac64b0e0a0452492c28d1bbd226e50b813117a912be5208131136d114644d83e507ba07a41d784ae80f3020c00c8087005202149578897047e11446cd8d8300f20dfc1ec8da091ff192c0bb85f512de027c2ab4717825226da364c16b15590cfe19f8a508977162c551433f936e29945118bff1491082e549833f15b504ee12880390d9239ec87e826c80630ec440580d701aa1c5c10584bb0062192c09d44af81b612bc620820a91ab235447185ef07be0e6447f8c4d0b22304a47fc6730f0d238e5d4860f21b10f7e1ef83dc91ab09fc3438075062608e21efc3df1efe2ee2458c23f04d1226e1d88bf4909b1d343a892c8900b1dac66146c98662043c36447c595a21a4456447638dc60ada381c32d10a11b2e55c859d15251a5e5ce841117b91a1e32286868693226c625834916dd0fee34b8c6c878745bc1d98ba9089a439c1fd83c301b51b2612891ea8d0f1db412887030d0d14d61e2853483cf079c9444233895e08ca329c0d501ae1c62197c02d065e092433d46039e0609b22cdc177072912c619a896e813b0a342ab80a1013a12cc04189910b3e2ef42cd832b09621b1a2c4c27325ad0b2e18e820f05951556412905c8a9300bc0bf449180b2343409f414180721e5c0a08067092231dc0338a9b02522c1a248c06718ee27ba227c2730d910f6e1e28c8086e311343b5832b0f22399c3028a86828305045c185d500720504033884d06e20f6c58381310ee21d6c5b943db94f6162453e4371937223fc4ec42cb90a2091e7d5914e828300e41658141048e0ef4196806707b62c1c2e785d506e204a41c8838f02ce09cc227858f13d62a2c4f9444f98ee27b21b8c2cb00ce0f6c58385d5258605043d4812906e10f6e16585d523d90b2e165806725860504123877d109a100c365844f19aa0cb41de838f050e0e441ed876b089a180c29b817f1cce139401787c50921113e03389b48597019c4a342478282019c47188b100ce3ed41be92c314622c1c426821b080e173c4d587a90ee21d6c4fb8955181a2fa409282ca828305041238067046b2c1c2ea8129046905060338a310ec6050442684110ca61dc43ad8ba719aa1cec3b586190b9a113c2528c551e89091e0a080671156091c03387710e761d6c2e78a67152e15542a44247924a436a0a0c76311aa2014033884d160e100c20881231366173c2ea8141232a1dc43ad85790e9a091c55089f117c609cc5a2414180ce2c1c091884d08061dc48ca875b0af21d440a08ae29367019c583919502524b1c4f049a58c8a31c23b1c0671f6a238c2ea876291c7019c42684111f6a2eb43b848d591c6019c4a387710b9e2354570480580ce26944d989bb0b9e175412388049377019c96189b590e22c1a4d9c06713574b0c7da87710eb6292a4d2c8e300ce1dc49638ae0928f2134492c77108221d6c54248e380ce22c67da91db0ee122562d68f52870309cc1c04881811e45e2426c7710e72195a3e4c399156518ce3198797109a1f2242fc08f094a35e2426c84d10be19261d990d90ed2192242fc84d121a019c42f4867842e0a9242fc5a90c66217c961919514a5217e319803923d921360338fb50c661d8a423c21710b91c2610b808f1a91124e1a8867f092518ce2ea863287870ecc3b590d90c9245bc1b98709049a0f0c64d4805a58646543b8875b148919261b98251114a45cc820463380ce49fc3cb8633121a13f2319c0671f6a18ca300c3151e5113f651d8ba3258629aa104c2090c010836324820c8967192c25944fb85a213f2233c46709f5002e077800a841b0ccc10647dd8792273a157c0f7055d0476146811d17991ea614692fb0036007c2e787a90e9e2da46e447a984022cdc25d479b851a32f45de8703001d0e1e1c389a48d9710442068b3c8ab31b2c2ac47979ff217f63cb89870bfa33523cbc5fd22e91dd67b780168bfb17642fe475981ca2ec236ec6cd24c117f636e85fd00ce261c3b8875b0eb22fb42d28b428dbb17542fec03900ce1dc43ad8759153a27c42fe8ba484eb1b7431b82748eab006c4d745598eda09442ac46f58226217a2acc5691665125e19683ab1c12156424b46b1837e0d82349c76b16ed1a2e1d5921a8cb345cc820836087870dcc3a3874f07660f0c5bb42fd876645bc5d4844d05fa0caa327c3b30ed61e6a320c42f084226aa309c505211d17f60988b068b2f1bc49394555952e05ac4dd4503851a17f2280d2fb00ae155a272cca5072113069398daf05220364878447188e2125464f44bf95ae129457644638e0249ca21ec3c5150d102e28285030f2d10065ca8c27094a315a1bcc28d1a22251a1b8c9b50b1e26ca1b7cb031642129458c436795de2b6c2c28ae686571c2438380da851709e47c490b50d69015602a828a848f1da438081330f26091c3d44327876a492a0fccb8f03f2) (ReplayFast.packedGroup 6 0x80c7ca872f0de6112c1dc4249833a4892122c6c10d7908de10182911e0614fc912421d840600e411f420b9b921d3c10041e78e820e043ed41598da22f0c3c485af1255038e10b8ef280ff038c03f41358712395a08cc87b0232055c0b08c96823321ec4c18c8a820711ec24687a6814b3dbc8dd406b888604fc4cb8cac807b37bc13f403b86623e6a018c373006200ec67581350b2a118401e85d5136602940358067020617f41308ffd0286079a081c3731d4e09bc1368cef1e063b248368fd50f56242c6b590230bbe0152052c37319ba24b433f406b86e6029201ec06b08c20dcc67586510ade10ac89291b5214a0564105811900ce17f47538f011d9241b43f68fd50fca1eac01e826100ea040a01ec26f19de00f4485841d1ad6131402a420ba44a231209ac76b0766196486c40ad8ce210fa01dc03106e6094401d825b04ae165403a87a10bfa02b4035864f06ee3ff433f820a815b0dcc081403b806200ec2ca813502863e84056413586e6092c2308251049219441e4856f0baa10ac852869b02b2046403385fd19de3b247808253007a3b9c07480710f5a1ec43f28807083a106c48a84c507ce04d46b5415986e626ea08ccfa106e6193c283403b80623e841b98595049600ec08c80671b8a0b6c2ec83731f42019c16d8251049a21c42eb85fd04a60db477c919b217504661b9806b014b0ddc25d406b9f420b6a01dc0310b2a0944124842b007617f411b85650af100ee21585cf214a17541288fa106e600ec18a864f091d00ee2e782511f420dcc5418715091d00c601880a519ae00c42ec81190b2a00c41b9864f014a087401d83af076214dc03a80db00d60f64130830719d63e847b3863305ce01d406d84e90a6e01bc230895f1b5a45346e08dc5000a05640fe80e504ce19ac3b6868708aa4aac5558dbd1b621ef4122824f23f617e46e142678c5628cc3de850d0cdd01ae274837319d618647d084611ffa01ac03381e79b8a3ed4342406b86e60f244af8dad1b6e370416080f100d60a6c1798809106e210c6e2406b86e636dc6e080f11b5a0ebc1e4900d000a09a419f8ef903f636c4035827b0fed046601d8373043a33ac05280310c9e16547d083c91b4e202c08c831507be0d84880919f1b8a0d74913802d11be054482082b101ae3d546e3411980e60dcc405836103ce054401688b0807700c42ec85950062029410e826707620a0c5dc83d9062a0c1c1d7853706e633ac3278fa10076019c1b1403b89d211844af8dad191a37046c88159023244041af815111ca361c9558d9f00fa06ac6d8803b058e1f3a141c21d0505099e1b9864f1f420f246d383612202099c189835d07bf257c5c0868486bb36b46dd8d87101a36c2189c37319d6180a133c37310160d840f38266843b0294018859519ae093412483730c323e8423083c9043a01d412d825703ce3ff429b80db09d20c4c1d5833f0c66257a19fcdb71b8237140788723108620d440382f9253e0a6c7ca8db086270dcc4f0821d849a08741d883730c9e0d747d0831300ce0cfc7fe837706c737144ef8685237e0f52189c35d06260cfe1ec8e74862714dc7fe895f1b820ddc4af8db71b8a1c8c7c9421d86e6202c10e806709f908761b98da704a23e844af8a3320320c547c98dc50d22340a052c5d500633e8416d83730c9e1654052807500e63e841b980310eda16c41288339065e265c58683631082173c2ee85db02063d9c1838261062500c62ca80a500ea3e8401841c5838a0872189c141067d00c61b985dd0bb6173c081831504b60984675814100622354247410390a60f92052c3730c9e16547d08373014a1db4128833904720cbc1838315060209b4148823f05b6006c2e7867b0bb61f4c4e984551ea638a2052cfa105b60dcc0528ceb02060c1c18985dd092209b2189c5dd060e0dcc18983b107b209b44838e7486270c547d0837306c2173c1ef81bf109902967d082db020602942ee83730e910296387810304a60c1c7a085dd06260c1c0528fa106e6173c319833f8c1a17bc66c833e8e1f3e8416d810306e61c3c2ee87499f224b6465f470f82060dcc38783d906ba39d2387c5dd02060c1c7a08253062a3e8438787490b9e21361b9803100ce393c677815f1b8900c61b9848f0bb600c23a4c37307bd1c3e18083151f420dcc7bf82f50b9e3d5491986c50c66123a081c373020609ba0acc7491099040e7d082db06e6040c80c835d1f42173c387806702b11c3e30685ef1bf1123e387860d0bde123a081d019076216542ee8f7f03e2040c45c49e184b60f72133c26702a200b400d823e920f23940a848698bba43f22e1c0cf0056117c0108089010e26844cc89530b86241a200c7830b2d0d2e5068af5184e10041a5816b1c451d363a691c90ac91a2e22190f6886b10d45b1467f860e21a45ad880b03da007433f90a50d15273e2f28f44936b1ef48bb89488977175432789b30bb2082e7d0895f0286175c1058a65143a2e740478005092f403454f919b04e1082e2eb8fa10416125c10e8f930ce6257c0a189cf0f0a0e6487380ab000a12ec2c58a49011e27d225dc9b5179d082e7d090a51926100c107820b06db3e441d5910106d9082e4af820b1bba12ea4ecc20f0169273e5bf858b171126ee8fc8315075e0ec45c349b9863e09e47c48a050d6926d66088cfe9367))) (q (q (ReplayFast.packedGroup 6 0x132474e8ea11ee6122c0b28cca88d3041475180c908c211d42348e9d1de23a7a247cdad08663a82246ce1d220237b2219c185031238740889146820b03fc082826e8847332c72183e7902a057c1f3441b902a0f9e3f98dac87bf0dcc32443798846231c2194159873e05621a5cae717562b1455140179312005c3904303a38a2b4214bc4e1052d09661818b1f04b22be41a58a1106f22f3c1ef8c4303be00e41f38ac887df269c88143e79f461e941bdc39902ce440a1bcc5db06f2319c181837b05362c7c1a58a1104b22be44ca8b970baa310c0ef83e718a23e8c1cc83a10746440c196870302ce377c63087ff04e602343f7896912ca1e0431043e786f608c41818b1f069628442ea8c4303be2e5c1bc898716ca1474357862087af48a45b143798baa0de41eb8c6286f3310c2e78c2b06f6096457c85db172e0de463084a515b10f5e1eb85db172d0f5e1818b1f0696284462181df0b9e30ac2908c9118090dee1818b1f14ba0dec1778c6305ce00e4564834b14220f5c1f391d90fba32821f3ca5d00722b241818b1f07ae0d2c5088b97011e075c0ca43d786960f5a1bdc303163e0d2c4a18a1086d720e4534434b8bb2310c2ee859d179d096612c8a11007224cc56442598bbe0c0c58f83ef00722b24804820f08360dec6308b9704b2319c3b5839906960f9c1b5879486970964633834b172e0c0c58f8c630ed6310c232c52108ab0e643ca87930bc61b3431083cb0e510d2e1bd8c61172e0fbc12c8c6700722b241818b1f09ae4024107843f0732399c68586fd0bc6203c305834a887f4024107841b879a3804173925286f7106c1cc803915924024107928d06f5106e12c8c671cce0964633876b0a66318c20d845507de1b3401c8ac92012083c2ef85d9172e310c2908553087e1ca435f82e70cc60aec628808b0caa135222ac03915920c7c508881b02d630ac8de85cf179d106e139841b00722b24970837b87de0c0c1bd8b1e883709cc12c8c670d9a1dac2998c6307de00e4564899906fe106c804843f041e310c15c809b06e110fe1f7803915924024107890305662e5c21bc2e71c6d106e1818b1f04b2319c3b583ef00722b24508841b18864024561820f05ce258220dc25918ce0f9c3ca8c2b180a178c7d243ef80722b241f78c51183e40221f7ca5d00722b24804820f04b2319c01c8ac91926198c630862d13710f9e12c8c67073226c212cc25920120c0c58f839f1c02083c1f382e704e60a741598a5c87cf0c0c58f839f07990f7e2ea92b687b32afc25a41d9825207640ca43d7825228421bbc5e723e21b743c1436d86e637f21b5c5e3069730ac83f8c0485ff3ec40ca420984e60bfc2dc41cd840e135c1048ba921b2247c674836b039a080c93e86e324390d0e8e386b4860700e44cc803084b300e4564422d8ebe1b445e441fd807204de09b876f03fa277209bc22d026e1cdc12f877a826f07f42e685d90baa175c12c8651026e0c0c1a189db171a30c45bf43438baa175c0fe82590ca204dc116820f0bb2257c1a18a2f0e7e196a1a1cb3b1db622445ea86ef179d0c0e12c85cd0baa175c5568a8115260c0c63d4259845a17642eb862b03a2096456089c515020c0c872823114410c0e2ea85d912bd09662ea822d0bb2257c1078340845b07f42e685d50bae1b341168de9192619a421c86631ff23ad412c422d9bde17642eb862b0e6e0c2c37581fd0baa10dc2e68137045a3d4c0a1895f1ba6373c437848116550966028862d1efa2cac5a8904516d508b6232866914ee2d7459589d5145a04dc38441fd8bb218ac0fe9097062e0c5424d81ef1ed6096c13281c106c107f62ec862b03fa0ddc4e341fd8bb217540a185d707ae0504230862b212e0c5c18a82e703de06fc116849900de096c132877b12be36f48a68dad1b8637146be857f09f207f4514422d8c56176484b8317062a07bc0e081bf0606313c32385d70b9a270c20185d502860f5c0a081d10d9a0fbc2458f6d12be0b3c12c914506da314c7fc88df05262484116834b0c6217141a143d78bb217542eb862b212e45741eb826109320fbc430837704be07bc0df81c124690f5e4459096871300e445543818b8e4a6a1b6c8b900d218ac2ec89c686c71f14560435f8ac2273a1aec71d0a590cfe2d6860c80f34bf41794029807200c419f8039062600a400c80270bb24bf409f835d18f208fc6f785d70282175443b88cf207a01e21aec021010600640438029010a0ecc1b98039060e1d5c11f88831d02216219fc37310160dcc01c8313006200a40138089019605449198a3c86632e5c5cd8b2317390c4e1968e6905e700e401841e98fa207a406d42c7803e198a160c20f0563291c3b842978c7e472c2e8828d197a0804678859f1322427c6e48bbd1e7a2692148c63f09c20a3405a850302e61402141c37307ad09ee1cc870284cf37bc5a48067193e3ed45a5424f877a1e4a02dc01900b509361468bd0849708ec114803284931d1c3a79015246509167818730846f019404084f31fe901760338a30803f177c11b821d009e017400f8c8f040609142a3918717c2092a122c237043a174c6478249003e013c02e8245257a4282125ccd3092908de2ec8c8f0406021c12490a50496152c29c823707721902125cc8f0492429410180870496190478182970e69092e1248c8f010e) (ReplayFast.packedGroup 6 0x1cdc55a404388561dec84b8cc4806f001c72181bf00063a74137800117d6122c74f84ed1d2a3a9c391826900a200246a780e5006e07c40f786190792210c41a8807253e0be4745829b043900de6a780071c86000c74e826f00022fac7538ab71b5a00fc0df848b1d3e13b474a87230012061400984c502a21774849401381ca215c049400d82ba058c55b8dac801700dc05887ad0f6e03940499083030a18640f84009800211845f54003800611dc75340039a9e133402184030a26000c004800b001a022475084e707d6105c01c856f004e006444e8145025a36b2006c2e71996017c266804301ca001c7218035001a420c3d687b30f5e18643db88371bfe213c296818505361c6c83282d703523a6c45392670549002e0018ccb1a9e206400540098006332c74a8d4f083613343dc88291066213c7c3891105360a7c7328ea91d16080c46982df05263a8435681b68007353c266804300060064027804d1cca36b4753865500123a547c391490f72004c20c4009899a010c0038e43006a002481f85730839002626680e5000e390c3dc88331bfe14ac0c2818b0c320b5470e40039a9e133402180e51d4e000c1308e650caa011c754871d001220cc81f883f083a168c3554047800e390c7538021000201dc00180351a9e0984732865500721334021851315ca3a9402387e7207e1c4420e801307d215bc1108e9f025a36b42f68bf0808f133407288330c3614aa01ac4f109de3aa45728ea480073a9c01c8d4f099a039428980071c86000474a82690e46000c70e81bd006a14b441887b71bfe06140f885d5234e1cdc1ea8dac806b001c721800109da13ac2778e9f1d423a941fb88550701000e3918021099a03940038e430002011c01a89110a6214b47508ea90c3213a4277814d1d4a3a6c1ac8c6505be06140018e8a808f133402180e5106620c481f87b71bfe02540c2818b05360a7c6d68e8b028608742b786510839001e003804702c236b2023c10f02ca332c026803910d204fa005c7b31215001e0ad8dec80030004665815d02c636b406287f28003000423481051d46037406280f301f6353c721861f000e3a74266800b030a06340c48dad1c3a10cc33e8ea10b5a13ac2aa9150801703cc6a781051d46001c74e84cd01f6390c30f80fd1d2a11a406e8dff0f7e20dc05c8530800f001c5ef8e9e800f03cc6a7807b01f6390c07e8e950002041475180dd008e3a7400384c509923a841f892a7070216b470e81890356002c0b78107021a41046f6400b89da019430f87df1fb21f5441b87c70fc2219417581e2800f041475184ed01f6390c0798d4f000211a40628985106620c47f988270f6e44bc6d6800b000e11242bf87f31bd9002e0798d4f01f6390c8978dad01ba0314049800b030a06242d6867d1c39011e07d8e4301e6353c23481051d4603742668043130a20cc4188ff3207e1edc87f8523008e024c6f6856f1b5a06148ab400b81ba03148978093121e123a004c4f106b9000600081051d463a9430e8e4301f6040413740019d4a000474f80b31a9e002c72180fb00de0024750406f81f6332c01b80d3020a3a8c27784692106040474a80fb199601ec03281051d4613bc23480dd0192031426284cd02be3a7474583f1057e12f4356806f1ffe411c81b90eb036a37b444c8e1c80df0a7c15f8065050238fc0fd8e6518ea106c03f81b50372387408b8dec801701ec03281051d4611a4038800b00de332c07e80b91d2901c606981051d4613bc234806f199603f474a82c3057e3a6c7458071106620c47f988270f6e025c75083ed099249e435284ab0b0238742d68ded0716060a04bc1051d46037406386c102be3e1c7328203102202bc14d838b01ea025a0afc4c5099a2aa41f88e9c80df01bc0e880c507cd034e75480d31d2a03f408080c50845034e03d8065020a3a8c277846901ba0b14297882f108a1f0c0dc848c81731c8c75340b381ee03cc1374001820a3a8c75284ef000202e475083f70166353c07980f719963a5416282bf00e23aa4745883315521ebc26f847481673a9400080b91d420fdc0698ccb01fa3a5416282bf1d523a2c55486c10165034e0828ea309de124474a81011c86034c0af8dac892311a4038883308371ebc48540f583123872069c06f018a03d205cc1051d4613bc06280b9106620c43d788270f6e034c74a80f7020203f46a78e43099244bc20d40f58fe62052069c469020a3a8c16182bf1d363a2c07a8d4f01a63a744858bdf1995034e8a88dff0b5a16bc0c280d31c3903d607980f51996390c0af881519c636b223ac00d1d3902e623481051d46037429584c91a9e03dc05c8e94800304147518ea509de11a40008d4f01e603dc07a8e950172332c02f81051d4613bc06e882f0f8620548808e1c80e311a408280b91d4500060828ea31d4a13bc23480dd00f600046f68061037221143e5882f107a14ac26284c91d423d4c2d6857d0bf500060828ea31d4a13bc23480dd0192031c06080011c8603ec17a8ccb1d2a00dc03887b3106e02e64218ea680eb058c6d64009999600dc0828ea309de11a4974400180f604147518ea509de11a40638475104a02e402f80010012332c07e8e9500ea3a842648759095a0a6c151829f0d5a39944088e8a80eb017c66580751ee511d623481051d460374417852b099a)) (q (ReplayFast.packedGroup 6 0x6fe4bd81871f0906f631f86c5135633b41eb4199857e07fc7444105820a06644e341b9927e0a5a0dbc20f00ce0ac20dac5e70f11050697e8140820b06f408241b18ed6093a0d5ca7515a104d60e3813481a3145c06841a985ca0b720d0c76b1681067e4428cfc833719142434197854613720c6c1291561062e93982731e69060e1cf81e6809b0cb402686a082e34b84649416593f608c48da8de106160bec9588cc882c730042018b61068105861b9880a80ff01fc649415f855a1cc4309873682bb0ee4381415b98120272023c7010ed245c402341559f8e1c94263865682a32a642a08def1571039e1de832d1b56039c5c9414f842e0bbc1558341031a372a0a6c63f058e174c1b54149a3120e320a2c307185105060268290827f2b7c6f78aee826f31bc1cf8b24821f08944fa410d944204b4520410583322e8207ec5dd13f903d622e89fc81e700e44c58031163903ae195893881d30c3426e40d38252281a059c0cb11c502b67f88804812f174c4c64095933a1ffa006c5cd1bde00344ee40778baa050a008cbb50b422d42006c00d0a8e02ca006c095001a407c84b85470896144416c80110e323fe4129825f01a6032c4da4011801a425c173901f05b2144422580110baa00e42eb80950efe178c1a686070f162bc418d8773010a0064013802b01060514056881f034e094c107825f207a025c753400d8bae02543bf80e90c0a181c87185d9131a003403b8c81153e097c3cb80b880ef188c39b400d93f602542eb80e90bb2263450986050c0e135c18d834d0022125c07587370e621534006817100ed03ae2eb80950efe03a42ec898d092e27ec50986050c0e135c18d90e3190202e43cb825304c2188c00040e9812a034c2b486530eed034e06980cf0c2d039619684e481bb09cc8e940d396a641844a440918c0e135c3f840118122034c31383f30e6e021c041802104be094c13080019e1e33bc6b58ec90002120c00840d38c5202ca05cc021112e21dc4d0891b10be25b2059c1fd0e5d02c625f8afa812337bc04840ad812a2bc42eb87971342246c4b6907f12a502460568039012102b605880ad1ff202542a3853b0e5a1e5c331922f0b861bb44c082f504910246048872e81630c54056c0ad212e1652057c0cd019e1c62056c7310bb210947fc80ad03de181c0e08de50f2902b684b8095245e341432981ee812b175c04a90971251025631f8095015a407c33085cd138502b604a863f0cc217542694095a5fa36bc3798c811b5e18fc64982530e5a00e48a18094812f00146e2914d1b7e02b46de4095818a4bf44da81368123189409b407f848a49ca03bcefb1c62393c7648ee7187635aa03aca2314ca0e7c5134071964e31340ef8a1c80df257c0a740618c0a2d3202fc5c91e79011e193804680a308c4148404d8c7e0804114823b25fe12e4019404b89ae1ccc29a8e66808f18f42318ef90cc5010e4fa844113a9010655e8362806f37bc5978bbe806b0c3c1d98ba921b21dac26b86e724fa070c0e68762803f0bbc13c80670e4e0a943b8872b0da61b5439c873d1b961ae415383850082487a009c5d70bb20502008d0b712150036288878f2075002682588a91001001e4e184c080070ca43654001800e390c000800d199500060018ea3000e390c31480031d46001c72180011b5a00e40d08cb303e63dfc0a181c10bb647e437c400180063a8c7a48e9d000e390c00081570ae637b40df8f5d253a17742ef85d3033638740048ea1011231f427f87bb060a227a004c0091a9e132c5ba89450b5e07e43bc8ea48013001c72181a300063a8c0038e4300020044665801303e205740b18dad033e14f400440138022332c02f80031d46138c74e80071c8606a40de81c3038206fc70e8ea51d3637b403e81551b5a090c0cf8e95098a136c07482c31d420fac27a90710d4900460018ea3000e390c0258351007214f42ed81431eba36b40ab8dec8007001c7218001000600440098ccb06a240342eb8855060e07ca009c0110006001c7218001002607c42eb85ff00e9004e0038e4303821ac2008c003000e068c721400b80ce1aa2004c5951fd5000e005800302ba332a001c0071c86004c0e08e9b03863a940de8e1d01ae002c6f680610012000c74e8d4f01ca01ec000805104c201dc75380391cca118424581570afa3a7c00f8dad0022050c21385cf21e23a842648a008023010406b80e5030a174c28a80911d423a2c1f880108027002c0098008803f3aa4337871d09f5004e1b08001000e1f34721400b8012010c6658037003e144c23680071c86353c0df8151004e00d40008ea700ce002c75080130cde1a240a48b648087001c72181bf02a2009c000803900621ba201bc461003e001c7218d4f001206fc0a88027006a0004753806700163a84009866f0d121dec12c400b8992002a00fc0071c862adc6d68d4f220238740c581bf02a2041c0018e9d006e122c00f40378d4e3dcc75280eb1d41007e0b18cca80270b642858f0c80133a540038e43000200e4004826f17d609a401b8ded02ae36b400988530285004e0038e4300063a740ab8dad09163a7c2bf84ed00ca3a9c39180391a9e06140cb8e1d03620a5474585dd0d76007c54884c51eb2004a00fc65f2362007c3bd8cc4806f000c74e800117d63a5475387230a2600dc21580430ef6) (q (ReplayFast.packedGroup 6 0x324c366820f031503f696d8258817717ac87040ad900615b414c4023921a0a5a003c297000e004c01190e31865008e14b8023015a327a011c2970026438c5f38297002602ec64f90e3184e008c61780390bb62e3407e87310d9a2ab40d8820f042e2944929896883630a5c398896d0e6e152c57886cd0a26175447b825903622bb401c9009155906c63b08c1d0c620a5c2ee89fd03422c647e389690cb6077c2658621032215ec7d190510cf10686612910e82df30745618b1881fb00e455682e70616294410b885d01f902ee05d90e316a102ee6f780ba824f0c7c14540e1811e149a05dc00d183a00e4556859d176a261c10781fb0681028e6f084d71381008e0d88be6803f23a460e4007802637bc003801f06262bb200fcdef053e0c7c07a831f01760cf2003c2971bde001c14f801f127e2bb418f833d1632459c6138023041e049c15d80e1014627f409885db17690386011820f1632459c613893f15da038413981270576084c10d8b8d087e206c1ce810b02de04a44fe416f80f6022c4b3896d030a026c0b783710fb230743cf8521080e1352093c96d05ce0c241b88c1d158627f42ef8b8d0ff21a4415540e1a2ce309c4b692d704b21a4415982b905ce0c240708371183903863fc8ac3171a028c4fe4023a012008c1468aec803f0a5c6f78b51000e0a7c070801e80474024011401f985e007c6138127176a45848dc8b8d0bbe27f2093c5dd13fa048e094834081c337bc617829f16a2007c61386311632259c10d8213024609cc4b491f70d7209640d08b8d094603845da85dd13fa1da458c85d5183a11947d140e180f61b5436992f508221c7438f8c0109aa0f341e98127035a03847e841a18bbe1da44fe85db176a2b1457683bd04a20392091cdef053e2de4576831f067a2bb418f80f5017704b42ee8bb4803f30bc926825923ee09cc00f802396f22bb200fd24d04b230bc8fb82730d9e0c7c804833d041e008c2ef801f1719008e09189fd158a199c5da401f8bb20acc21b8c1c800f0a5c6f782a3000e007c5a88b190046068405d8a5105de09069398273036f324c10782a483432c640d080bb0c7e1464852882b138502ee05d8be70baa06c62c58bb483433e5c528827316bd02ee5288c1d033a2d9c4fe40239bde2c64003829f184e06c452886cd0176096412887010e1a06840a7819d13f9007e14b82a3000e0a7c0db8023193e06c4366801f1626019c6ca401f8f2e1dac19683bd20222de47cb82df0ea6204408d8240800f37bc14f8c9f003e001c5288c2715da2c6410b82ef2232463461782aba58e096200fcdef053e327c00381b700462c4c4ad8ae900ce329c6108cf9003e308a0dbc5411485001e0038797000e2bb418f898716f62ed2003c20f036e29445768b1905de44640038c2e85470a5c14f8def193e0a5c15182ab036f06dc3cb42ab92da230a003c2270c7e42941a38429000d0a8e14b82a312ba230a151c2a30042221c961896c85470dcc3b587fd054629448558aec85471a7451892c3041e28548ca8a4e853f00e46f78aad00ce37bc01c8aad053e1d6c54b429f807237bc3b88aac852f0a5c6f78c34852f019c52a8770852b100c61642938682264c26e42719ff2096203fc6f100fd09be8de82cb237109a6366929084c709cc35a4225854e283c35b41eb950227140478a2080ef098c1a2844300ee07ac330827f0c7a42820f8cb2b16a22dac1af8b5483d70d142bb814280ef0d1403b41e98522083c19d831d0bb607960a086a0837b0a340dc81bc80f7004c03d4081972616f460a407d851a372442885c107324254363407b9bde020447781e510ea01f403d81d7032107962ec8def12fa07944b5807d205e25420f2cdef03ca23348988399010223bc7d3897c83cb37bc01c9181116507066e4828d066a0e4c1e080ea83370cb46e440df83360802040cfa1010102be1d68204810302bc03e80810b9a17544b587e31275033e1b98ffc815f02bc7d0859112a102be7d0897c80b710fc0a8404f817a07a2018ccaf009e00a402d831507ca0f740e081f1018200c202dcdef009e01e418a80af0a8a114406f805b04d102be6b881e523f2013c18a8079075e02bc5c380df04e102be2ee92390b2501761d78b34809f02bc067805d0a8a013c300405da1463d24869404f809e1db402e40cf815e0c5411c40af819e00c40578dd8819f151418a83b303d6193a066c22502a1021e0438089019a033c59c426b93b62c0c0ef8b8e84bb167c2a48392849f1b2453640c7818e03145c341fb825217740fd40e781ce1e4a0f5c0210106021c0428473217621f207dc3b306e6321205ec1e507c1016e12d8737049e095c7d0805b03d6079412e83130a8a0f747a080fb0106008405e88970b52222207dc2e1157e00f202dc24f00b609741ee405ba52e03ec2a3805a81f703ec17081c1078e4a5a127d03107c9091638b8a2084873df422d847a846b260450f4207856a081c1354013802617540098067007247b411a85dd002508fe3b58b93077a2de460a81c90eea1e4a11dc0390355017611f8373065d004e11d8ba30ede0b6c02e820f002508ee03380390f2e0b0453542259f0a04fa110c03902a108760458bca84070f3c3c081fd87a643a431041fb8b9e27f20f3c1291419078e34e8258839b4bcc32d41c7825a30020e1d009027d) (ReplayFast.packedGroup 6 0x2ab40ef92170b4a001a035c09b002627f40358c27126a25b414b800711ee09644488b8d0bb602e2035c09b02a60a5c5d7807f01aa01aa0a9c7d717cd026e011809b02a61644585409b8136054c0b989c9031a1f5c4f5418d8136054c0b980071bde16944fe417382e60a5c00385a521c603d20b9c1df1bde485c576858f15b9054e04d803902a227e409480cc812b0e3c1c9831d02ce025419d40f58b1a2f9a04dc013013637bc4fe409b81ea026c14b802300260cb40a9818d1632236c512817307320eec1368b171b92093479e801b005e26948e18b1484db008c36887850ebe2c2a0c6c013065a063460e876704da03d40c680130136054c5268959052e0cb41cc83bb04e230646e4824d1e7a006c01789a52386305a138c9570da20f3c5e183cd0f0a076c0e982eb0ebe1e2427a82ac831b06341384173865a0e445a7876702e506360ef832d079e0e641c88167031909d6196892484e3008c01c8a6f02a2004c5568767065a3e8c1cc826d87222d3c0b9c37506c9054e0118def16322d9c60e40fb83be120431040f5983616445f2409b8026026c6f78c328137004c04d8def1839026e009809b0efa001c29283bd116e03d40ef86210b1a178c8d48be681eb0dd44fe409b804637bc58c40239f42004c01c8aad00462bb418f80f48047026c011809b07561c0c6178039155a27f46578c33065a0e3c13986d10d6a0d0c39c813102a617545da409b813630cc65780fb04b2026c6198a5112da2bb4141829702e609d4617417395da05cc03c8c2682e7294401c90ab155903ee528831315da00e455680fb2156309a07dc9cb15d9026e4b6809b052e001c0b983c301f505ce8b786cd04da05cc8578c1c82e725b41e1409b94a21c6c4b68039155a026c6138079185e000412c827719b62bb2000c37300020f7a04dc217231a402412c833915d900b6326802d051e0ccc04d817316d1001637a800484db1a64351825884cf004c5d5406780ce28d20f1c69103c508a62b98f8484172c0457f86d115f507e6411825483e70e7c21f41bd810e13840de41558c6205520e0cdef193905de16180f104d9039e1de8c15089a1dac0734175a012083c13b82708287077c10b8fa30c420d0419d83a3074204bc09287410e7a0c841e9865b0f06034415540eb807203ac052801317aa278c01b81df028640840f9896281d700e445580131bde311c5908a171136077c01c88ab00263e143d28bb715f5027e078811281370ccc4934089851a026c15c8aaf061208bc04f820b0112070204fc28d01360ae41178aaf06120214075409b8106026c04f81c101d705dc0ba80ea83ef0544700813e83e30c2c0e1d02b1119068653988d0832f18ec31c8e03002905963a3874b02c905ee317863718ad0596428878d197901fe37882bb13d201fa0afc59d014904e64a281f881a7034c0a841219ca61e52081c3ad13ca443c0d08b8a81f743641d988a51f0603ea06cc1970681035606581648147032c49780a301aa040a051c0a3019624bc006861501b2040e14c8de08147028c065d1b10e9e39a44c680cb003625dc64740cb8412032c4c685dd0bbe18f406b80d90e9e39a45f78177072a057c21c8abf2341032e31e82090e9e1a0457540c18386054200ecb63003a4ac205cc5a50b322ed204bc09710c62634851800d04520c3c83180b90816013a05cc5df001a08a483183b707b208c40bd40b38c7e4bfc146851912ea37aa054c403091102960098def161101de6f7806b001a0b6a035c5db057600e400680b31bde07c4052890924ea48ec25e806b0032009c06581f721f202e2035c76b03e2029439885cf1b263e5c93a8def0bba2bc4892923b1b26261c2158039246e130c09c8181024201dc850825700d502962e781f10e6e176c006855101fe1dac052879506a600340f887370bb6154407f80c10ed648ec6f782bb246e27ec2b289970ea6197c08180a883e31dac006923b034e0afc892842b130e0e9c45181cf8e5a1e4c3c881cf24a902a6133854103e1015602a80f7015219a205cc0830b9e004c05c42bf9bde0afa0d3c6fd1982433205cc085034e02e215fc00d04fd04e65f7813915e107c60f882668167003414185cf01650aee00685088453035406c83b50dfe4272106c74d0452083203dc31d072d002603d800881a301ec06842b180f6119a156c07b0db50aae03d88bc854701ec7e8429f80f63efa145c07b11f509b603d905884ab01ec3e5423980f61f1a113c07b1089005603d8014823701ec3cf411380f63ef2000c63d0cc21db47fc8cd108420004010842f132e390431e8113118d000631e8de3187e18f43b684530d0623f400092fd17f500063b6863d187e1a0c47e8453002631145ed8f0b02363c3c113848b04da08e402a8b7d0001089e6228b331e02231c2638f611235046e31e82548227046c08982ce802f181400b4209801a020411f41fb82d6082440d41b19492303c0d88bfd03f618fc177882b19262e24107885d031627d42ec8bf283f701ec31f82ef079a372c0d6894d04ce07ec01782270e56365489480ef0a361b341688b89206e49cc6d787050f6e09cc24e8be71e6a0a9c10789131baa1f8c5d5422784ce18fc34c923d04b107ee177863f214a324c107822718ea113c15241b1981e29240a789f50bb2303c52482ef12462fca0c5c521047a))))) (q (q (q (ReplayFast.packedGroup 6 0x76604a85db07120b1c1d6835907b20c341ba808f03b10c362ea8095807202440758383070a0eb416a88ab08ea24d404a830c870717641c183750b0a0daa24bc1df01d112569268258892317cc57986651f49004e00992e680d7004c0354173802605ca0b7c01302dd02a600980a88417004c10541538026054a0bdc01302f505d6009817481a7004c06941eb802607aa247c013241d091600982448363004c0d8448d8026346a135c01304d510060098400849f004c1274137802604da058c0130161043e009810e821b004c086448b802621fa037c01300dd01d600980748087004c0214071802601c2181c0130605096600982588697004c1a5433180260cc2243c0130b2d120e0098acc8903004c34b43fb80260fea23dc01316d911de00984ae88eb004c44d447380264712236c013158d0dbe009836e86cf004c1b341e1802607821a4c01306910fd600983f488d3004c26c4467802617ba232c01318b5118e0098cf688bb004c4a0445b8026257a171c01305c5114e009857088a3004c3fa436980260da2227c01310f111360098f4e8897004c4eb444380262a3221cc013123510de00988b48867004c457442f802621da215c013112510a60098978884f004c4bf44258026254a211c01312991086009893c883b004c4d1441b802623aa20cc01311e1105e00989a88817004c60743fd80262b9a1fcc01317e50fde0098aa287e7004c56a43f180262c6a1f4c01316490f9e0098b7e87cb004c51c43e180262a021efc01317110f660098b9887af004c58143d580262e6a1e3c013171d0f0e00989168773004c4ed43b78026281a1dac01314350ebe00989b6875b004c50b43a7802629c21c6c01314d90e2e0098a92870b004c590438380262f521bac013188d0dc6009899e86d7004c6054365802629021b1c01314c50d860098a5686bb004c51343598026297a1a9c01314c90d360098896868f004c625434580262c9a19cc01318dd0cce0098b9c8657004c58043298026304a193c01318990c6e0098bdc861b004c57d430980262b5a182c01314450bee0098afe85f3004c56d42f58026233a175c01311910b960098ad285c3004c4e842df8026273216ec01314390b660098a4885af004c51042d5802631b2167c01313890b2e00989f48413004c4f3417f802624da075c01301d502460098091164203ae4d082f281cb1a540e0409181d60cb41de83910a86024407280eb077a0cb45cf838e8123004c0728c69058e285c0488c4716ce297a072c2c701d602063b583bd1a162e147d9832d072208248c48081007605fa048c01301d60ef43b589a1089a342c09080e501220b2c4b88736859703ac16380e681cb03ac16380b7877a399c22685cd065a1dac1c8890101ca3cf405b8b7681d7004c0758c47002617340038c0b0ac2004c1638a170b9a001c57d816b007222ac18f88ad0bc6223c1c140eb80260b1c50b83c90c3203ac4d3801318162bec1638a171a16178c2e78bd3000d0b1e00985d90eca311a07ac01315a603d40d542c58a860e5a160c5d3000d0afe2b1800685770cb43a942ad8fd2005214cc753166e08041fe829384020a34737428f9c8a2692145c27b079d0a0e08d87fa84f70e6400f419f87460a2a079c587038101ae079828305322834035883b14b501ae149819f18be0ab413d806b051e001a156c19f17fa01ac0038c570b4e15847a28b950bae30f42c285db178d0a660cf8c5f0532176415d4299833e317c2ec82ac8527067c03580070792317c1498af4833f00e4560819f141a04a414c819f00722b045068129057e025458e419f8bb2067a0f3c455087d01ae2e98a0d03ae0a0c16085d3141a079c03583ce83cf174c0f342c195ea174c506803912662b0215fc98b11850aee5fe901318790ab661e877d07920e641fc832d22620e440038167159d0aae47f820085333e1457a429798fe1e52149cb1d073e0a3e5798bfc850700e4560419f8bba067a13bc5cf000d09d60098bd8841b328c196820d1c8109c67dd80a4802f1734303801684db37bc126c013162107965c08b10831b1734003417382a227145369259154505be569831f1601054e551812913e9050e19681e48283174400341138de21e4207ec5d1028103d636888aa81db1a640e040079bde001a06cc4e10195007e128876d1971001e0098007003d02e610b81cc800f176400340a98d9a1b5c07e409b8a3e0702011c0a92369004620781c0800f00440038b811bde00e45568011000e008c58c89fd0252075c90b8aed012b12141bd886a80d70dec0c7401180d617546f784610026004203fc0ed022501ae6f7802300d6004c58c406b80d6004c60e406b802601ac50c8bb480d701fc035801311b203d40e0406b813601fc00989fd00d62bb401c8aad0046032c52880b902dd01fe0098039155a27f4011809b0e36309c0b78fa3058601fc5da813123fa0a4a03fc039002627f4011807f184e30bc7d1816f05860b9c0358aed155a026c04a8a51017304a406c4095807227f47d18399155a18c40ef89670536025413986b50fde02e414b83a30f020fbc3108167235a1ffc097896481731df47d980070bb609644488b8c80ff004c613806b15da01fc528827513f901fe04d801312ce00e455689fd042e24144708297103a09642f78919028501ae01c806b137a) (ReplayFast.packedGroup 6 0x1b1c282850f0925025e04b8165014631cc1008293097212c2051c28d0e9e192c73480a2812f02b438d8096815b1c6c043828d0e9e192c051c39502fa25ba04bc087040212e42e084b11b9102562b591b500d502068d6837b1f4501de8c88e331be101a62e685cf0271012e1ea83330bd231241a783310d9a4994048404380720b3a01ec03905c900ee1ad8258805707cc16f4027875e077c1ae401d881a070200cc96900d5005e6f7802b154e006400380810ed602ec12c8091007a01ac00e8027002e0c143ce891d0d2a1d0c0e09089007610c45158f44802f005c040803d00d60074013802b21560d84021803b211207042c684508087005c5538091007a01ac00e80270032001c8558361094a3ce422840278032001c01c801d01022a9c241803d004e024403580bb04b218dc01586b50fde1b34252804b007500765538091007a01ac01c80810056006400380170e621b3400e8fc7094a0f8401ac5df02e500760158731154e020402183991a1600d403b80c5003a005c0408019000e2a9c048802b006a01a426b876b0bba02b4804820f056501a609f83fd06be0c2201ac08100860e6468585e300561cdc39886cd006a2a9c048803d00d602ec12c8019000e1dac00b85df2112060429481c10d2a01a409f858d07f901a6034837f12a901a67158fa51c320f2c1364043807a01ac05d825900560064003808100d2342c03b81c9012a177c84481c10c221a5478c8e350882010c0b583fc812b00ac39886cd154e024401e806b1f8e00640408035154e02c421f836e80ef1dac0d38019002e183a034c081005631e439b876b034e2a9c048803d00d602ec12c843d172203e407f81c10d2a2bf41078206807b00ac03b8c7901022a9c03b80a31a160f1426b89c100561dac0e180d480572a9c3b582e7005637bc03b80a3012e069c1888d0b0732042421e402b9bde0c2c0158069062e00f2034c039002e000a01ec081004e01ac00b803d00d601a41b3408385f201ce2c283fc80d342ac1b28ac5075d00f600c846901022a9c04a80070ed6069c21e82970bbe00ee01c83e5061242ac1f0402b954e0c2c3b58017007600ac0d381ce807702043b58def004e02ec01d8039002e099401e832f00e600cc2ee841f0d1500ae05d802b0ed602ec45c8069219900ae12181c08033173c00c4027807201ac1a682f5215610da00cc76b129e006403b85d301a900663b5894f0072009c0bc8018804f00e4040876b129e02ec00c8def04b20bd4048817b069a049c21b40198032135c00b80271a16182c55f822a804f005c5c8822a80331dac45f87370032009c3058c80804f1dac45f873700320f6c68540198ed6468403b87370e5e22fc05d80170072021400c80270056020c22f85d1087611c412d85d3028e06a486c81131bde0994441842e83531dac3c782650cb105e62e980d510b5044e0fa823481031dac089894f0101044e00b81038ba608fa05dc1031bde0b9c7d9839901760ecc084c3cd083102ee22b80bb0e163202081c6f70e61005e6f78aa7002e00e42ec85d707c20ee42ea83e7158a02041844017802e17543b58def0b9a001c04884a508d2040c9018790820737bc2e680070122129400688ed00d5005e37884c50b9a1dac08982850212005a07dce1304b1035e1f0821707c902f607d805d0bb617746d9407d9cc21ea202ec0fb1caa00e406b80fb00ba0e64027820f00fa0f041df876b05a6024406580bd10b607c2059c51d038101f606b80fb00ba0e64081807d25fa02ca03ece1304b201ac317820f00fa120432d407d80d6384c12c875d0c5e083c32d878503c21b344d68cbd000e1d3c03e413586760b92081c04f0732017406b820f0122032c05e80fb020605e47434103834604d408141a381f63a1a0cfc3350b3502f603580bd22c2031a081c00700ba03ec1ca816708ce112c2da40d78072177c06b40db87320cb41ca83cd02ce0b84227819281af4bbc07d80d71bc201aa06bc1c101f6017402780db0122384c12c83990d2a18bc32b840f01ae00da06dc05d07321ab406d40fb861603ea063c0c7006d03ee146809104e6032c035846f12d1036e02780cb0bb601ac06b8151006e004c2078c0081af1664063c0a51f46082205ec26b079e0f5a02ec30b077617640d485d71b320e1c39b403b8ace00ea027c595009e0dcc15e404f809e024405e80c70512036c06b906300b9036e8318232818f02f418782b721122d8c0d1836c817b418c18780c6809f0c3c8449251009e1ab425a9063061e14e42a58b4724fa02f421a801d050e040c84740bd817a068c5c582b6809f1ab418c92510df6418c25a853901b60c3c84483b1009e300c7c8801c81d70934075832707f2114c3af827b0f0d03ae075809100d617742ed83c9049a18c40cf81c10b1a03ea126c5cf08cd067e048871b01d601ac2ee85db02ee18c42e78007033e40047a2842d04e6156c530857882ef0ccc1e1826b078e0f5c1ef8c49202617a41e986df074616340bb862081f70f7c12683f9059603ec757419f8122001c23381d9033e0f7c12682cb20023e8c1398399178a09720cfc007033e02420ecc3f920fe0f1a0cfc5611e8a0ccc1e3901306f640ba075c5dd01a9024604a80910bba0eb2048c0950baa0244075838506d6076414d82d506e20dd41fd81df1f463124310819f07a5)) (q (ReplayFast.packedGroup 6 0xf5436785df01b20f5421c924d046209648fb8273033e0acc4bb82e701da1c9a030cbbd072a044495240558c8a0d1c20581bd093a1b0c42486cd18920ce2018cdaf012100a6252809080033e8402a804f00c2175c00080290732073c1b9831307c607440334029862602ac0008fa10052070c0374001806243647d08039009e0b5c01481c306260002055c03121b1018602a80ce809f3e84486802902c20eac1cc803900c2013c037c1cf1f0a0cf4195820b0e7a1e12030ccdf01a900c61b985d703da01547fe8fa1006200e41ee806f086e1ef40308039004a02ac0f58d6d005203d2037cfa100aa0f741cc8ffd0bc6073c03783b3137e0d4c19982dd011e0bfa037c6251bf9019e7c283050612439416f405586e601540e785d50276371401082f280ab01541808315076600a43494055860e00e47d080670baa175c02a806f03ea0c4c0f8406f860e3e8401c85d903d601ba0facfa100ce175410381f512960c4c1844207860e01547d080390bb2123403741f586260c1c03380551f420c544fd80390baa0c0417381cf244e26ac04881c51f0a0bec2ec822506820a8403741f186ca0b5c4a5830481c70c4c17d40679f420c1c18a82e700721754035825903e2019c02081e301c6175c1fa41f183e201ac0fa835324b60ce20fac06b0f3a2f5c1b141f185ca2f5c0d541cf8baa176401c8def08b50726172813105b9070e1b9803083830f543688332837b0d1c79c840a837306e426780d6837307341f082d721a20b3a072c25901ca01aa0d4c443064e179419441a787c224141f2400181ea00020bec2cf03ae069c0be81aa834f03540d381eb059e005c17281a903220f3c0b38399073e440c1c641a983ae0b3a0d3c5d7021105f606a8dcb05ad04260a8810902fa069c11d801705ca05047dd85db0715069e0a882cf01aa2d9c16b417d859e054406a82d70b7e0f82084c16702a204241c683ef059d0426167815103be035416b8109242e0b92084c37d02a2077c00b803503560f841e882ef19f60dfc2df40d581aa0e9c01282cf0212342c0b9c399090904260128017035605f41f082cf009a0e3406a83a70bc601a40a8818d02d63e941fb40d582e609dc0c68002817f1c1c08480d5017d05ce012817d07c201341c682cf086e05ac0b985d50716484417e88aa8303459c035417d8bae05040b9c04d02e505ee230844880171184005417988d607020aec47d0381056e22081c0828f1a7c0e041138b5a1782003c5cb000d042625b800681ff172400340f98972001a06ac609000d03462dd8006817705f400340b7927e02da057c01716ed00c601c80308147104c0684057a5fa06e2026c057009a175c00140578bb60136026809107c2015c0a880a3000e129479c83f681470fdc02b81510b9e16141c5406983be49ba02bc05700d60f840268091004a005c0d585cd000e01a412c86cf11cd02562ea838a80d30f8402680910b9a001c252805700d623b4012804d01220f842e6800721be088c1fb4057892a0f8401280170356013404886cf00d20e2c11880a302a21484218800723ee09cc2e989af0572015c04580948147009400b81ab009a024404bc6cf0b9a10c40034069804a005c0d5804d012217540a8894703960702026c02500d20134366867500a20f8412c8017035601ac020847f0aa604242364069886e009400b81ab0cea09640dc809d181201aa026c025002e06ac33a825902ca0a344f48cbd0d8e01ac3a7864b072a056c1c08790804b00940d5804d0d9a01a405780bd146d01a617280250356013c1d3838d012e0544034839f01aa1e1a04bc3f7071a00940d582e5009e0e9c1cf8af303190136026809100d200940d5804f074e025c172406981fe0b92026c0250356013c1d382e50d5a02bc089838c804b0b94012809101f202ec026838d00d203fc6f8406987320e7c0b083a6804b009413480f905ca17340518150804b0b94012806b053610cc12c81e30eba18bc36b88c10cee2c8c7dc80690e4d044e1cf878501ff1d7c1fb40f981fe001c1728113012203e436b825906b6127457b83f6824f2bcc1fb411385ca001c11683f6812f025c3c240ff8d9a03e600380fd05c901a616681bb012e0a7a026c5cf00d20244012806b05ca18c41c583f70aba1d7c3a2831d00ed009602681ab249a0092026c0f9017610dc057804d1925009607c80bb05ca1c6c0de825901220f8421b83f723e6001c118802523ee070413984c30ba61d5207cc0ff0b9a03e207fc0ff016204262ea815081ff02ec1f080b102a2001c1c5855f0bb20b3c22d824f133503f661b83f681f302c40a840d58bd20fda01ac0350281000624180910002035207bc969054a2554035820f00333fe412c4001871a024417280f7074e120c21b8001003103de8f0839f0e7a3e2206ac6ad01ea255412c40c5801a005c1958569091e118c3398400816316441fb40af8122032c0358631016209cc057800720020f8405dc5d70bb6000a057c04f015e005c065806b012202c413989690d9a0b3c1d382e50b9a05440ef8202816302f470340af817a174c0038017009e0e9c2ec80eb07160544172910302ce3eea056c701015d028e62483f6812f0e641cf8703071901a604b8557192a174c8a780f700d22cdc0ae406980d203dc07e806b051a1d3c322885104b20abc44884b70382) (q (ReplayFast.packedGroup 6 0x7b4409809502a1039e01a83e103560b5c17780e712460542073c18d258e402c048403586fa175c01a40d181a200041d340d18bb205f2060c1ed00d502de05b80e6815702ac07c806b00b60304239827507ea3002060c05b01820ee41f383e5158a09bc18440c180b6047406080d103d504761d791fd06c90346109821b041e016c35680c104b2078c23f88130db2101c0f0820902fe063497b811b0ff60a045a282f9048e0472060c849026619d424e85e301a2030486582f8815700e407c806b00b60f5c05583f10baa06342278c7b014902ae1eb805b05c200e407c806b02920d7410b80ab0552162412c414987d20f5c02d82e101f201ac0a483f302ca47f4052416584ee4964136414987ae19d412c81e3231a204c10787a9014903e602d8039029a03e417083d7074e0fc41f48c9302260d740b292e107e5044e649820f16b20c9415440f9829a00e402d80f903560f840a8811303160b5a089c03901a903e60a6863f00b605c40a480f902260b7a0a4c13f022730545c98b790ed6052207cc1df029a03e47d1876b07321e542f1862106920da446c8b67156903e60b8814d0c7e4bf402d819f022606d497f8291040203e412541b5829a0d9c0cfc14d00b609dc0b282df06120bec09f83fd00d31794034416582ca06d20a6c5d5031a05340f2844b033d079601c863f00b61dac37a82e1089e0f5c1f980511176301c1ae419f833605342ea876b031a067c02d81af036a074616f813105f106d631f82991b160a420d7c63f067a0d0418e820f053202d414a82f8833f066c0a680390c7e016c2ea876b0dea22ec0cf83d5076a11cc6038362833f016c01c85d50c7e1dac37a819f0f2a0e647568c150609067e02d88bb031a175431f85e30c4616cc24e851904e62d7c1f283af06ca11dc4368488833700e402d813a829b00e402d8171027705f41d34139889623ca060d0cb0b6e05ac104405b827217642ee80390182005c3b5819b00b60e2c052803704ea053422a81e70275016e06085d90582177401c805b2196127409c8e5d0122212412c819b002e000c8048229041e324c035847f1569066e2ec85dd00ce0d9a060c5d90bba019c1b385d90336030419385850651030616085d900b6066c09c80c1073e16741f8419b8272177402d806705820be4052831b073e03020a6c0370a4209d209cc5d90bba177c09c40c18f0e19cc3c3873b0299016e0cd85e30ed61e541cc8039002e176416080670182067c2f283f100b604fa0cfc06707ee0ff421f826c8183067c2f283f103ee03041b0829d0799067e136840b033b3ab416c419b8bb206a4160414d9e8a16cc3c486cd259e0242049c1e12245019e033804b033e040a033c06705820cb40498391073206d47c8814d1d5a0ce4579840a829b0d1457981e4812700e404940cf8fc60c94152409382ce0b042ee80cf0096019c08181b50336053418980a903ea3b842f9839905ca024c1a2419b80962d5a0b0c2ef03a1040e2ee804b00720b0403385d9033a06d403580cf02c206bc0cd865b042e040a0cdc741033607c20d7c0cf0072177c03581af08d9081e1f88dcb068d07d60548af306723ab41a241f185ca085c09a41618bb201ac0da816102a107b617781e30ff107ae8c6825883a32cc479a40a9815209b2093c217024d073e01c83a6836b17640da41c3992601aa036c06d167106de2c282d8836b17740258872835f012c19b856f0582157c0b083e5021a28ba0cdc62d0e720dda0b0c21715120732049c32d0582012c0c28391071e059c139816100d6085c0e688671dc2104420a840905da1f8c8bc8b5709ea024c35687b482c30584025819b033f05345ab419b865a0e440b382c11dc2019c19c85f30815058619682ef1d5a0e641c7827310ce01ac0b0825923ee06dc0484161a2f63cd209dcead06c9033e09d82590bb2033a09dc13b04ea019c18d875d0bb2058209dc04b06ca00e41c5806706360b045ab85d9029a00dc03585e702762ca448e40cf80960674322806706360b0401b85e700960674067849d0d861b343c4837b14f1033e03382c1063600dc2f380ce82c300dc16080670636179c565413b80960b0403383650636247418e873d0f920e42081c0390005033e22585b281570d741f4925b074d02a60d883f6810b0fc479c826c80cf1764081404b80962de4139876b077a019c035808525aa1e4a044c1af1549021602580890121012e2ec82c100de021402580a9051a37241c9874f073202f465e83470d9a06d2054c0850346019c03580910c62177c025808507aa12941968a3f0729012e2ef806f00ce01ac05480910da2012c47383c68097024463583df18d61c6c02540a9833602160378167019e02141a385df078e02ac048828d015230dc1fc40858276059c042806f1aee02ac24e82ab012104ee06785df00960f7a067c16700de177c06783c70bce177477083e681b302f438140cf817a01bc0558703012102ae2528d7715ee0fe2037c3270b220ca2033c4e10bbe03640488067058217642ee806f06720c9c19984a51096100c86390d304b101be048924d04b2071431b8c3904c60ccc3ae83e700de157c1cc89ff0e8901be7dc833280cf1384160806704622de4347827300321b344aa809080cf177424a80d90bc613840488067094a431c72e827480cf138404880d90bbe) (ReplayFast.packedGroup 6 0x1a41db8c930baa083c1048f35068223e4067406983160302030c0ad03420b8202fc561094a41fc8d590c70bc60b8412c86e51d5901760338056808300a402b801700ce0ed2014c01b00ae005c02f83bd005210741b183d508160fa42b08d0b0bc6017417682e90b6a05a42d9849f0081017602b83bd002e00a468585e30036102c2b0836307aa0cb42da80dd19f500a602b8185002e02dc01440418efa08e482483a9090900a60148057077a017c01c801b002e0f1c1f8836102a210a41fc808f05de158415383cd10ba09cc0ff82c9042a4bdc504820702ce074c030402980be006c0c280170c3201dc0368029008201a417783d704da0174648902f00d6061c8b6406986ba0f9403482d88083186403e83688053006c00b83d5008200a40de407d8a420bbc1eb407780be186400d8185002e01fc03b852100fa0da203bc1850036017c30c807f00ee043c6488189205d01fe00b83e908ba0f4a03bc18500be006c03687290d9a01dc1f2807d96ce0f5a03bc039030a005c268849d094a02440548daf192201ac423802680db00e409d406183b612842dc40058ed600e431f88bb0009017e189805780ae0bd4461405d822600a45ac40578036005c02b82fb060a04fc1f982ef1245016604d90d109a2100c00e849d094a01ac0488519016a331c6d7405787fa17542c582f880a7081412c404d83be0b7a025c20f0047085c0e1401b8046006c184890d002e0244025813f05f61484026825923ee1b3c46e82730e52078c173806b046246d410e82b4809b005c04883f3009604fc17d85210ed211547d3404b802e0bec0c684a5218e09643b4924d00d63f1c366879104460ff2019c03902a61644069402f8ed61e442259202804724fc1fe8023005b164409f40238baa0c2401c838d00461dac17c855f005a04fc2ec81d1035e28bc035402d85f2005c18482fb03021044465884b131e0962011c93f031a04fc13b8082803737bc0a280070ed624fc5bc83bd050e02bc0a28007077a007a003c0390036003c048802f000e1d4462c8259017a007a003c02300d6006c025800f005a06340268033005e001c1db803723fa05041e340078096001c104803f8b0a0b2a003c06b007e09b4048804d0c62077c02985e302da001c0b387a504cd014e0ef804d017a188402981310101014e0ef804d053605fc196910301020f4c1e7838f02ce04bc16183a304e606444b286b8807f17a462486cd02be077c0fe4033805a09da017c02d031a09dc193831b068a012c16e812b010100b6025802d02ce00cc2eb803f005e0b741a28327063604ac8d6403f8bb600ca017c033001e02f4196838f04e6012c011806b0036024401681670bae25a437084c50536014c02b820902fe00dc01780c70ffe077c1d1803f22aa3d7a02bc033001e02f4196838f04e6008c035801b012200b40b385d712d21b8431886b9094e1c6c14d8ee11f7617dc3c08429079a01fc1e7405384e20fc2019c00f017a0cb41c78273005a059c011806b00360244025829b15160ccc1eb89690dbe1b8401c804d00661754075403387860ee407383e7185a063c0c983410092074c0ed8ff6805f082405291ad006d00b60d1800e80370364007c04b00ae0cb46e4800f0aae006c0888059005d006e02b800f155e155c12f8057001e2abc14683ff0aae09841968087003639d4080879b04a6495a00dc057001e155c1968dc90096045c117802e801f015c14687030096022c00d802d1f52003c050809900fa2d8c17380da801f012c02b802d00360cb46e4828d07fe021c017811f022e0a3c00792570066041473a403384b6095c8a7402f865a372414683ff178a021c2fa80df001e017c147402d865a372414683ff010e044408a8053006617d4016800f0eda0a6200dc057065a3724381828d010e012c1ab801b0222018402987c101fe037a00dc057065a372414683ff010e012c02e801b005e02ec03b80a7019201b203bc057010e01741968dc90176059c2ed85d7089606a42da405d851a012c02e802d0966116202ec04b065a0a345e2870306aa0d5c14c83510bea02640f7811880af0cb4011804b00d601741a282dd012201dc139896900ae071203bc04b068a052416e405d80ba008c0358091065a00e4368863105360df40268fc712d209cc03b838f0e7a1d7c1cc833b04da108c3c483cd079e07fc27a82f101110176048833919b609641f4804b076a015e0eb828a8047008c028c0390049008e011856f00a2057405e80ca8047012c02b80910046017416e40238046015c048831b00bb336c24a405780ba015c0a1405d80ba032e38180ca80a30144048832d041a316412c415d863600e402681e90672024402582dd068a0cb4106825923ee09cc0a4c173071d04ce04783b6823b0d0419e873d068609cc14e8e07073237c41e6834481d302d403540e787ce04c41dc40e383920c6a070c2730685025600e912280f33b6c048404180f20f5419b8363008201ac10b900905f6040c1da845d011e0b8c0ca4041812a01041da40958c7e01e41f4834707aa0d8c0c2808f1176025465a80e111b20d242a78c8302ba4342070c0e104e902561a381df07aa023c0c2833701c6236418180e880f301e404a40e38692153c6b3409581c60d8c855806a8083019c0b882fa806b00d41f0865103560b5c07382590082)))) (q (q (ReplayFast.packedGroup 6 0x16c0918208806f016c00a8209066e0be4022831b006e0bbc00180051f0a04bc0929009063e05fc963826704b21d8401f844b028100fe3a290b3032d00de1e68ac3073200dc68581390319005602d8043039e00e402d80d505ae075c6e540038036011c020805b007e011c001801500b600e40be40158122013402486d100290126562832a802b04c41a0804f073e0e8417591bd09124bdc8f183430e82012435983eb0f4600547ec90471c921cf466690ef0f05014e17881db07a5013e3c2873d2379013604882dd05be0ee40ac81408007011c02d80030b160b2a001c039008e0244008800f007e000c0e083e507c204c408e40038072016c008800f0122000c035817d009e01340a782d8809f053c1a9404d8da230dc0a040038072016c02380910022013402787a1041e175c001404f80b605f4008800f026203cc08e82d8809b00e404886d1038a03d40e4863d02c5000e8dc8002808f00fc04883e7063600442328047001e099c3af80a506ca0bbc02d8209084200e41c587850f0603dc0a783990be609cc03583790176282201fc0110122016c01f831b08ca011c007836500720e2c22d811c808f0be401c8045814a016c1048935071500fe008809100b600fc3688045008e0bac16f8039071a46f40e891b909124bdc3a18321009e0d0c024840502361ca43fd8198808f0104008805b007e024400780471be21d7c0ce404780820244008805b007e1b4402283a10072016c0be8011001e131402d804702ce01342ae810f199a0b2a026c04d047a04b4027c575067a1d0454a404d80b610ac1d78477199a0d042ba92f723c60d0c0468e49080a0a0a023c39900b60044007804708ee0384504404787320bbc112827314110116008805b007e01141708ac5039d011602d809106fa0e7c6f8875f059600e41a5403f81220d1416e803f065606941a98ac500a100fe1a2800f06a60bbc0478cfb04e60cb4756839923160e5c6e882e480530fcc0259008803302441968161041e316400c4011807200a4001805b008e00a40088017007e0c6c01b820904ce077c3af85e90f0618848cb83d2807f122401f83b68053011c01c8017008a0e2c0268365000e00a417c404d808a00e41c5800d00d6004405c404580720114068404780720e9c0528045838e00460088b048083162c136401180b60042014c01703e60c6a008c041008a00442018047036e00e4023817d005200fa008c045001a01ac2088011008200e422d804d001a01ac1a085d701ad01361f082cf2112075c5054047807205441db836123ae46e42d5806a808b010401c8365041220ec1c540418072005c00380d500820c6c17c89350411010600b8007008201cc01c80d51f0a005c01c804501a9010600b8007007203540208f85008b07cc0714041827e00340358647002100d6026813e80670fe41fe82cb065224c413640298262125a009c0130199006e32180058036001421288c2800b1644002401b800a00a430c801b006a3e142ee8032806b001401c80b0805f496413b40298036066c18f803900b6116c19e40058052001400b85d9068d00a600280170072006c0d582e31f0900160148005009e00d2002c029000a00d4048804100d601140c684a51f8e1b342ea802e808b016c01c83e1008a006a020c01b0072176402083e1008b24cc1dc40418122025c24a40358072006c014829b000a02440a883c70852109c7c29009008a083c020804700d63fe412c91f701da00d48634047808200e40a8801b20120f1c00280910c6219540238277129600da023c4a51a3223d2020c03902a2006c804820f1f0a011421383c70052001404880170082436c0aa81e12526007436682590ed209dc0ec85e304a21c2c3cc847908790106107842708520f1c14d806b1ff2096436791f7218e010401ac27d094625dc10f8107055900a60028091003600e4023803502a20d84014817500d500d600d8053006a3e142ea8039021900d6029818d0122006c13c881b24120e6401a8f3f0d6e0f0c1eb84a7073633d46e592830d19014e01c83a7031a02441f084a500360df424182d70d6e3ab41cc8034808f000421388c2806b1b343678052805305448558360800b00d4002802900d64b1c12c81e304ee024a014c029002e03e201ac01b007200140a8831f0052005c01a825907f21d842b090b301f201aa020c34901da1c9201ac849112a32da002c0050bb200e406a800500520a6c00b85d5015500a64868005805200d40008361000a01ac92d92b904b10016014803500020d841e38017008e096402080bf058222ec1db808f000a48ec1fc845f11b2153c1a4815b1ae500161b083c7076e023c0098004808300a400083f9005200d4000801b0ac207ec1db85dd0b1600da01ac03900020542014c0390052054400d8039002e0e9c01a804100d500a602d801b007200a4020806b1f0a402410b82448083005c0a6402986fa0f1c1b083f1076e3e140a7808f002601ac46c805904ed006e02b8c870072006c02b8029031a019c020815106c20edc1f880d31041010600b8041003600e42c880a88083015c0148041057e005c3b5832d077a0aec733812123261c4c96840418052063416d4029805200e4020805d059d010602080290036015c02e83af07720b2c02f809100c2321c12c925b00d61df417082ef1d5a) (ReplayFast.packedGroup 6 0x217419d84130baa0bb43a18321035212842d94007802a01440108013007e000400a8007004200740158013001600241cc839f004600943af85610be630dc79b907f0b061b3424e809102961b0c007824905f647fc01a8203027d007600a8027064e008416e800100060ca400e8353000e00bc195401d853600540108001004e01c409e802b007a0f3a005c015004e002c037401b8b220c9a005c13d0016006c2c883de8037002c010801b000200ac00a806b003a00dc003859100f2196c0c183fc8037006c072806b028e04f400a8001041e00b41ea803901ae001c916402d804201ac00d820f01ca051c01380150002002c01b8007245a00ca005c00b004e000c02283f8801701ac013800b005a040c020803700760d8410b82208083009c09e83df0b220f1a01dc00b005a040c00d80e500d6051c013801d006e01e440e8346805b002c00a806b000201d4021802d0072085c0b781348017006c072806b028e00540008007004a0074016800b067100b600a802b0046009c1cf802c804b00ac09e801506660e7c184401b802a00ec03580270072004c02090db01220094001912304b2207402a85dd0035010601d80150002001c009813d005601ac00e83df06662284184403b807204f40138015002606a419f806b034e007404a90db0cba0964048881d04a2153c1a4847b1d721354031872a806f01ac00e813d016600da015c001002a00ac00383f300720e9c010803a805701ac000835d0056040c1f9803921560e9a015c06b002a00041a2813d07ae009c00082e106ba09b41f88c490d9a00ac289852107d200e41d3821717f22172015c00105c20d740e7800107e209b42f4862103aa106c0ee8c490ebe1e1c168808f09a213dc11c904904aa20b4868840711023fb45ff83a480470ca41cf83fc80370054000800700560a6c01f801b00a601242b080410b6622b424e832b045a008c61b4049865224d41fe4041837601ac00a87eb042615842f885f3082e0cac0b58b45073601042dc84a9102d00fe0008015000e00ac00d801f06562bcc1fe402b802a000413682e1068a2ffc1f940278baa000a004c0210011002e916881d041e01e2004c001002a0024003800b0072009400d893307fa000c09485910baa033200fc1bf079d006e00080070055002e0008015000e0b841f9893300a1002609e801500d6000400180470012002c00d826d05c20d141f483d700720e9c482821704ee217438f8c36803700e400a839900d6004416e83b5059e0e7c177890505be219c0f1832d04e60b12008c1d71b9620ec0d5400b800200540048047073201ac1ae807505b20d4c1b183af07420e8c01c82d7003e019412c81e3088e111401f4009808e04f4000806b009200241ae83a1074600e400083af07ca0d7438d806505ae4bdc00582130022250c1f28065003613540dc84f311ad006e03284ed013d004600080030baa00441b0802701461882005c00100060b640e682770baa2bdc1b084c7004e3242004c049008e04f4035800300120b2c1dc8039059e085c13b833b01722bdc2f991f306460c842658973205245e2004c13d00d6002400580390035002e09e8049008e00041eb83a30742000c00585d504d5002e035800100060f7c1eb83d305da00e40d382b1186e09da004c049008e00040328003011e00242ea804d09a213b40058191036609dc57b808505ee0e841e982ed03f1013603580010092000c00485d5011e011c263800b032206cc13b8f5f02d60fc41fc813f07420f4c1768c3709220ac4482810880170004245400980921c6c023806500d601340d690d11cc613b407783ed001233ec13982c9114e089c7f9883f105e002c86d912301f60242005c4ed02f205ec005908b0cda3122026c04700d6023c032800121a2398c27683ed032206540d9810b009a086410882170236013c1e981ce809f0b0c0788236809b4344154885d0cb63b6c078863520090126023813d007b005416e83530666023c01e8001068a0e6400185d5064e0aa413987ff02ce0dfc01c832b00f604d2023c001002a000c023834505ba17547d18326807b00541a9803d00d5011e0008003008e000c24280450595011e022826c807b085c01e404595e609da021c00100720b941d3839f071901061cd839d002a01ac0008137007f1fac109821b00a64bdc151403b92660b82010c5dd0005005609e80048003000c00a8001004100de2c8810f09a900ce2058591068d008e007809080430dcc001827703520cfc17980211e21006e1f080d7039900562ed8004802709dc001401186c217a416c400f8d9a1b5c01d400385b6000400880030476004c02d801100060ed41f484731f0a0bec00780050bae0d1c5db91ac8027004402d8003076a08ec1b1883b07d1000e009801b06ba005402d82e1014a000c24491d72372100c4ec806a8037005419b805b0026113c00180111f0a0fcc49f800e8027004c00a8023025a0d02009c023002a083c009801b00d6085c2c582d88037030c00140138036005402d8007002600ae01582dc8027005400d80070006008c0098131237a2b1460087430612100c51780e88027005400d80230bae001c02d8337002616140194023802a000c01b803f041e0104002809d00460d92020c03f041e00dc00a805b0412000c008800f06ca053c0e1403f802a)) (q (ReplayFast.packedGroup 4 0x1c6c0078c3700161b340bb80308023000c2ee883b0595002e00a801a801304f4007800b05de002400e801901f9002609e800f000a0024033801105b9006609e800f0012002c177801d000e30dc0d88018803b001c36686d104820242005c005000e102c19c800b07a9006e0028007001a06a419f8259003630e4048401b800e003412c800311b2339c45d815b1aea16440994017800a001c006801a802b001c00191250ad1003e002800705b20f941a9800b8ac217cc3af87830b663d14366849d00610026004800b002a0d4a005c009000e000c005800f002e003419481a90bba158445682dc801f00240058007000600541729009041e156402581c5090d002e00a832a8013001c001877d00120ff43af85610be61e0c2d986cd093a36bc105844d224a0312004c003073e22841fb801f0bba0b2a003c01d002600842f985610ebe00e400080070016040c0158009002a01ac57988a100ea0e340078582804300e4003800b0206004c015801d002a01ac01182d907fa0fdc0939008801700e4005802b003a001c00985f30ac216d40b38047073e0e64010910306090086009806b003a002c2f9802b0ac21d7c004858302fa003e0ab916c801700ac00e804707420e8c003806b002604f400a800308460f7c16c82cb00720fdc10b92f70172) (q (ReplayFast.packedGroup 2 0x141a2800d0bba002c009400d801200041ae800d05c20e9c008800f012100460048001000609b42628005068a47cc13b400f8002019c014400d80020fa42628005068a09b4006802707e10036003834f02260242004c00304ee000c09e800f001217740be8011002e002e003800d000a06a40008f37093a) (ReplayFast.packedGroup 1 0x37bc0138007000600040e5827e800300e40008009000a04f41eb400580020024001826d098a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32979 : (runProg 6 (evenMask 217) (s32979,get4 s32979 0) p32979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32979 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),Z5037,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R Z5807 u107 107),Z1706,Z1706⟩,⟨Z2427,Z7272,Z2427,Z2427⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4210,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5371,Z1046,Z1046⟩,⟨(R u44 Z1835 44),Z6725,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2657,(R (R Z7529 u28 28) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z368 71),Z4496,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),Z5586,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2010 71),Z6864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2862,(R (R Z7746 u28 28) u116 116),Z2862,Z2862⟩⟩,⟨⟨Z649,Z4674,Z649,Z649⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5716,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2207,Z7053,Z2207,Z2207⟩,Z3231⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3649,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z888 u20 20),Z5206,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1741,Z5823,Z1741,Z1741⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7334,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z292,Z4284,Z292,Z292⟩,⟨Z1082,(R Z5387 u107 107),Z1082,Z1082⟩,⟨Z1876,Z6757,Z1876,Z1876⟩,⟨Z2680,(R Z7591 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z436,Z4560,Z436,Z436⟩,⟨(R u57 Z1244 57),Z5648,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2044,Z6892,Z2044,Z2044⟩,⟨Z2888,Z7798,Z2888,Z2888⟩⟩,⟨⟨(R u110 Z691 110),Z4716,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1562,(R Z5754 u107 107),Z1562,Z1562⟩,⟨(R u44 (R u12 Z2257 12) 44),Z7086,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z5275,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1773,Z5843,Z1773,Z1773⟩,⟨(R u121 Z2541 121),Z7405,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4400,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5406,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1922,Z6795,Z1922,Z1922⟩,⟨Z2761,Z7642,Z2761,Z2761⟩⟩,⟨⟨(R Z488 u76 76),(R Z4596 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5674 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2069,(R Z6936 u28 28),Z2069,Z2069⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z739 71),Z4948,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1595,Z5773,Z1595,Z1595⟩,⟨(R u110 Z2330 110),(R Z7132 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4076,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),Z5309,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1818,Z5864,Z1818,Z1818⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7480,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4450,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5553 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u110 Z1959 110),Z6828,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2840,Z7677,Z2840,Z2840⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z4635,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u91 Z1388 91),Z5698,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2095 57),Z6991,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u12 Z777 12),Z5016,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5790 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u110 Z2396 110),Z7171,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3551,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),Z5042,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1720,(R Z5811 u107 107),Z1720,Z1720⟩,⟨Z2441,(R Z7281 u116 116),Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4228,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,Z5375,Z1053,Z1053⟩,⟨Z1845,Z6731,Z1845,Z1845⟩,⟨(R Z2662 u116 116),(R Z7555 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4514,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),Z5615,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2018 71),Z6869,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2866,(R Z7756 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z654,Z4686,Z654,Z654⟩,⟨Z1485,(R Z5723 u107 107),Z1485,Z1485⟩,⟨(R u44 Z2245 44),Z7062,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,Z5247,Z897,Z897⟩,⟨Z1750,Z5827,Z1750,Z1750⟩,⟨(R u110 Z2495 110),Z7347,(R u110 Z2495 110),(R u110 Z2495 110)⟩⟩,⟨⟨Z296,Z4296,Z296,Z296⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5391,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1888,Z6764,Z1888,Z1888⟩,⟨(R Z2691 u20 20),(R Z7596 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u12 Z452 12),Z4570,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1270 121),Z5653,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2051,Z6896,Z2051,Z2051⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7822,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z705,Z4729,Z705,Z705⟩,⟨(R Z1579 u27 27),(R Z5758 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z7090,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3822,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5283 u107 107),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1787,Z5849,Z1787,Z1787⟩,⟨(R u121 Z2548 121),Z7438,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4413,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z5410,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,Z6806,Z1928,Z1928⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R Z7650 u28 28) u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4610 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5678 u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2074,Z6951,Z2074,Z2074⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z746 71),Z4971,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,Z5778,Z1606,Z1606⟩,⟨Z2339,Z7139,Z2339,Z2339⟩,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5334,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z1823 44),Z5869,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7502 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4460,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,Z5560,Z1184,Z1184⟩,⟨Z1977,(R Z6841 u28 28),Z1977,Z1977⟩,⟨Z2849,Z7699,Z2849,Z2849⟩⟩,⟨⟨Z603,Z4642,Z603,Z603⟩,⟨(R u91 Z1392 91),Z5702,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2126 121),(R Z6998 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3055 121)⟩,⟨⟨Z798,Z5020,Z798,Z798⟩,⟨(R u1 Z1663 1),(R Z5795 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,Z7196,Z2407,Z2407⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z871,Z5049,Z871,Z871⟩,⟨Z1729,(R Z5815 u107 107),Z1729,Z1729⟩,⟨(R Z2450 u107 107),Z7295,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z268,Z4244,Z268,Z268⟩,⟨Z1070,Z5379,Z1070,Z1070⟩,⟨(R (R Z1865 u108 108) u116 116),Z6741,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2667,Z7572,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z418 65),Z4532,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,(R Z5623 u107 107),Z1224,Z1224⟩,⟨(R u71 Z2023 71),Z6884,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2873,(R (R Z7766 u28 28) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4698,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5737,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z7072 u28 28),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R Z5259 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1755,Z5834,Z1755,Z1755⟩,⟨(R u57 Z2512 57),(R (R Z7360 u28 28) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4306,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,Z5397,Z1114,Z1114⟩,⟨Z1900,Z6768,Z1900,Z1900⟩,⟨Z2735,Z7618,Z2735,Z2735⟩⟩,⟨⟨Z459,Z4576,Z459,Z459⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5665,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2056,Z6911,Z2056,Z2056⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7847,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u91 Z1585 91),Z5763,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2313,(R Z7108 u28 28),Z2313,Z2313⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5290,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨Z2560,Z7455,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z328 71),Z4422,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z5415,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6817,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2827,Z7661,Z2827,Z2827⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4615 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u91 Z1370 91),Z5685,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2078,Z6965,Z2078,Z2078⟩,(R u121 Z2963 121)⟩,⟨⟨Z758,Z4989,Z758,Z758⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5782,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7149,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3428⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4108,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5350,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u44 Z1827 44),Z6713,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2623,(R Z7510 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z344 7),Z4464,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,Z5572,Z1202,Z1202⟩,⟨(R u7 Z1987 7),(R Z6847 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2853,Z7718,Z2853,Z2853⟩⟩,⟨⟨Z623,Z4656,Z623,Z623⟩,⟨(R u91 Z1424 91),Z5707,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2140 44),Z7010,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z806 u76 76),(R Z5024 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5799 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z7232,Z2412,Z2412⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,Z5053,Z883,Z883⟩,⟨Z1735,Z5819,Z1735,Z1735⟩,⟨Z2454,(R Z7305 u116 116),Z2454,Z2454⟩⟩,⟨⟨Z285,Z4264,Z285,Z285⟩,⟨Z1075,(R Z5383 u107 107),Z1075,Z1075⟩,⟨(R (R Z1869 u108 108) u116 116),Z6752,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2672,Z7587,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z427 65),Z4546,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,Z5630,Z1228,Z1228⟩,⟨Z2033,Z6888,Z2033,Z2033⟩,⟨Z2877,(R Z7780 u116 116),Z2877,Z2877⟩⟩,⟨⟨Z680,Z4704,Z680,Z680⟩,⟨Z1553,Z5748,Z1553,Z1553⟩,⟨(R u44 Z2253 44),Z7081,(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,Z5266,Z908,Z908⟩,⟨Z1760,Z5839,Z1760,Z1760⟩,⟨(R u57 Z2521 57),Z7377,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4380,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5401,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1914,Z6773,Z1914,Z1914⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7624,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z483,Z4582,Z483,Z483⟩,⟨Z1296,Z5669,Z1296,Z1296⟩,⟨Z2062,(R Z6922 u28 28),Z2062,Z2062⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z723 7),Z4941,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1590 91),Z5769,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7122,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),Z5299,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1814,Z5859,Z1814,Z1814⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7474,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4434 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5547,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u110 Z1952 110),Z6822,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2832,Z7672,Z2832,Z2832⟩⟩,⟨⟨(R u12 Z551 12),Z4624,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u91 Z1375 91),Z5693,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2082,Z6981,Z2082,Z2082⟩,(R u57 Z3020 57)⟩,⟨⟨(R u12 Z771 12),Z5002,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1640,Z5786,Z1640,Z1640⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7160,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3445⟩⟩,⟨⟨⟨Z194,Z4120,Z194,Z194⟩,⟨Z1032,Z5362,Z1032,Z1032⟩,⟨Z1831,Z6717,Z1831,Z1831⟩,⟨(R Z2639 u179 179),Z7521,(R Z2639 u179 179),(R Z2639 u179 179)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4478 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1208 u20 20),Z5579,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1995 7),Z6857,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2857,(R Z7735 u28 28),Z2857,Z2857⟩⟩,⟨⟨Z635,Z4665,Z635,Z635⟩,⟨(R u84 Z1435 84),Z5711,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7025 u116 116),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z810 u76 76),Z5029,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5803 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2420,(R Z7254 u28 28),Z2420,Z2420⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z5038,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z5808 u107 107),Z1712,Z1712⟩,⟨Z2430,(R Z7276 u116 116),Z2430,Z2430⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4212,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z5372,Z1047,Z1047⟩,⟨(R u44 Z1836 44),Z6726,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2658,Z7533,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z369 71),Z4502,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1215 84),Z5606,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2012 71),Z6866,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2863,(R Z7748 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z651,Z4676,Z651,Z651⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5718 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2215 u171 171),Z7054,(R Z2215 u171 171),(R Z2215 u171 171)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),Z5233,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1744,Z5824,Z1744,Z1744⟩,⟨(R u110 Z2482 110),Z7337,(R u110 Z2482 110),(R u110 Z2482 110)⟩⟩,⟨⟨Z293,Z4286,Z293,Z293⟩,⟨Z1088,(R Z5388 u107 107),Z1088,Z1088⟩,⟨Z1877,Z6758,Z1877,Z1877⟩,⟨Z2683,(R Z7592 u28 28),Z2683,Z2683⟩⟩,⟨⟨Z440,Z4562,Z440,Z440⟩,⟨(R u57 Z1245 57),Z5649,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2045,Z6893,Z2045,Z2045⟩,⟨Z2897,(R Z7801 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u110 Z693 110),Z4721,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1563,(R Z5755 u107 107),Z1563,Z1563⟩,⟨(R u44 (R u12 Z2258 12) 44),Z7087,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z5277 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1776,Z5845,Z1776,Z1776⟩,⟨(R u121 Z2542 121),(R Z7413 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4404,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5407,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,Z6800,Z1923,Z1923⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7645 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4598 u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1322,(R Z5675 u107 107),Z1322,Z1322⟩,⟨Z2070,Z6940,Z2070,Z2070⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z740 71),Z4949,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1597 91),Z5775,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2332,(R Z7134 u28 28),Z2332,Z2332⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4080,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),Z5310,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1819,Z5866,Z1819,Z1819⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7487,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z4452,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5554 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1963,Z6833,Z1963,Z1963⟩,⟨Z2842,(R Z7691 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z4636,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u91 Z1389 91),Z5699,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2115 121),(R Z6993 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3045 121)⟩,⟨⟨Z782,Z5017,Z782,Z782⟩,⟨(R Z1657 u128 128),(R Z5791 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2401,(R Z7172 u116 116),Z2401,Z2401⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3608,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z5044,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1723,(R Z5812 u107 107),Z1723,Z1723⟩,⟨Z2443,Z7282,Z2443,Z2443⟩⟩,⟨⟨Z247,Z4232,Z247,Z247⟩,⟨Z1054,Z5376,Z1054,Z1054⟩,⟨Z1848,Z6733,Z1848,Z1848⟩,⟨(R Z2663 u116 116),(R Z7568 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4516,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),(R Z5617 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2019 71),Z6871,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2868,(R (R Z7757 u28 28) u116 116),Z2868,Z2868⟩⟩,⟨⟨Z657,Z4688,Z657,Z657⟩,⟨Z1487,Z5725,Z1487,Z1487⟩,⟨(R u44 (R u12 Z2246 12) 44),Z7067,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,Z3254⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z899,Z5253,Z899,Z899⟩,⟨Z1752,Z5830,Z1752,Z1752⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z7351 u116 116),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z297,Z4300,Z297,Z297⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5393,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1893,Z6765,Z1893,Z1893⟩,⟨(R Z2692 u20 20),Z7599,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u12 Z453 12),Z4572,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1271 121),Z5661,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2052,Z6898,Z2052,Z2052⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7825 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z707 7),Z4730,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1580 91),(R Z5759 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z7092,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R Z5284 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1788,Z5850,Z1788,Z1788⟩,⟨(R u121 Z2550 121),(R Z7447 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4414,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z5412,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,(R Z6808 u28 28),Z1931,Z1931⟩,⟨(R Z2771 u125 125),Z7654,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z493,(R Z4612 u107 107),Z493,Z493⟩,⟨(R Z1338 u122 122),(R Z5679 u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2075,Z6953,Z2075,Z2075⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z748 71),Z4975,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5779,Z1614,Z1614⟩,⟨(R Z2347 u125 125),Z7145,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4096,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5336,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1824,Z5870,Z1824,Z1824⟩,⟨Z2613,Z7503,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z4461,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1191,Z5562,Z1191,Z1191⟩,⟨(R u7 Z1981 7),(R Z6842 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2850,Z7706,Z2850,Z2850⟩⟩,⟨⟨Z609,Z4643,Z609,Z609⟩,⟨(R u91 Z1393 91),Z5703,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2128 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u91 Z3057 91) 121)⟩,⟨⟨Z800,(R Z5021 u107 107),Z800,Z800⟩,⟨(R u1 Z1666 1),(R Z5796 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2408,Z7209,Z2408,Z2408⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z5050,Z873,Z873⟩,⟨Z1731,(R Z5816 u107 107),Z1731,Z1731⟩,⟨Z2451,(R Z7297 u28 28),Z2451,Z2451⟩⟩,⟨⟨Z269,Z4245,Z269,Z269⟩,⟨Z1072,Z5380,Z1072,Z1072⟩,⟨(R Z1866 u108 108),Z6742,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2668,Z7577,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z421 65),Z4540,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),Z5626,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2030,Z6885,Z2030,Z2030⟩,⟨Z2874,(R Z7767 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4700,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5739,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2250 44),Z7076,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),Z5262,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1757,Z5835,Z1757,Z1757⟩,⟨(R u57 Z2515 57),Z7364,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4307,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5398,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1903,(R Z6769 u28 28),Z1903,Z1903⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7620,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z472,Z4578,Z472,Z472⟩,⟨(R u121 Z1279 121),Z5666,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,Z6917,Z2057,Z2057⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u7 Z719 7),(R Z4928 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1586 91),Z5764,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7112,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),Z5293,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1794,Z5856,Z1794,Z1794⟩,⟨Z2570,Z7458,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z329 71),Z4428,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5417,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6818,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2828,Z7667,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z547 12),(R Z4616 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u91 Z1372 91),Z5689,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2079,(R Z6972 u28 28),Z2079,Z2079⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z761,Z4996,Z761,Z761⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5783,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7150 u116 116),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4112,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1023,Z5355,Z1023,Z1023⟩,⟨Z1828,Z6714,Z1828,Z1828⟩,⟨Z2632,Z7511,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z361 71),Z4466,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),Z5574,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1990 7),Z6849,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2854,Z7720,Z2854,Z2854⟩⟩,⟨⟨Z625,Z4658,Z625,Z625⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5708 u107 107),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u44 Z2151 44),Z7017,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z807 u76 76),(R Z5025 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5800 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,Z7242,Z2413,Z2413⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z5054,Z884,Z884⟩,⟨Z1736,Z5820,Z1736,Z1736⟩,⟨(R u44 Z2459 44),Z7314,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z287,Z4268,Z287,Z287⟩,⟨Z1076,(R Z5384 u107 107),Z1076,Z1076⟩,⟨(R (R Z1870 u108 108) u116 116),Z6753,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2674,(R Z7588 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z428 65),Z4548,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1232,Z5636,Z1232,Z1232⟩,⟨Z2036,Z6889,Z2036,Z2036⟩,⟨Z2878,Z7782,Z2878,Z2878⟩⟩,⟨⟨(R u110 Z682 110),Z4708,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1555,Z5750,Z1555,Z1555⟩,⟨(R u44 Z2254 44),Z7083,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R Z5268 u107 107),Z909,Z909⟩,⟨Z1763,Z5840,Z1763,Z1763⟩,⟨(R u57 Z2522 57),Z7383,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4384,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5402,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1919,(R Z6783 u28 28),Z1919,Z1919⟩,⟨(R (R Z2745 u61 61) u181 181),(R Z7633 u28 28),(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨Z485,Z4583,Z485,Z485⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5670,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2064,Z6926,Z2064,Z2064⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z725 7),(R Z4943 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u91 Z1591 91),Z5770,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u110 Z2323 110),(R Z7128 u28 28),(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4060,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1002 84),Z5301,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1815 u107 107),Z5860,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7476,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z333 71),Z4440,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z5549,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1954,Z6823,Z1954,Z1954⟩,⟨Z2834,Z7673,Z2834,Z2834⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z4625,(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u91 Z1377 91),Z5695,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2083,(R Z6982 u28 28),Z2083,Z2083⟩,(R u57 Z3021 57)⟩,⟨⟨Z772,Z5010,Z772,Z772⟩,⟨Z1649,Z5787,Z1649,Z1649⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7162,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4192,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,Z5363,Z1038,Z1038⟩,⟨(R u44 Z1832 44),Z6719,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2651,(R Z7525 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z365 71),Z4488,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),Z5582,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1996 7),Z6858,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2858,(R (R Z7739 u28 28) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z637,Z4666,Z637,Z637⟩,⟨(R u84 Z1438 84),Z5712,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2194 44),Z7038,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z811,Z5032,Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5804 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2423,(R (R Z7255 u28 28) u116 116),Z2423,Z2423⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z5039,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1717,(R Z5809 u107 107),Z1717,Z1717⟩,⟨Z2435,Z7278,Z2435,Z2435⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4216,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5373 u107 107),Z1049,Z1049⟩,⟨Z1837,Z6728,Z1837,Z1837⟩,⟨(R Z2660 u116 116),Z7546,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4506,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1217,(R Z5608 u107 107),Z1217,Z1217⟩,⟨(R u71 Z2013 71),(R Z6867 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2864,(R Z7753 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z652,Z4682,Z652,Z652⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5720 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u44 Z2243 44),Z7056,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z892 84),Z5239,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1746,Z5825,Z1746,Z1746⟩,⟨(R u110 Z2484 110),Z7342,(R u110 Z2484 110),(R u110 Z2484 110)⟩⟩,⟨⟨Z294,Z4288,Z294,Z294⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5389 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1879,Z6761,Z1879,Z1879⟩,⟨(R Z2689 u20 20),(R Z7594 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z446,Z4564,Z446,Z446⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5650,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2047,Z6894,Z2047,Z2047⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7810 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u110 Z696 110),Z4722,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R Z1574 u27 27),(R Z5756 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u44 Z2259 44),Z7088,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3818,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5280 u107 107),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1779,Z5847,Z1779,Z1779⟩,⟨(R u121 Z2544 121),Z7417,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4408,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5408,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,Z6803,Z1924,Z1924⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7646 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4600 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1328,(R Z5676 u107 107),Z1328,Z1328⟩,⟨Z2072,Z6943,Z2072,Z2072⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z742 71),Z4950,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1598 91),Z5776,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2334,(R (R Z7135 u28 28) u116 116),Z2334,Z2334⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4084,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),Z5312,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u44 Z1820 44),Z5867,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7491 u28 28),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z4456,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z5555 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u110 Z1965 110),Z6836,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2847,(R Z7694 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z4640,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u91 Z1390 91),Z5700,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2117 121),(R Z6995 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3046 121)⟩,⟨⟨Z787,Z5018,Z787,Z787⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5793 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2402,Z7182,Z2402,Z2402⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3609,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,Z5045,Z859,Z859⟩,⟨Z1724,(R Z5813 u107 107),Z1724,Z1724⟩,⟨(R Z2448 u107 107),(R Z7292 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨Z265,Z4236,Z265,Z265⟩,⟨Z1058,Z5377,Z1058,Z1058⟩,⟨Z1851,(R Z6738 u28 28),Z1851,Z1851⟩,⟨(R Z2664 u116 116),Z7570,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R Z5618 u107 107),Z1222,Z1222⟩,⟨(R u71 Z2021 71),Z6873,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2869,(R Z7758 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z663,Z4692,Z663,Z663⟩,⟨Z1490,Z5730,Z1490,Z1490⟩,⟨(R u44 Z2247 44),Z7068,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z5256,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1753,Z5832,Z1753,Z1753⟩,⟨Z2507,Z7352,Z2507,Z2507⟩⟩,⟨⟨Z298,Z4304,Z298,Z298⟩,⟨Z1103,Z5395,Z1103,Z1103⟩,⟨Z1894,Z6766,Z1894,Z1894⟩,⟨Z2719,Z7606,Z2719,Z2719⟩⟩,⟨⟨(R u12 Z456 12),Z4573,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5663 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2053,(R Z6899 u116 116),Z2053,Z2053⟩,⟨Z2914,(R Z7832 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z713 7),Z4732,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1583,(R Z5760 u107 107),Z1583,Z1583⟩,⟨Z2295,(R Z7097 u28 28),Z2295,Z2295⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5285,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1789,Z5852,Z1789,Z1789⟩,⟨(R u121 Z2551 121),(R Z7450 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4415,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z5413,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,Z6812,Z1937,Z1937⟩,⟨Z2825,Z7659,Z2825,Z2825⟩⟩,⟨⟨(R Z519 u27 27),(R Z4613 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5680,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2076,(R Z6957 u116 116),Z2076,Z2076⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z749 71),Z4977,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5780,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7146,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4100,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5338,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1825,Z5871,Z1825,Z1825⟩,⟨Z2619,Z7505,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z342 7),Z4462,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1196,Z5564,Z1196,Z1196⟩,⟨(R u7 Z1984 7),(R Z6845 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2851,Z7712,Z2851,Z2851⟩⟩,⟨⟨Z620,Z4644,Z620,Z620⟩,⟨(R u91 Z1421 91),Z5704,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2131 u107 107),(R Z7000 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨Z804,(R Z5022 u107 107),Z804,Z804⟩,⟨(R u1 Z1672 1),(R Z5797 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2409,(R Z7217 u28 28),Z2409,Z2409⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,Z5051,Z881,Z881⟩,⟨Z1732,Z5817,Z1732,Z1732⟩,⟨(R Z2452 u107 107),Z7301,(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨Z270,Z4246,Z270,Z270⟩,⟨Z1073,Z5381,Z1073,Z1073⟩,⟨(R Z1867 u116 116),Z6748,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2669,(R Z7578 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z422 65),Z4544,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1226 84),Z5627,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2031,Z6886,Z2031,Z2031⟩,⟨Z2875,Z7770,Z2875,Z2875⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4701,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5741,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z7077,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨Z35,Z3694,Z35,Z35⟩,⟨(R u84 Z905 84),Z5263,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1758,Z5837,Z1758,Z1758⟩,⟨(R u57 Z2516 57),(R Z7368 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4308,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1125 u118 118),Z5399,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1905,Z6771,Z1905,Z1905⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7621 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z473,Z4580,Z473,Z473⟩,⟨(R u121 Z1280 121),Z5667,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2059,Z6918,Z2059,Z2059⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4930,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1588,Z5766,Z1588,Z1588⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7117,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),Z5294,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1797,Z5857,Z1797,Z1797⟩,⟨Z2576,Z7465,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z330 71),Z4430,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5519,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6819 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2829,Z7668,Z2829,Z2829⟩⟩,⟨⟨(R u12 Z548 12),(R Z4617 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u91 Z1373 91),Z5691,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2080,Z6976,Z2080,Z2080⟩,Z3018⟩,⟨⟨Z762,Z5000,Z762,Z762⟩,⟨Z1637,Z5784,Z1637,Z1637⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7152,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3441⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4115,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1027,Z5359,Z1027,Z1027⟩,⟨(R u44 Z1829 44),Z6715,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2634 u179 179),Z7516,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z362 71),Z4474,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),Z5575,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1992 7),Z6850,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2855,(R Z7721 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z628,Z4660,Z628,Z628⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5709,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7019,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z808,(R Z5027 u107 107),Z808,Z808⟩,⟨(R u65 Z1695 65),(R Z5801 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2415,Z7247,Z2415,Z2415⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),Z5056,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1738,Z5821,Z1738,Z1738⟩,⟨Z2463,(R Z7322 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z289,Z4272,Z289,Z289⟩,⟨Z1077,(R Z5385 u107 107),Z1077,Z1077⟩,⟨Z1871,(R Z6754 u28 28),Z1871,Z1871⟩,⟨Z2677,(R Z7589 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z430 65),(R Z4554 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5641,Z1235,Z1235⟩,⟨Z2041,Z6890,Z2041,Z2041⟩,⟨Z2884,Z7784,Z2884,Z2884⟩⟩,⟨⟨(R u110 Z685 110),Z4712,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1556,Z5752,Z1556,Z1556⟩,⟨(R u44 (R u12 Z2255 12) 44),Z7084,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z5270,Z910,Z910⟩,⟨Z1764,Z5841,Z1764,Z1764⟩,⟨(R u121 Z2535 121),Z7385,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4392,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1129,Z5403,Z1129,Z1129⟩,⟨Z1920,Z6787,Z1920,Z1920⟩,⟨Z2757,Z7637,Z2757,Z2757⟩⟩,⟨⟨Z486,Z4584,Z486,Z486⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5671,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2067,Z6932,Z2067,Z2067⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z733 71),Z4944,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u91 Z1592 91),Z5771,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u110 Z2325 110),(R Z7130 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),Z5305,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1816 u107 107),Z5861,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7477 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z334,Z4446,Z334,Z334⟩,⟨(R u71 Z1169 71),(R Z5551 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u110 Z1955 110),Z6824,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2836,Z7675,Z2836,Z2836⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z4628,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u91 Z1384 91),Z5696,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2086 57),Z6986,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3029 57)⟩,⟨⟨Z773,(R Z5012 u107 107),Z773,Z773⟩,⟨(R (R Z1654 u94 94) u128 128),Z5788,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7165 u116 116),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3447⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4200,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1041,(R Z5364 u107 107),Z1041,Z1041⟩,⟨(R u44 Z1833 44),Z6720,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2652,(R Z7526 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z366 71),Z4491,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,Z5583,Z1210,Z1210⟩,⟨(R u7 Z1997 7),(R Z6861 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2859,(R Z7742 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z644,Z4667,Z644,Z644⟩,⟨Z1447,Z5713,Z1447,Z1447⟩,⟨(R u44 Z2196 44),(R Z7043 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3211⟩,⟨⟨(R u1 Z814 1),Z5034,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5805 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2425,Z7259,Z2425,Z2425⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z5040,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,(R Z5810 u107 107),Z1718,Z1718⟩,⟨Z2437,Z7280,Z2437,Z2437⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4224,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z5374,Z1051,Z1051⟩,⟨(R u44 Z1838 44),Z6730,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2661 u116 116),Z7552,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z387,Z4508,Z387,Z387⟩,⟨(R u84 Z1219 84),Z5613,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2016 71),Z6868,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2865,(R Z7754 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z653,Z4684,Z653,Z653⟩,⟨Z1484,(R Z5722 u107 107),Z1484,Z1484⟩,⟨(R u44 Z2244 44),(R Z7058 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z894 84),Z5245,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1749,Z5826,Z1749,Z1749⟩,⟨Z2489,(R Z7343 u28 28),Z2489,Z2489⟩⟩,⟨⟨Z295,Z4292,Z295,Z295⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5390,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1885,(R Z6762 u116 116),Z1885,Z1885⟩,⟨(R Z2690 u20 20),(R (R Z7595 u28 28) u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z450,Z4568,Z450,Z450⟩,⟨(R u121 Z1268 121),Z5652,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2050,Z6895,Z2050,Z2050⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7821 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z699 u94 94),Z4724,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1578 u27 27),(R Z5757 u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z7089,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5281 u107 107),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1782,Z5848,Z1782,Z1782⟩,⟨(R u121 Z2547 121),Z7428,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4412,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5409,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,Z6805,Z1925,Z1925⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7649 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z491,(R Z4602 u107 107),Z491,Z491⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5677 u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2073,(R Z6949 u28 28),Z2073,Z2073⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z745 71),Z4951,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1603,Z5777,Z1603,Z1603⟩,⟨Z2336,(R Z7136 u28 28),Z2336,Z2336⟩,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4088 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5331 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1821,Z5868,Z1821,Z1821⟩,⟨(R (R Z2611 u118 118) u122 122),Z7495,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z4458,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,(R Z5557 u107 107),Z1182,Z1182⟩,⟨(R Z1973 u118 118),Z6838,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2848,(R (R Z7695 u28 28) u116 116),Z2848,Z2848⟩⟩,⟨⟨Z599,Z4641,Z599,Z599⟩,⟨(R u91 Z1391 91),Z5701,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2119 121),(R Z6996 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨Z794,Z5019,Z794,Z794⟩,⟨Z1659,(R Z5794 u107 107),Z1659,Z1659⟩,⟨Z2404,(R Z7192 u28 28),Z2404,Z2404⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3610,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z5046,Z864,Z864⟩,⟨Z1726,(R Z5814 u107 107),Z1726,Z1726⟩,⟨(R Z2449 u107 107),Z7293,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨Z267,Z4240,Z267,Z267⟩,⟨Z1067,Z5378,Z1067,Z1067⟩,⟨Z1857,Z6740,Z1857,Z1857⟩,⟨Z2665,Z7571,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z415 65),Z4528,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1223,(R Z5619 u107 107),Z1223,Z1223⟩,⟨(R u71 Z2022 71),(R Z6876 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2872,(R (R Z7761 u28 28) u116 116),Z2872,Z2872⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4696,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5736,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u44 Z2248 44),Z7070,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z5257,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1754,Z5833,Z1754,Z1754⟩,⟨(R u57 Z2509 57),(R Z7356 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4305,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,Z5396,Z1105,Z1105⟩,⟨Z1897,Z6767,Z1897,Z1897⟩,⟨Z2731,Z7612,Z2731,Z2731⟩⟩,⟨⟨Z457,Z4575,Z457,Z457⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5664,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2055,Z6900,Z2055,Z2055⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7841,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4921,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u91 Z1584 91),Z5761,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2310,Z7101,Z2310,Z2310⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),Z5287,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1790,Z5854,Z1790,Z1790⟩,⟨Z2556,(R (R Z7451 u28 28) u116 116),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z326 71),Z4416,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z5414,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6815,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2826,Z7660,Z2826,Z2826⟩⟩,⟨⟨(R u91 Z531 91),(R Z4614 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5683,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2077,(R Z6961 u28 28),Z2077,Z2077⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z751 71),Z4986,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5781,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7147,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3427⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,⟨(R (R u84 Z1021 84) u116 116),Z5344,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z1826 44),Z5872,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2620,Z7506,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z343 7),Z4463,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,Z5570,Z1197,Z1197⟩,⟨(R u7 Z1986 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2852,Z7717,Z2852,Z2852⟩⟩,⟨⟨Z621,Z4652,Z621,Z621⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5705,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2136,Z7003,Z2136,Z2136⟩,Z3071⟩,⟨⟨(R Z805 u76 76),(R Z5023 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1689 65),(R Z5798 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2411,Z7221,Z2411,Z2411⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,Z5052,Z882,Z882⟩,⟨Z1734,Z5818,Z1734,Z1734⟩,⟨(R Z2453 u107 107),Z7304,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z271,Z4248,Z271,Z271⟩,⟨Z1074,(R Z5382 u107 107),Z1074,Z1074⟩,⟨(R (R Z1868 u108 108) u116 116),Z6749,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2671,Z7582,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z424 65),Z4545,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1227 84),Z5628,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2032,Z6887,Z2032,Z2032⟩,⟨Z2876,Z7776,Z2876,Z2876⟩⟩,⟨⟨Z679,Z4702,Z679,Z679⟩,⟨(R Z1499 u125 125),Z5745,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z7079,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z5264,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1759,Z5838,Z1759,Z1759⟩,⟨(R u57 Z2518 57),Z7371,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4372,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5400,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1911,Z6772,Z1911,Z1911⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7622,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z476,Z4581,Z476,Z476⟩,⟨Z1288,Z5668,Z1288,Z1288⟩,⟨Z2061,Z6920,Z2061,Z2061⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4935,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1589,Z5768,Z1589,Z1589⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7118 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3966,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z999 84),Z5296,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1813 u107 107),Z5858,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7468,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z331 71),Z4432,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5540,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1951,Z6820,Z1951,Z1951⟩,⟨Z2830,(R Z7671 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z4621,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R u91 Z1374 91),Z5692,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2081,(R Z6980 u116 116),Z2081,Z2081⟩,(R u57 Z3019 57)⟩,⟨⟨(R u12 Z770 12),Z5001,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1638,Z5785,Z1638,Z1638⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7158,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3443⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4116,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1030,Z5361,Z1030,Z1030⟩,⟨Z1830,Z6716,Z1830,Z1830⟩,⟨(R Z2635 u179 179),(R Z7520 u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u71 Z363 71),Z4476,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),Z5576,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1993 7),Z6856,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2856,Z7722,Z2856,Z2856⟩⟩,⟨⟨Z631,Z4664,Z631,Z631⟩,⟨(R u84 Z1431 84),Z5710,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u110 Z2180 110),Z7022,(R u110 Z2180 110),(R u110 Z2180 110)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z809 u76 76),(R Z5028 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5802 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2417,(R Z7251 u28 28),Z2417,Z2417⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),Z5198,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1740,Z5822,Z1740,Z1740⟩,⟨(R u44 Z2472 44),Z7326,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z290,Z4276,Z290,Z290⟩,⟨Z1079,(R Z5386 u107 107),Z1079,Z1079⟩,⟨Z1873,Z6756,Z1873,Z1873⟩,⟨Z2678,(R Z7590 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z431 65),(R Z4556 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z5645,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2042,(R Z6891 u28 28),Z2042,Z2042⟩,⟨Z2885,(R Z7785 u116 116),Z2885,Z2885⟩⟩,⟨⟨Z689,Z4713,Z689,Z689⟩,⟨Z1557,(R Z5753 u107 107),Z1557,Z1557⟩,⟨(R u44 Z2256 44),(R Z7085 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,Z5273,Z915,Z915⟩,⟨Z1770,Z5842,Z1770,Z1770⟩,⟨(R u121 Z2538 121),(R Z7386 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4396,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5405,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1921,Z6794,Z1921,Z1921⟩,⟨Z2758,(R Z7641 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R Z487 u76 76),(R Z4594 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5673 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2068,Z6934,Z2068,Z2068⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z736 71),Z4946,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1594,Z5772,Z1594,Z1594⟩,⟨(R u110 Z2326 110),(R Z7131 u28 28),(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4072,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),Z5308,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1817 u107 107),Z5862,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2596,Z7478,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z335 7),Z4448,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5552 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1957,Z6826,Z1957,Z1957⟩,⟨Z2839,(R Z7676 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u12 Z557 12),Z4632,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u91 Z1386 91),Z5697,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u57 Z2089 57),(R Z6990 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3030 57)⟩,⟨⟨Z774,Z5015,Z774,Z774⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5789 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7166,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4204,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5366,Z1044,Z1044⟩,⟨Z1834,Z6724,Z1834,Z1834⟩,⟨Z2656,(R Z7528 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z367 71),Z4494,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,Z5584,Z1212,Z1212⟩,⟨(R u71 Z2007 71),Z6863,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2860,(R Z7743 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z647,Z4668,Z647,Z647⟩,⟨Z1461,Z5715,Z1461,Z1461⟩,⟨(R u44 Z2198 44),Z7047,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3228⟩,⟨⟨(R u1 Z817 1),Z5036,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5806 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2426,Z7266,Z2426,Z2426⟩,Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32979 ok32979)
