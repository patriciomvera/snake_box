import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s35718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 7305766418486741418004) (lf 57349)) (node (lf 106113677910173) (lf 1117002666804314136) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819292335) (lf 8412724209487914467392) (lf 12819292335) (lf 12819292335)) (node (lf 1576312652513787934) (lf 130852890460196) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 352267) (lf 900805696441352220) (lf 8191237156723686408214) (lf 352267)) (node (lf 12416508069) (lf 8855337961075482624028) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520195) (lf 123159932829780) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 114362497499206) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1812127763) (lf 131953878499339) (lf 999900283084193824) (lf 1812127763)) (node (lf 12819243183) (lf 1053967668673806380) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920055308) (lf 1103463281693196296) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1728691) (lf 7969759126551875895304) (lf 1728691) (lf 1728691))) (node (node (lf 981871590655615122) (lf 1080989262411497483) (lf 7969849220534656024624) (lf 981871590655615122)) (node (lf 101717107957911) (lf 1117021362663129142) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609906933904) (lf 1103472078725873686) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3211553) (lf 7305676342096147333132) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3457393) (lf 7305604289999667413014) (lf 1597575)) (node (lf 2886000675) (lf 15705260056) (lf 2886000675) (lf 2886000675)) (node (lf 106115557105825) (lf 981896882375196744) (lf 106115557105825) (lf 106115557105825)) (node (lf 1826975) (lf 104465013653546) (lf 1826975) (lf 1826975))) (node (node (lf 112711552966797) (lf 918828887084204043) (lf 7674566195271317061658) (lf 112711552966797)) (node (lf 10994466657705893576714) (lf 1080983767806246940) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436416069) (lf 1117019159478976596) (lf 5436416069) (lf 5436416069)) (node (lf 7584129097) (lf 828739306377019400) (lf 7584129097) (lf 7584129097))) (node (node (lf 46732801122309) (lf 119860189790219) (lf 7969759141945038684196) (lf 46732801122309)) (node (lf 11879702701) (lf 981890283963154484) (lf 11879702701) (lf 11879702701)) (node (lf 5436465227) (lf 1103496267042521096) (lf 5436465227) (lf 5436465227)) (node (lf 1949886) (lf 7969876220142187741192) (lf 1949886) (lf 1949886))) (node (node (lf 121506840682651) (lf 102265050595352) (lf 909835988728627270) (lf 121506840682651)) (node (lf 16711622839) (lf 1080976073238118476) (lf 16711622839) (lf 16711622839)) (node (lf 14967054487) (lf 1103512760656707606) (lf 14967054487) (lf 14967054487)) (node (lf 3506477) (lf 7674737324360576057356) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000343173) (lf 85770966892568) (lf 7453223278585886048278) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 136355146301464) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 8486511190180933402696) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 111062486171696) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302663) (lf 918833285130780683) (lf 7305703371390492999706) (lf 1302663)) (node (lf 26941055131685) (lf 9150666010240467468316) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502109321) (lf 136355147104376) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194347) (lf 6124994647185017716744) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256632915856606773254) (lf 125353386082388) (lf 8781623046772594769956) (lf 10256632915856606773254)) (node (lf 8855301943827497320592) (lf 119858847711284) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714443) (lf 134702523580428) (lf 16040714443) (lf 16040714443)) (node (lf 3211529) (lf 6051207673089068548108) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 1116987273641295896) (lf 8781623061066245931070) (lf 8117414155484147122316)) (node (lf 855787295844221082) (lf 1035953271103864932) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526426865689) (lf 96767761055776) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162431) (lf 7231817312605183361044) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1237127) (lf 123154362794008) (lf 7231916392896497319958) (lf 1237127)) (node (lf 8412526040113556504708) (lf 1026922980091658268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 1117004865827668044) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007331) (lf 15973417070) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436088337) (lf 100064618512438) (lf 828752502127362080) (lf 5436088337)) (node (lf 103915460010125) (lf 9150485875051465343020) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314800843) (lf 9150666049822886068324) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 7305631303900850290696) (lf 1974385) (lf 1974385))) (node (node (lf 10330573015638421454856) (lf 136354072559627) (lf 855785095679164458) (lf 10330573015638421454856)) (node (lf 103916265447603) (lf 9150593965840568942644) (lf 103916265447603) (lf 103916265447603)) (node (lf 132505178595529) (lf 1103473178103300116) (lf 132505178595529) (lf 132505178595529)) (node (lf 3211543) (lf 7674539165976971395084) (lf 3211543) (lf 3211543))) (node (node (lf 10671579287) (lf 131953878499352) (lf 8191327255104513048646) (lf 10671579287)) (node (lf 11732417495893667069982) (lf 8412634137495366893632) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066907) (lf 1103473179177041956) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342663) (lf 828753600833699860) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 7674728321559367811092) (lf 155659)) (node (lf 123705863938193) (lf 128656551280664) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356162593) (lf 9150593972437638709312) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195679) (lf 1103486373450989606) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 80999653353768227677749252) (lf 1008892084880637963) (lf 8191246163922941165590) (lf 80999653353768227677749252)) (node (lf 12416508041) (lf 8855355975473992138780) (lf 12416508041) (lf 12416508041)) (node (lf 15503777987) (lf 136354072559700) (lf 15503777987) (lf 15503777987)) (node (lf 130857387704518) (lf 1103496271471706186) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 14161191059) (lf 105562176651328) (lf 8191237162221244547104) (lf 14161191059)) (node (lf 16040452267) (lf 1117021361992040492) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849541) (lf 1103469878763061256) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007221) (lf 855785093397463048) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236565) (lf 128658296324107) (lf 7453376415266868084784) (lf 18143888236565)) (node (lf 105015642841239) (lf 1026926280639807552) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728659) (lf 93468555034646) (lf 1728659) (lf 1728659)) (node (lf 3309861) (lf 7305703363693911605260) (lf 3309861) (lf 3309861)))) (node (node (node (lf 873787397950718084) (lf 3375481) (lf 6272613643467817746454) (lf 873787397950718084)) (node (lf 15235063971) (lf 1035951066443415576) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305052832) (lf 1026930672914825288) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 53332689952801) (lf 1103500667370799146) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 918828892453732493) (lf 1008900880973791243) (lf 7453223280784909303834) (lf 918828892453732493)) (node (lf 102815948431523) (lf 1053965468576776220) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973352521) (lf 1026943874973335648) (lf 5973352521) (lf 5973352521)) (node (lf 1621361844068073544) (lf 5682263782215928414216) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 99516339626117) (lf 128656283328584) (lf 891813892295540772) (lf 99516339626117)) (node (lf 16174686383) (lf 9150449850652492824628) (lf 16174686383) (lf 16174686383)) (node (lf 5302214727) (lf 1103512759717183496) (lf 5302214727) (lf 5302214727)) (node (lf 3187075) (lf 7674737322161552801800) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 119857236639768) (lf 1071965575314260038) (lf 103914386186381)) (node (lf 16711688377) (lf 125356808634452) (lf 16711688377) (lf 16711688377)) (node (lf 14966907031) (lf 93468823470106) (lf 14966907031) (lf 14966907031)) (node (lf 3260721) (lf 7969930265536739541004) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074117765) (lf 98965106622488) (lf 828753600967917590) (lf 11074117765)) (node (lf 125905692565667) (lf 8855211860285916020764) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 1053967670552854600) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 118759067680816) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1695903) (lf 119858847449099) (lf 936849887898239002) (lf 1695903)) (node (lf 1351106279510458404) (lf 8855247897879028072492) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 972888033719779464) (lf 8855464099248444571744) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192058063) (lf 7305586267904576503816) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 819742003734659206) (lf 15704580180) (lf 855785095410728998) (lf 819742003734659206)) (node (lf 12148170899) (lf 128654940733492) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1103492968776024076) (lf 1712209) (lf 1712209)) (node (lf 3326217) (lf 828744804203675660) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 1035926877187244056) (lf 8191246189211708604484) (lf 2214846487)) (node (lf 12953559227) (lf 128658297012326) (lf 12953559227) (lf 12953559227)) (node (lf 66526426767385) (lf 1103489671583268896) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408193) (lf 7969687075554907602964) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852209157) (lf 126452897726488) (lf 7969786155846221561878) (lf 40133852209157)) (node (lf 10846928735012479320070) (lf 7379562406379015110684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 918844288368394372) (lf 8486511192379956658252) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 1103496270666399806) (lf 1876069) (lf 1876069))) (node (node (lf 11879456909) (lf 1080963975187660854) (lf 7305658338692754096160) (lf 11879456909)) (node (lf 846771849111306380) (lf 128654403862572) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1053962173398221003) (lf 1117024664687673456) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1657386792661942320) (lf 828752500516749320) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10404098780955983101962) (lf 1035951066443415563) (lf 7969849217236121141290) (lf 10404098780955983101962)) (node (lf 103916265447589) (lf 9150611980239078457396) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912724066449) (lf 12349243412) (lf 114912724066449) (lf 114912724066449)) (node (lf 3408153) (lf 7231844329804901122060) (lf 3408153) (lf 3408153))) (node (node (lf 14966579351) (lf 1026926274868150296) (lf 8191291228506517274698) (lf 14966579351)) (node (lf 106115691405487) (lf 1008911876090396736) (lf 106115691405487) (lf 106115691405487)) (node (lf 999920078253867162) (lf 12349374500) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440973) (lf 828755799856988180) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 7969885233938512265236) (lf 548899)) (node (lf 1008894837821505680) (lf 123151745450008) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691421881) (lf 9150611986836148224064) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101321423) (lf 114360350015526) (lf 15101321423) (lf 15101321423))) (node (node (lf 95117487743109) (lf 128653329661963) (lf 8191264178321450680342) (lf 95117487743109)) (node (lf 12416589961) (lf 1026906483659014172) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453701) (lf 1080987063388209236) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071983720075411622) (lf 118761215164496) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013756563) (lf 1008911876090232843) (lf 8191246169420499304480) (lf 12013756563)) (node (lf 1450033) (lf 119859251150900) (lf 1450033) (lf 1450033)) (node (lf 121510062301325) (lf 1103478674856214536) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712106168) (lf 936849886690279432) (lf 16712106168) (lf 16712106168))) (node (node (lf 10477894764999764770828) (lf 1117019160485757030) (lf 7969903263730184568880) (lf 10477894764999764770828)) (node (lf 855785096552530070) (lf 109963645714504) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 186922882998340) (lf 1103486372377247766) (lf 186922882998340) (lf 186922882998340)) (node (lf 3260711) (lf 936849886958714892) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 7305631311597431685142) (lf 2483101701)) (node (lf 12013887651) (lf 1035953265466703896) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1117002666804412488) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 134702523875376) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 253963) (lf 1080958476085461003) (lf 6494019610548032061466) (lf 253963)) (node (lf 129205167055019) (lf 1053967667600064540) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912455614661) (lf 1035953273251348580) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411765419) (lf 7010429355525432049672) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 98966046916740) (lf 1026932871938015243) (lf 7674728330355460833316) (lf 98966046916740)) (node (lf 16174686381) (lf 8412616116499787612212) (lf 16174686381) (lf 16174686381)) (node (lf 7449731143) (lf 87970325725196) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 7969930263337716285448) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638221) (lf 128653329661976) (lf 1071975470918910040) (lf 103914654638221)) (node (lf 105016045559963) (lf 123159933567072) (lf 105016045559963) (lf 105016045559963)) (node (lf 122060287819926) (lf 1103490770692259866) (lf 122060287819926) (lf 122060287819926)) (node (lf 3424565) (lf 6272568606372032331796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 105562176487448) (lf 8781397859094644441110) (lf 13221798021)) (node (lf 15369347237) (lf 8412526031313100505116) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 8855473093253559795784) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976446263456) (lf 134703329247300) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1140957193) (lf 1035926879402246196) (lf 7453376403172240179226) (lf 1140957193)) (node (lf 97318390292645) (lf 1026922981165400108) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175202411205714526218) (lf 9150621011627589025888) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040943847) (lf 6272586614173472079880) (lf 16040943847) (lf 16040943847))) (node (node (lf 18143619768329) (lf 123159933149280) (lf 7674737338654227218470) (lf 18143619768329)) (node (lf 12550824099) (lf 1035947773143072820) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192777) (lf 118756651761676) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162383) (lf 7674521151578461880332) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 105565599039512) (lf 8781623064364780814404) (lf 4228112411)) (node (lf 12953559221) (lf 136355146842232) (lf 12953559221) (lf 12953559221)) (node (lf 136904298930377) (lf 1103492970118201376) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522881) (lf 7231844334202947633172) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205143286557491204) (lf 136348502523928) (lf 936849887629803542) (lf 9740205143286557491204)) (node (lf 12282290339) (lf 8486367050803601473564) (lf 12282290339) (lf 12282290339)) (node (lf 1026932878649892996) (lf 1053967670821290060) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134155788370116) (lf 1103490773510832196) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 14026940553) (lf 105565599039499) (lf 7305676353091263610912) (lf 14026940553)) (node (lf 4228259887) (lf 1026940573351444524) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 16443015204) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 828753600028393480) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 102814874558611) (lf 1117015860944044043) (lf 7674737340853250474026) (lf 102814874558611)) (node (lf 9002839869819446395028) (lf 1080992565509881908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353737) (lf 1103492969312894996) (lf 132506252353737) (lf 132506252353737)) (node (lf 3195163) (lf 7969714092754625363980) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293663) (lf 1116998268757737496) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691372703) (lf 1080969471202066496) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305051) (lf 107763145932836) (lf 15101305051) (lf 15101305051)) (node (lf 3342673) (lf 7305703368091958116372) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 7969903248337021779988) (lf 1335429)) (node (lf 1008911880453062800) (lf 131948912214040) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691389089) (lf 1080992566315188288) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070879) (lf 130853024677926) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552868493) (lf 810742494416699403) (lf 828750302701420570) (lf 112711552868493)) (node (lf 101166211170440) (lf 1116978477548601372) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120453641) (lf 1080989262411497556) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121098343) (lf 1103512765085892696) (lf 8121098343) (lf 8121098343))) (node (node (lf 29139004497941) (lf 1116998269764829248) (lf 8781623044573571514400) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 1080966177230815284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990906280989769868) (lf 1103489669972656136) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1810621) (lf 7305766411889671651336) (lf 1810621) (lf 1810621))) (node (node (lf 1279039888305586188) (lf 136355146301451) (lf 891817192172601406) (lf 1279039888305586188)) (node (lf 106115288719541) (lf 128656283746376) (lf 106115288719541) (lf 106115288719541)) (node (lf 1531272257522401300) (lf 1103496267982045206) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195179) (lf 7305793435686459179020) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 6272631657866327261206) (lf 4630618117)) (node (lf 55528894275619) (lf 128658296324120) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 128657491820616) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 1103489672657010736) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1187975) (lf 102266661404683) (lf 7453250302382673575962) (lf 1187975)) (node (lf 1053944579064430763) (lf 8855473069064303984668) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912455614601) (lf 128658297274470) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857655943338) (lf 7674512142180183867400) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 30238247673875) (lf 1117004865827602443) (lf 8191246171619522560036) (lf 30238247673875)) (node (lf 12953460881) (lf 9150485879449511854132) (lf 12953460881) (lf 12953460881)) (node (lf 14966989007) (lf 1103475376589717516) (lf 14966989007) (lf 14966989007)) (node (lf 3482023) (lf 7453151215494289850380) (lf 3482023) (lf 3482023))) (node (node (lf 6936696433977169445004) (lf 94563637493784) (lf 7969885257028256448574) (lf 6936696433977169445004)) (node (lf 105015911276699) (lf 131956026589296) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769429) (lf 1103472079396962336) (lf 66526963769429) (lf 66526963769429)) (node (lf 3359031) (lf 7674521155976508391444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 9060384792) (lf 7305676347593705472022) (lf 188423)) (node (lf 99517413499013) (lf 9150395794262824747036) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342723) (lf 9150666034429723279432) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789635) (lf 13960151120) (lf 15369789635) (lf 15369789635))) (node (node (lf 2214731785) (lf 1116991672695062580) (lf 8191264180520473935898) (lf 2214731785)) (node (lf 95119232770189) (lf 900814489111822380) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221763) (lf 8855473108646722584676) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040943791) (lf 6125039683181291503624) (lf 16040943791) (lf 16040943791))) (node (node (lf 48930482233365) (lf 126458467762187) (lf 8781623047872106397734) (lf 48930482233365)) (node (lf 20669964324) (lf 8412724202890844700724) (lf 20669964324) (lf 20669964324)) (node (lf 114912858317001) (lf 1103469879568367636) (lf 114912858317001) (lf 114912858317001)) (node (lf 3293455) (lf 828747003226963980) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 123157785346072) (lf 8781560015069509140550) (lf 10805829787)) (node (lf 12685058205) (lf 8486403099391829803072) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 118757993938976) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211591) (lf 8191075026037589147668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13490069641) (lf 810733698323546123) (lf 7305793441184017317910) (lf 13490069641)) (node (lf 15503646887) (lf 900805693018800156) (lf 15503646887) (lf 15503646887)) (node (lf 12027736542807803314182) (lf 8855473095452583051340) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 1103503967650562116) (lf 1892455) (lf 1892455))) (node (node (lf 7674638256168252833928) (lf 14631256075) (lf 882806692772347936) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 1117012565899018284) (lf 4228243495) (lf 4228243495)) (node (lf 1495239061920104516) (lf 16443228222) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007251) (lf 7969741112153366380552) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820755) (lf 128658162376804) (lf 7969930282029413957674) (lf 120407194820755)) (node (lf 34638307581975) (lf 7379562420672666271798) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906966728) (lf 118757188632596) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3440925) (lf 7305658327697637818380) (lf 3440925) (lf 3440925))) (node (node (lf 53330676293657) (lf 1026930672914726936) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911309471) (lf 1035947773948379200) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101304989) (lf 114360215797796) (lf 15101304989) (lf 15101304989)) (node (lf 3490133) (lf 909828289731313684) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 7969849205141493235732) (lf 155653)) (node (lf 123705863954589) (lf 112155823800344) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819292319) (lf 8486511185782886891584) (lf 12819292319) (lf 12819292319)) (node (lf 192420910841886) (lf 1103478676869480486) (lf 192420910841886) (lf 192420910841886))) (node (node (lf 614411) (lf 85770967351324) (lf 7453376400973216923670) (lf 614411)) (node (lf 11208532105) (lf 9150485866255372320796) (lf 11208532105) (lf 11208532105)) (node (lf 13893181639) (lf 125358956118100) (lf 13893181639) (lf 13893181639)) (node (lf 131407143526599) (lf 1103500669249847366) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10134659219) (lf 136351925198968) (lf 7305793446681575456800) (lf 10134659219)) (node (lf 16040468655) (lf 9150611975841031946284) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082885) (lf 81372987424776) (lf 114912724082885) (lf 114912724082885)) (node (lf 134155586912434) (lf 7231916385199915925512) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 981886983952629915) (lf 1117018060974129252) (lf 7305793455477668479024) (lf 981886983952629915)) (node (lf 105015777091751) (lf 9150666024534118629430) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855446076609772716176) (lf 90170020102166) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3244321) (lf 7453250294686092181516) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 3482023) (lf 7453178242589612261398) (lf 1335443)) (node (lf 11208532131) (lf 131956025983000) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 8486421118188385828936) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 1103490771766001706) (lf 1843297) (lf 1843297))) (node (node (lf 774704907479523460) (lf 94567060373548) (lf 7969714100451206758426) (lf 774704907479523460)) (node (lf 1342097980609806346) (lf 1117012564825276444) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 44535120437257) (lf 131957099724884) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121000009) (lf 7305541231908302716936) (lf 8121000009) (lf 8121000009))) (node (node (lf 83417800140907063963435012) (lf 1008916276754251848) (lf 7969786163542802956324) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 8412580087702768582708) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465223) (lf 114358336749576) (lf 5436465223) (lf 5436465223)) (node (lf 1818814) (lf 8191237149027105013768) (lf 1818814) (lf 1818814))) (node (node (lf 86322065875085) (lf 864776894657298456) (lf 936857586492899398) (lf 86322065875085)) (node (lf 12953526453) (lf 1117004870257147980) (lf 12953526453) (lf 12953526453)) (node (lf 14564253847) (lf 130851950936086) (lf 14564253847) (lf 14564253847)) (node (lf 3178801) (lf 7969885229540465754124) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 85763786211339) (lf 7674584207470803320854) (lf 11074084997)) (node (lf 11611185315) (lf 1117024657037197336) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 1053965471529566280) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961617) (lf 1103496269726875696) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1433735) (lf 98965106884660) (lf 7453277323980437848090) (lf 1433735)) (node (lf 26941055131661) (lf 810742496564248620) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013001) (lf 1117024663613931632) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090831) (lf 6493929528659879837704) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671546515) (lf 125351037141003) (lf 7305676356389798494246) (lf 10671546515)) (node (lf 12282405043) (lf 1008905279020630068) (lf 12282405043) (lf 12282405043)) (node (lf 14966972615) (lf 1103486371706159116) (lf 14966972615) (lf 14966972615)) (node (lf 3227913) (lf 6124994649384040972300) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615890572) (lf 900818886352863256) (lf 7453376426261984362564) (lf 8117414157133615890572)) (node (lf 855787295844155546) (lf 128658162794596) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 66526963769417) (lf 134702523744288) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244351) (lf 7305604288900155785236) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1368199) (lf 123151744958475) (lf 7305703369191469744150) (lf 1368199)) (node (lf 1368103) (lf 1035930179346415644) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 128657491853388) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442819) (lf 1103489673596534846) (lf 15772442819) (lf 15772442819))) (node (node (lf 5436219409) (lf 1008906381149601846) (lf 7969732118148251156512) (lf 5436219409)) (node (lf 846773498580123812) (lf 1053954474534076460) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 129207314768067) (lf 1080992568865325158) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584210993) (lf 7674566185375712411656) (lf 7584210993) (lf 7584210993))) (node (node (lf 10330573015638421438472) (lf 1026943869403299936) (lf 891813892698193962) (lf 10330573015638421438472)) (node (lf 101716973740197) (lf 8486529193584326639668) (lf 101716973740197) (lf 101716973740197)) (node (lf 132506252353743) (lf 1103475377126588436) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227927) (lf 7969687071156861091852) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 136351925075992) (lf 8781623065464292442182) (lf 12819095707)) (node (lf 1432179870104141854) (lf 8855355995265201438784) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 122610245001371) (lf 1103475378200330276) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162443) (lf 7305658332095684329492) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286731) (lf 3539297) (lf 7969876226739257507860) (lf 286731)) (node (lf 123708011454621) (lf 1080976068271767576) (lf 123708011454621) (lf 123708011454621)) (node (lf 175926223028272) (lf 8486529200181396406336) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 1103489671985922086) (lf 15101321423) (lf 15101321423))) (node (node (lf 81000833945388945089052676) (lf 1026906483658555403) (lf 8781541974282720559126) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 9150503880653881835548) (lf 12416589989) (lf 12416589989)) (node (lf 15503843527) (lf 1026943867054456916) (lf 15503843527) (lf 15503843527)) (node (lf 130857387704486) (lf 1103500669518282826) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 10403111059) (lf 105558753935371) (lf 7453376406470775062560) (lf 10403111059)) (node (lf 12819226791) (lf 9150666019036560490540) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 87970057289736) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 882806691161735176) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 1080990361923141639) (lf 7674737344151785357360) (lf 18143888236557)) (node (lf 100617327796375) (lf 128655746875456) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569923) (lf 1103478675795738646) (lf 14698569923) (lf 14698569923)) (node (lf 3162407) (lf 7969786150348663422988) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3408249) (lf 6493974572352735019030) (lf 1089541)) (node (lf 11476983971) (lf 128657893621784) (lf 11476983971) (lf 11476983971)) (node (lf 869299194036617376) (lf 1035937872303784008) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332287299617) (lf 118758665027626) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828892453707908) (lf 1026915279751708683) (lf 6272640667264605274138) (lf 918828892453707908)) (node (lf 129204227498147) (lf 8855446047466539712540) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933703852041) (lf 128657894621280) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621361844068057160) (lf 5903624711100845686792) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 810733704834072708) (lf 1080973870792310856) (lf 972878685588357156) (lf 810733704834072708)) (node (lf 132504104607919) (lf 900818887158333492) (lf 132504104607919) (lf 132504104607919)) (node (lf 6375989323) (lf 81373255860236) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 7969885227341442498568) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 1008892084880637976) (lf 972888582535184458) (lf 121506572230797)) (node (lf 1116998273120780468) (lf 126456320278612) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122060287918278) (lf 1103478676064174106) (lf 122060287918278) (lf 122060287918278)) (node (lf 3309873) (lf 8781623033578455236620) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 100064618266648) (lf 7305658333195195957270) (lf 13221601413)) (node (lf 125906229436579) (lf 9150359765465805717532) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 8855464086054305038408) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 1103503966308384816) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1695919) (lf 1008905281637974068) (lf 7453340374375221149722) (lf 1695919)) (node (lf 1351106279510458380) (lf 9150395803058917769260) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 972891882211819656) (lf 9150612004428334268512) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 132507192058031) (lf 7674521149379438624776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 18143619768341) (lf 131950455947348) (lf 891813892429758502) (lf 18143619768341)) (node (lf 12550856883) (lf 1080962874132299828) (lf 12550856883) (lf 12550856883)) (node (lf 53331750395977) (lf 1103496267310956556) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178765) (lf 7231799293808627335180) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 128654940471320) (lf 8781541999571487998020) (lf 4228128799)) (node (lf 12685107381) (lf 1080990366889279590) (lf 12685107381) (lf 12685107381)) (node (lf 15101272265) (lf 107762877497376) (lf 15101272265) (lf 15101272265)) (node (lf 3440961) (lf 6051252713483388846100) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9739988966106397196292) (lf 15704580120) (lf 882806692101259286) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 864776895999770652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 8855446073854818779212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1103500668712976446) (lf 6778560549) (lf 6778560549))) (node (node (lf 14026940557) (lf 1080963973643681803) (lf 7674593220167616217120) (lf 14026940557)) (node (lf 846773498580074636) (lf 1080958476085788716) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1053962173263995074) (lf 16442785800) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 132507191877809) (lf 7305649318299359805448) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1270031589404983306) (lf 128657893621771) (lf 7305793452179133595690) (lf 1270031589404983306)) (node (lf 101716973625493) (lf 1053968768722321460) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353741) (lf 1103486372243030036) (lf 132506252353741) (lf 132506252353741)) (node (lf 3490073) (lf 7305631306099873546252) (lf 3490073) (lf 3490073))) (node (node (lf 14966841503) (lf 1035933474257109016) (lf 8191327257303536304202) (lf 14966841503)) (node (lf 106115691405471) (lf 1026926274868314176) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253801626) (lf 1103486373316771876) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457357) (lf 7305676346494193844244) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 8191246162823429537812) (lf 77978150488493595035746308)) (node (lf 1008911880453079196) (lf 125351037141016) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 1053968769527627840) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101321375) (lf 1103500667102363686) (lf 15101321375) (lf 15101321375))) (node (node (lf 112709673787525) (lf 1116978478555529244) (lf 7969930271034297679894) (lf 112709673787525)) (node (lf 828759099600830600) (lf 1035913683047972892) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 4899528773) (lf 1117015860944044116) (lf 4899528773) (lf 4899528773)) (node (lf 7584145509) (lf 1103512764549021776) (lf 7584145509) (lf 7584145509))) (node (node (lf 14161240211) (lf 1026926274868150283) (lf 8781541979780278698016) (lf 14161240211)) (node (lf 35737416622125) (lf 1008908583192756276) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793800333) (lf 96766150443016) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905573990584) (lf 972878683709308936) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1279039888305635348) (lf 1117019159478976523) (lf 7969930285327948841008) (lf 1279039888305635348)) (node (lf 828762948696850582) (lf 119860190724168) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 186922882998292) (lf 1103489670912180246) (lf 186922882998292) (lf 186922882998292)) (node (lf 3309863) (lf 972878683977744396) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 7674566193072293806102) (lf 4630585349)) (node (lf 15235113123) (lf 128658162090008) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 1008926176720977992) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738332016672) (lf 12349472816) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 647199) (lf 1116987274648551468) (lf 828755800259641370) (lf 647199)) (node (lf 129205167022243) (lf 8855464061865049227292) (lf 129205167022243) (lf 129205167022243)) (node (lf 119310502125765) (lf 128658163056740) (lf 119310502125765) (lf 119310502125765)) (node (lf 129207851638955) (lf 7231790284410349322248) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 810733704834072708) (lf 1035940071326973963) (lf 7453376408669798318116) (lf 810733704834072708)) (node (lf 106114751766673) (lf 8486403092794760036404) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449862223) (lf 1103472078054785036) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 8781623031379431981064) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 1080949679992307736) (lf 7305793463174249873470) (lf 121506840682637)) (node (lf 103916399648939) (lf 125358956822628) (lf 103916399648939) (lf 103916399648939)) (node (lf 122059885166742) (lf 1103492969715548186) (lf 122059885166742) (lf 122059885166742)) (node (lf 3473717) (lf 6493929535256949604372) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7231862348606289805445) (lf 105557411430411) (lf 6494019608349008805910) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 8486313007608072929308) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 9150620998433449492552) (lf 55531042054213) (lf 55531042054213)) (node (lf 1013430876934635680) (lf 134703463465030) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 2214731789) (lf 1035926877187244043) (lf 7674737332057157451802) (lf 2214731789)) (node (lf 103915728511147) (lf 1116994973712973868) (lf 103915728511147) (lf 103915728511147)) (node (lf 113813212455107) (lf 1117021365481701472) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411994831) (lf 828747002958528520) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 48930482233367) (lf 123159932829707) (lf 7969885243834116915238) (lf 48930482233367)) (node (lf 12550824083) (lf 128657491656756) (lf 12550824083) (lf 12550824083)) (node (lf 101553901283135817486237712) (lf 1103503963892465676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211535) (lf 7969669056758351577100) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 109963645616152) (lf 7674755370644922777670) (lf 4228112407)) (node (lf 12953559213) (lf 1117024661466447984) (lf 12953559213) (lf 12953559213)) (node (lf 136354476007624) (lf 1103496268653133856) (lf 136354476007624) (lf 136354476007624)) (node (lf 3547567) (lf 7305631310497920057364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277830) (lf 774704906874748956) (lf 972878684648833046) (lf 9740205143287027277830)) (node (lf 15503515811) (lf 1053947876390469660) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 8855464088253328293964) (lf 1630279) (lf 1630279)) (node (lf 134155788370084) (lf 1103492972534120516) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 11879587985) (lf 109963646132296) (lf 7969759139746015428640) (lf 11879587985)) (node (lf 7449485359) (lf 1035947772606201900) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 16443064362) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124760752) (lf 7231871349203642138632) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 120407060603027) (lf 1035953267681312868) (lf 7969885246033140170794) (lf 120407060603027)) (node (lf 9002857884217955877012) (lf 1117021362528911412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085524113) (lf 1103496267847827476) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244315) (lf 7231862344203410636812) (lf 3244315) (lf 3244315))) (node (node (lf 35736342732825) (lf 109956800512024) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575607) (lf 1116998268757901376) (lf 12953575607) (lf 12953575607)) (node (lf 14832853197) (lf 1103490771363348516) (lf 14832853197) (lf 14832853197)) (node (lf 3391829) (lf 7969786154746709934100) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 7969930269934786052116) (lf 1597573)) (node (lf 1335331) (lf 136347495596056) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 1117021363334217792) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070927) (lf 1103478677137915946) (lf 14967070927) (lf 14967070927))) (node (node (lf 95118293049477) (lf 102266124468235) (lf 7231844337501482516506) (lf 95118293049477)) (node (lf 101166882275464) (lf 1026940572277702684) (lf 101166882275464) (lf 101166882275464)) (node (lf 5973286983) (lf 1117018059967332436) (lf 5973286983) (lf 5973286983)) (node (lf 7584145481) (lf 5460866824533992112136) (lf 7584145481) (lf 7584145481))) (node (node (lf 46731190542357) (lf 1116998268757737483) (lf 828753601907441700) (lf 46731190542357)) (node (lf 91882494649641645491191824) (lf 1116994974249844788) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990904631520952460) (lf 1103490769484300296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16376365244) (lf 7969849198544423469064) (lf 16376365244) (lf 16376365244))) (node (node (lf 88521223397525) (lf 1117024657037197319) (lf 891820490707484740) (lf 88521223397525)) (node (lf 12416639157) (lf 1080973874214862920) (lf 12416639157) (lf 12416639157)) (node (lf 14564352199) (lf 114359276273686) (lf 14564352199) (lf 14564352199)) (node (lf 3391789) (lf 7674728317161321299980) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 6493992586751244533782) (lf 4630683653)) (node (lf 55528894341157) (lf 1080990361923141656) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 1080983770759037000) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 1103490772168654896) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1302673) (lf 864790093561856052) (lf 7674611231267590848538) (lf 1302673)) (node (lf 1053944578930204834) (lf 9150620974244193681436) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119310502125705) (lf 1080990369036763238) (lf 119310502125705) (lf 119310502125705)) (node (lf 129207784521898) (lf 7969660047360073564168) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 30238650343447) (lf 14630838356) (lf 8781541981979301953572) (lf 30238650343447)) (node (lf 16174817457) (lf 1053954475070947380) (lf 16174817457) (lf 16174817457)) (node (lf 16040730831) (lf 93467883945996) (lf 16040730831) (lf 16040730831)) (node (lf 3514795) (lf 7674512144379207122956) (lf 3514795) (lf 3514795))) (node (node (lf 8117288054694580748428) (lf 119858310512664) (lf 8781541996272953114686) (lf 8117288054694580748428)) (node (lf 105015911211163) (lf 136354073100408) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287332377) (lf 1103473178908606496) (lf 53332287332377) (lf 53332287332377)) (node (lf 3408183) (lf 7969669061156398088212) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 5637341195) (lf 7453250300183650320406) (lf 319495)) (node (lf 125906229502117) (lf 8855256896282189807644) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571876035) (lf 1035940071327039564) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 134704671424600) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288473609) (lf 1116991671687872523) (lf 7969930273233320935450) (lf 3288473609)) (node (lf 103915460059277) (lf 981894681472860204) (lf 103915460059277) (lf 103915460059277)) (node (lf 129206375243971) (lf 9150621013826612281444) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040911055) (lf 828750301493461000) (lf 16040911055) (lf 16040911055))) (node (node (lf 48929945329673) (lf 15705260043) (lf 828759099868315690) (lf 48929945329673)) (node (lf 20669964308) (lf 8486511179185817124916) (lf 20669964308) (lf 20669964308)) (node (lf 123709085573325) (lf 87970862596116) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326223) (lf 7231817308207136849932) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 125356808634392) (lf 7969930297422576746566) (lf 10805829783)) (node (lf 12684992669) (lf 1053952276852965440) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439131) (lf 1103503965234642976) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227975) (lf 6272631656766815633428) (lf 3227975) (lf 3227975)))) (node (node (node (lf 900799099506311300) (lf 819740903148535836) (lf 7453367393773962166294) (lf 900799099506311300)) (node (lf 127005875298467) (lf 8412616103305648078876) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736546106405347334) (lf 9150621000632472748108) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7449927751) (lf 1103512763743715396) (lf 7449927751) (lf 7449927751))) (node (node (lf 1204243) (lf 125356808634379) (lf 891813892027105312) (lf 1204243)) (node (lf 7449468967) (lf 1053965469650518060) (lf 7449468967) (lf 7449468967)) (node (lf 12248998395249496195084) (lf 16443375696) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007219) (lf 6494019600652427411464) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 128658162089995) (lf 8781623050071129653290) (lf 120409073901723)) (node (lf 170428463505446) (lf 1053952276181876790) (lf 170428463505446) (lf 170428463505446)) (node (lf 8265082710607389065360) (lf 1103503964429336596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3473693) (lf 7453232280287582666764) (lf 3473693) (lf 3473693))) (node (node (lf 87045020344130017658339344) (lf 1035937872303685656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819325111) (lf 128657491755072) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 1103500666968145956) (lf 14832738461) (lf 14832738461)) (node (lf 3539285) (lf 936849887495585812) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 7305793440084505690132) (lf 286725)) (node (lf 123708011454623) (lf 1026932871938015256) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084410014100092207262) (lf 1053965470992695360) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321435) (lf 96768163708966) (lf 15101321435) (lf 15101321435))) (node (node (lf 1155085) (lf 85767544340491) (lf 7674737329858134196246) (lf 1155085)) (node (lf 12416589991) (lf 8486421093999130017820) (lf 12416589991) (lf 12416589991)) (node (lf 127007486189767) (lf 15705260116) (lf 127007486189767) (lf 127007486189767)) (node (lf 127008828350631) (lf 1103503967784779846) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403094675) (lf 136351925075979) (lf 7674728328156437577760) (lf 10403094675)) (node (lf 11745452199) (lf 8855473077860397006892) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301387) (lf 1103464381204840456) (lf 121510062301387) (lf 121510062301387)) (node (lf 2040053) (lf 7305703361494888349704) (lf 2040053) (lf 2040053))) (node (node (lf 981886983952621714) (lf 1117018059967332363) (lf 7674728336952530599984) (lf 981886983952621714)) (node (lf 105015777091735) (lf 900825491073204288) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794259) (lf 1103473178237517846) (lf 1794259) (lf 1794259)) (node (lf 3277089) (lf 7969759128750899150860) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 3539313) (lf 7674539171474529533974) (lf 1597587)) (node (lf 11476967587) (lf 136354072559640) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305118384) (lf 9150503904843137646664) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332690018385) (lf 1103496269324222506) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 918820095555379332) (lf 94563637493771) (lf 828752501724708890) (lf 918820095555379332)) (node (lf 102816082665643) (lf 8412724189696705167388) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973286981) (lf 136355146301524) (lf 5973286981) (lf 5973286981)) (node (lf 8121098313) (lf 7969624018563054534664) (lf 8121098313) (lf 8121098313))) (node (node (lf 83418980732527781374738436) (lf 1026930675263766600) (lf 855785095276511268) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 8486367063997741006900) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376005711) (lf 1103500665089097736) (lf 6376005711) (lf 6376005711)) (node (lf 15973728446) (lf 8781532959386884407304) (lf 15973728446) (lf 15973728446))) (node (node (lf 103914386186389) (lf 900805692213133336) (lf 972886383511928902) (lf 103914386186389)) (node (lf 136902151184565) (lf 14631256148) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967005383) (lf 90170288537626) (lf 14967005383) (lf 14967005383)) (node (lf 3211569) (lf 8781541968785162420236) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 94567060045848) (lf 7969732112650693017622) (lf 13221568645)) (node (lf 12148056227) (lf 8412490002516081475612) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 9150593976835685220424) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 114361021104176) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1695879) (lf 98961684070411) (lf 891813891624452122) (lf 1695879)) (node (lf 24741897609229) (lf 981883686356418604) (lf 24741897609229) (lf 24741897609229)) (node (lf 972891882211819716) (lf 8486529217773582450784) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507192090799) (lf 828744803935240200) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282159251) (lf 126452897726548) (lf 7231916401692590342182) (lf 12282159251)) (node (lf 12550840499) (lf 1026919677798547508) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 1103489670241091596) (lf 16040714439) (lf 16040714439)) (node (lf 3260681) (lf 6272568601973985820684) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 119858847449112) (lf 7674737355146901635140) (lf 1302559)) (node (lf 846779546229620890) (lf 1080989267377651812) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287234073) (lf 12349341728) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309887) (lf 7453178241490100633620) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1630343) (lf 125353386082328) (lf 7453277321781414592534) (lf 1630343)) (node (lf 30239724199971) (lf 1080966175620202524) (lf 30239724199971) (lf 30239724199971)) (node (lf 125907840311429) (lf 1080983771027472460) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 1103490773108179006) (lf 15772442787) (lf 15772442787))) (node (node (lf 9731940489) (lf 1026920779659116598) (lf 828753601639006240) (lf 9731940489)) (node (lf 792728653582860428) (lf 119858310840364) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 981897982156300482) (lf 1117021365884354662) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856716849) (lf 7969714090555602108424) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 1026943867054456843) (lf 972878685991010346) (lf 1269787)) (node (lf 101716973740181) (lf 1053967669210677300) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 1103478675661520916) (lf 123709085556937) (lf 123709085556937)) (node (lf 3277079) (lf 8781343810401557757964) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 105558753935384) (lf 8781650087062056714310) (lf 14966579355)) (node (lf 1432179319744348190) (lf 9150503900445091135552) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 120410684874907) (lf 1103478676735262756) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195211) (lf 7969741118750436147220) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 7453376399873705295892) (lf 548875)) (node (lf 123708011454609) (lf 1117004865827602456) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028256) (lf 1053967670015983680) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843423) (lf 1103490771497566246) (lf 1843423) (lf 1843423))) (node (node (lf 81000834017446539126980612) (lf 1035913685262712860) (lf 7674755344256643710998) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 119857237098524) (lf 11879620745) (lf 11879620745)) (node (lf 8486430125394151096454) (lf 1035951066443415636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008761233574) (lf 1103512764146368586) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 12013723795) (lf 119859653435456) (lf 7674737335355692335136) (lf 12013723795)) (node (lf 16040452263) (lf 900822192135667764) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301381) (lf 1103472077786349576) (lf 121510062301381) (lf 121510062301381)) (node (lf 25233924184) (lf 891813890416492552) (lf 25233924184) (lf 25233924184))) (node (node (lf 15944730714125) (lf 1080990363466727526) (lf 7969885249331675054128) (lf 15944730714125)) (node (lf 105015642742935) (lf 1116998273187381312) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 96767089967126) (lf 14698569875) (lf 14698569875)) (node (lf 3211559) (lf 891813890684928012) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3424633) (lf 828750302432985110) (lf 872488965)) (node (lf 12013854883) (lf 1080987063388209176) (lf 12013854883) (lf 12013854883)) (node (lf 869298094524989600) (lf 128656282910792) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1585320401457315920) (lf 1103512761998884906) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 139275) (lf 1035922479140667403) (lf 7305658335394219212826) (lf 139275)) (node (lf 129205167038635) (lf 9150593952646429409308) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436416009) (lf 1080987070501879904) (lf 5436416009) (lf 5436416009)) (node (lf 131407411962059) (lf 6124985639985762959368) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 85771907383428) (lf 1117002667811340360) (lf 7305766427282834440228) (lf 85771907383428)) (node (lf 12953460909) (lf 981894682009731124) (lf 12953460909) (lf 12953460909)) (node (lf 7449731147) (lf 1103464381473275916) (lf 7449731147) (lf 7449731147)) (node (lf 3227907) (lf 8191246156226359771144) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 1026906483658555416) (lf 972891881070067792) (lf 88521223348365)) (node (lf 105016045559987) (lf 131953878499412) (lf 105016045559987) (lf 105016045559987)) (node (lf 122060287918230) (lf 96767358402586) (lf 122060287918230) (lf 122060287918230)) (node (lf 3375413) (lf 5903633724897170210836) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 12483354648) (lf 7674593214670058078230) (lf 11074183301)) (node (lf 12148121765) (lf 7084360458003596869660) (lf 12148121765) (lf 12148121765)) (node (lf 55531042021443) (lf 9150611991234194735176) (lf 55531042021443) (lf 55531042021443)) (node (lf 1013431976714764448) (lf 1103512762401538096) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 927837191354318982) (lf 1026919680147488820) (lf 7305793443383040573466) (lf 927837191354318982)) (node (lf 1351104630041640972) (lf 8412535047308448284716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 972891882211803272) (lf 1053968771675111520) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16175194319) (lf 7969669054559328321544) (lf 16175194319) (lf 16175194319))) (node (node (lf 13745439023113) (lf 136348502523988) (lf 7674728331454972461094) (lf 13745439023113)) (node (lf 12282388643) (lf 1116991671688134708) (lf 12282388643) (lf 12282388643)) (node (lf 62127843418185) (lf 114358605185036) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195149) (lf 7305586270103599759372) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 1080962874132037656) (lf 7969930296323065118788) (lf 6375612447)) (node (lf 12685107373) (lf 1117019163908309094) (lf 12685107373) (lf 12685107373)) (node (lf 16711950553) (lf 1103490771094913056) (lf 16711950553) (lf 16711950553)) (node (lf 3473729) (lf 6125039689778361270292) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760533807327459983364) (lf 15703670795) (lf 891813891356016662) (lf 79791760533807327459983364)) (node (lf 10847144912193109417990) (lf 981890282352541724) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026930679425286276) (lf 9150593979034708475980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 195719848296484) (lf 1103503967247908926) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 10805715081) (lf 1116992772206690358) (lf 7969741125347505913888) (lf 10805715081)) (node (lf 3288719403) (lf 1116987273641623596) (lf 3288719403) (lf 3288719403)) (node (lf 1053962173398212802) (lf 16442884116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175186128) (lf 7969732104954111623176) (lf 16175186128) (lf 16175186128))) (node (node (lf 102815008792731) (lf 1080987063388209163) (lf 7969876238833885413418) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 8855473082258443518004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556881) (lf 1103489670777962516) (lf 123709085556881) (lf 123709085556881)) (node (lf 3522841) (lf 7453205258689818394636) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 128655745875992) (lf 8781623067663315697738) (lf 1318945)) (node (lf 12953575611) (lf 1035933474257272896) (lf 12953575611) (lf 12953575611)) (node (lf 990912328639266970) (lf 104464611000356) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178833) (lf 7969759133148945661972) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 8781541973183208931348) (lf 1106053)) (node (lf 8265006124671624773776) (lf 126450682986520) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421857) (lf 8855473088855513284672) (lf 106115691421857) (lf 106115691421857)) (node (lf 14967070927) (lf 1103503965637296166) (lf 14967070927) (lf 14967070927))) (node (node (lf 95118293082253) (lf 1116978477548142603) (lf 8781587010278994346006) (lf 95118293082253)) (node (lf 101166882275492) (lf 128653330120732) (lf 101166882275492) (lf 101166882275492)) (node (lf 40136939708425) (lf 1035953265466703956) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121016421) (lf 130855843250256) (lf 8121016421) (lf 8121016421))) (node (node (lf 7748434236364146507923) (lf 1035933476472012864) (lf 7969903254934091546656) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 1026922981702271028) (lf 62126769446957) (lf 62126769446957)) (node (lf 990906280989769924) (lf 134702523547656) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007261) (lf 999900281473581064) (lf 2007261) (lf 2007261))) (node (node (lf 1279039888305635340) (lf 131957099724811) (lf 8781623053369664536624) (lf 1279039888305635340)) (node (lf 855785096552431766) (lf 1008916280176803912) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1531272257522401300) (lf 1103490770423824406) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326247) (lf 7305766414088694906892) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 7969714098252183502870) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 1080989262411497496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 1026940575230492744) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401054597152) (lf 1103486374122078256) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 647215) (lf 1116987273641295883) (lf 7231889373497756303386) (lf 647215)) (node (lf 837765199746654370) (lf 9150611967044938924060) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 110514274869385) (lf 1080989269525135460) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857656139978) (lf 7305577260705321746440) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 98966516703364) (lf 128656551280651) (lf 7674737337554715590692) (lf 98966516703364)) (node (lf 132504104607917) (lf 1053952276047659060) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448523) (lf 90169349013516) (lf 14027448523) (lf 14027448523)) (node (lf 3350935) (lf 7231790286609372577804) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 1116978477548142616) (lf 7453376422963449479230) (lf 103914386137229)) (node (lf 103916399583387) (lf 126458468450406) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 111061009776666) (lf 1777753) (lf 1777753)) (node (lf 3506485) (lf 828744804740546580) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 109960223064088) (lf 828755799991205910) (lf 1105927)) (node (lf 15369412773) (lf 1053941279320604700) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 1080992566852059208) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 13557497930) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288473613) (lf 128654941151284) (lf 8781541976481743814682) (lf 3288473613)) (node (lf 97318390292621) (lf 8855301941074556616748) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416455883) (lf 9150666047623862812768) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411994799) (lf 7305604282303086018568) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48929945346057) (lf 125358956118027) (lf 8781541983078813581350) (lf 48929945346057)) (node (lf 6863008549520194945170) (lf 1080983769416859700) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461298487312) (lf 1103512759985618956) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3244303) (lf 6125012663782550487052) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 12482936856) (lf 7969903275824812474438) (lf 6375596055)) (node (lf 12953559197) (lf 900825484228100160) (lf 12953559197) (lf 12953559197)) (node (lf 122610379350219) (lf 114359947362336) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195205) (lf 7674566191972782178324) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9731907717) (lf 774704900767711243) (lf 7305766419586253045782) (lf 9731907717)) (node (lf 12282355879) (lf 8855301932278463594524) (lf 12282355879) (lf 12282355879)) (node (lf 12027628456416746422278) (lf 9150611993433217990732) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1099004218327990436) (lf 1103496271069052996) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14027071633) (lf 112162668904459) (lf 7305703374689027883040) (lf 14027071633)) (node (lf 3154468903) (lf 128657491591212) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 16443113520) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174940336) (lf 7305658325498614562824) (lf 16174940336) (lf 16174940336))) (node (node (lf 120409073885339) (lf 1035953265466703883) (lf 8781541985277836836906) (lf 120409073885339)) (node (lf 9002857885867424645268) (lf 9150666023434607001652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178546321) (lf 114359142055956) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293467) (lf 7969732107153134878732) (lf 3293467) (lf 3293467))) (node (node (lf 53328528777241) (lf 119860189790232) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 1008926176184107072) (lf 12953575599) (lf 12953575599)) (node (lf 14832853149) (lf 1103492970386636836) (lf 14832853149) (lf 14832853149)) (node (lf 3424597) (lf 882806691967041556) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 8781623037976501747732) (lf 1204359)) (node (lf 2617548835) (lf 123159932829720) (lf 2617548835) (lf 2617548835)) (node (lf 106115557171377) (lf 9150666030031676768320) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070879) (lf 96768432144426) (lf 14967070879) (lf 14967070879))) (node (node (lf 112710479093893) (lf 864785690750451723) (lf 7305631313796454940698) (lf 112710479093893)) (node (lf 101166882259080) (lf 1035947771532460060) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933166964745) (lf 128658296324180) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121016393) (lf 5682227753418909384712) (lf 8121016393) (lf 8121016393))) (node (node (lf 46732801155093) (lf 109960223162440) (lf 828755800930730020) (lf 46732801155093)) (node (lf 11216124835161333678096) (lf 7379562419573154644020) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 990906280989720716) (lf 108860778528776) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040845503) (lf 7305793433487435923464) (lf 16040845503) (lf 16040845503))) (node (node (lf 88521223397517) (lf 1117024658043895920) (lf 936856486981271620) (lf 88521223397517)) (node (lf 12953526455) (lf 1117002671233892424) (lf 12953526455) (lf 12953526455)) (node (lf 14564352151) (lf 1103500666028621846) (lf 14564352151) (lf 14564352151)) (node (lf 3440941) (lf 7969876222341210996748) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630814725) (lf 9059893259) (lf 828752501456273430) (lf 4630814725)) (node (lf 55528894275589) (lf 1117019159478976536) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 1117012567778066504) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179345) (lf 108863462883376) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1433745) (lf 864790088797028363) (lf 7969759136447480545306) (lf 1433745)) (node (lf 1053944579064422562) (lf 1080992563899269148) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 119311039013061) (lf 1117019166055792742) (lf 119311039013061) (lf 119311039013061)) (node (lf 1957999) (lf 8191020976244990836744) (lf 1957999) (lf 1957999))) (node (node (lf 84022336846697872777953286) (lf 14630420491) (lf 7969903257133114802212) (lf 84022336846697872777953286)) (node (lf 16174686353) (lf 8855355988668131672116) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 1103478675124649996) (lf 13893198023) (lf 13893198023)) (node (lf 3547567) (lf 7969660049559096819724) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939732) (lf 1008900880973791256) (lf 7969903271426765963326) (lf 8117414157133615939732)) (node (lf 102816351084699) (lf 1026943872825852000) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426865737) (lf 91270202834976) (lf 66526426865737) (lf 66526426865737)) (node (lf 3424567) (lf 8191029990041315360788) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 14630838296) (lf 7674611229068567592982) (lf 581639)) (node (lf 125905692565637) (lf 900822190525055004) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 128656551346252) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 14497022040) (lf 15772475619) (lf 15772475619))) (node (node (lf 5435957257) (lf 864791193073483830) (lf 8781623041275036631066) (lf 5435957257)) (node (lf 97318390243469) (lf 8265042159511796252716) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 1080992568731107428) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 7010483398720960593928) (lf 16040911023) (lf 16040911023))) (node (node (lf 48930482233353) (lf 131956026171504) (lf 7305703380186586021930) (lf 48930482233353)) (node (lf 169328347742228) (lf 1053965470187388980) (lf 169328347742228) (lf 169328347742228)) (node (lf 132505178595533) (lf 1103472078591655956) (lf 132505178595533) (lf 132505178595533)) (node (lf 3195157) (lf 7305604284502109274124) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 126456320278552) (lf 8191291226307494019142) (lf 12819112095)) (node (lf 7084401006900703232156) (lf 8855337980866691924032) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 121510733373595) (lf 1103512761327796256) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260743) (lf 6493992585651732906004) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 102265050595339) (lf 7674728322658879438870) (lf 106507)) (node (lf 8486322024707295297670) (lf 8486403079600620503068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736546106338197510) (lf 1117021364139524172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927719) (lf 1103492972668338246) (lf 7449927719) (lf 7449927719))) (node (node (lf 1543675923) (lf 126456320548966) (lf 936849888300892192) (lf 1543675923)) (node (lf 11879702699) (lf 9150593961442522431532) (lf 11879702699) (lf 11879702699)) (node (lf 1495239061920104460) (lf 16443441240) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859795) (lf 828755799051681800) (lf 1859795) (lf 1859795))) (node (node (lf 120409073868947) (lf 1080989262411497479) (lf 891813893100847152) (lf 120409073868947)) (node (lf 170428463505430) (lf 1053965470321606710) (lf 170428463505430) (lf 170428463505430)) (node (lf 8855378520966094717072) (lf 1103512760522489876) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3490077) (lf 8781397853597086302220) (lf 3490077) (lf 3490077))) (node (node (lf 87046200935750735069642768) (lf 128656282812440) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819325103) (lf 1080983770222166080) (lf 12819325103) (lf 12819325103)) (node (lf 1008927827197264028) (lf 1103503965503078436) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162463) (lf 972878684514615316) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 7453367392674450538516) (lf 548869)) (node (lf 106113677893777) (lf 1035940071326973976) (lf 106113677893777) (lf 106113677893777)) (node (lf 1581121) (lf 8855446067257749012544) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 12349390886) (lf 15101321435) (lf 15101321435))) (node (node (lf 42334217805837) (lf 119857236639755) (lf 7969885235038023893014) (lf 42334217805837)) (node (lf 11879637129) (lf 1053954473460334620) (lf 11879637129) (lf 11879637129)) (node (lf 15503794375) (lf 131956025983060) (lf 15503794375) (lf 15503794375)) (node (lf 131407143297191) (lf 1103512763877933126) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013707411) (lf 900825487650652224) (lf 7969876233336327274528) (lf 12013707411)) (node (lf 12819226795) (lf 9150620983040286703660) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082829) (lf 82472499068936) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 7969786148149640167432) (lf 2007269) (lf 2007269))) (node (node (lf 1286173) (lf 128658296594534) (lf 7969876242132420296752) (lf 1286173)) (node (lf 101717107859607) (lf 119859653853248) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 1103475377260806166) (lf 1728707) (lf 1728707)) (node (lf 3195173) (lf 828759097855049740) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3252619) (lf 6125039690877872898070) (lf 1597603)) (node (lf 12013838499) (lf 1026943867054456856) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118368) (lf 1008916274136907848) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53332690018337) (lf 114360618450986) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 918828891648401540) (lf 119858310512651) (lf 7305649328194964455450) (lf 918828891648401540)) (node (lf 129204361732267) (lf 8486511165991677591580) (lf 129204361732267) (lf 129204361732267)) (node (lf 4899512329) (lf 1117024657037197396) (lf 4899512329) (lf 4899512329)) (node (lf 1621357445350457416) (lf 5534689829625983565832) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 99516339626131) (lf 1035937874518523976) (lf 882806693040783396) (lf 99516339626131)) (node (lf 12953460911) (lf 1053947878001082420) (lf 12953460911) (lf 12953460911)) (node (lf 7449747535) (lf 1103503963624030216) (lf 7449747535) (lf 7449747535)) (node (lf 15973728446) (lf 7453376393276635529224) (lf 15973728446) (lf 15973728446))) (node (node (lf 121506572230805) (lf 85767544340504) (lf 999907981276201030) (lf 121506572230805)) (node (lf 16711622837) (lf 123157785346132) (lf 16711622837) (lf 16711622837)) (node (lf 14161600663) (lf 1103475377529241626) (lf 14161600663) (lf 14161600663)) (node (lf 3244337) (lf 7969903243938975268876) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 94560952975371) (lf 6494001593950499291158) (lf 10000375941)) (node (lf 15369281699) (lf 1053936881274028060) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 8486529204579442917448) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 1103500667773452336) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433759) (lf 119858848129076) (lf 909828290133966874) (lf 1433759)) (node (lf 26941055082509) (lf 1053941280394346540) (lf 26941055082509) (lf 26941055082509)) (node (lf 936859236700815496) (lf 1053967672163467360) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194343) (lf 7231799291609604079624) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282224791) (lf 126450682986507) (lf 7305703377987562766374) (lf 12282224791)) (node (lf 12148170915) (lf 1035926877187506228) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 1103490769752735756) (lf 16040845519) (lf 16040845519)) (node (lf 3293449) (lf 6493929530858903093260) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 1026919677798285336) (lf 7969885260326791331908) (lf 2214846491)) (node (lf 855786745484361882) (lf 1117018064396681316) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526963769369) (lf 1103486373048336416) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 7674539170375017906196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 125351036649483) (lf 7674638250666331865110) (lf 1122313)) (node (lf 56628540203047) (lf 1116994972639232028) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026932878649893058) (lf 1117012568046501964) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8634112179769926238370) (lf 111063425695806) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10805715085) (lf 1035927978913873974) (lf 7231871362397781671968) (lf 10805715085)) (node (lf 846773498580123788) (lf 1008900880974118956) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1053955576194228418) (lf 9150666050922397696102) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7583965233) (lf 8191075019440519381000) (lf 7583965233) (lf 7583965233))) (node (node (lf 10404098780955983101962) (lf 1035951068658057312) (lf 7305766430581369323562) (lf 10404098780955983101962)) (node (lf 99517816152213) (lf 8855464075059188760628) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178579145) (lf 134702523645972) (lf 132505178579145) (lf 132505178579145)) (node (lf 3293463) (lf 828750301761896460) (lf 3293463) (lf 3293463))) (node (node (lf 12819095703) (lf 119859652853784) (lf 7969930299621600002122) (lf 12819095703)) (node (lf 106115691405495) (lf 119859653017664) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253867210) (lf 134702523777060) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391821) (lf 6494019607249497178132) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 7674737328758622568468) (lf 286739)) (node (lf 864779649745649808) (lf 14630420504) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 175926222913568) (lf 8855464081656258527296) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321375) (lf 1103496269055787046) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000834017453136196747268) (lf 1035913683047514123) (lf 7969903249436533407766) (lf 81000834017453136196747268)) (node (lf 12416491657) (lf 1008892084881096732) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 128657893621844) (lf 1646665) (lf 1646665)) (node (lf 130857387475110) (lf 1103500669920936016) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 14161207443) (lf 119859652853771) (lf 7969885240535582031904) (lf 14161207443)) (node (lf 16040583343) (lf 102266661666868) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 1103473177297993736) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712106200) (lf 909828288926007304) (lf 16712106200) (lf 16712106200))) (node (node (lf 18143888187405) (lf 1080990361923141643) (lf 8781541988576371720240) (lf 18143888187405)) (node (lf 855785096552530086) (lf 918844287629230152) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48933972254741) (lf 134702523662358) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227943) (lf 909828289194442764) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 7231844335302459260950) (lf 1409359877)) (node (lf 15235080355) (lf 1117015860944044056) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 1080973869248577608) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 130853293113386) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 647185) (lf 128654403534859) (lf 7453232287984164061210) (lf 647185)) (node (lf 102816082649251) (lf 8486529180390187106332) (lf 102816082649251) (lf 102816082649251)) (node (lf 5973286921) (lf 1117015867520909408) (lf 5973286921) (lf 5973286921)) (node (lf 131407411962027) (lf 828743704423596040) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 98966516703378) (lf 119860458258443) (lf 7969849213937586257956) (lf 98966516703378)) (node (lf 11879686289) (lf 8265042163909842763828) (lf 11879686289) (lf 11879686289)) (node (lf 6375989319) (lf 1103466580496564236) (lf 6375989319) (lf 6375989319)) (node (lf 3252619) (lf 7969903241739952013320) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682645) (lf 1035913683047514136) (lf 999917876880851032) (lf 121506840682645)) (node (lf 105016045559979) (lf 136351925076052) (lf 105016045559979) (lf 105016045559979)) (node (lf 118761350283414) (lf 12349292570) (lf 118761350283414) (lf 118761350283414)) (node (lf 3391797) (lf 6051207677487115059220) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 12482445323) (lf 7969741119849947774998) (lf 13221666949)) (node (lf 11611185285) (lf 981883685282676764) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 1053968770064498760) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714698912) (lf 130853695766576) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1187857) (lf 1026919677798285323) (lf 7969876230037792391194) (lf 1187857)) (node (lf 1351106279510409228) (lf 9150404810258172526636) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1663051) (lf 8855473106447699329120) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 5903651732698609958920) (lf 16175194287) (lf 16175194287))) (node (node (lf 48929945346069) (lf 136347495596043) (lf 7969876236634862157862) (lf 48929945346069)) (node (lf 12282388627) (lf 1026940573888315444) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 1103500665357533196) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244301) (lf 7453160222693544607756) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1116991671687872536) (lf 8191291225207982391364) (lf 2080595991)) (node (lf 12685107357) (lf 131957100331120) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 108862389141536) (lf 16711885001) (lf 16711885001)) (node (lf 3506497) (lf 828750302298767380) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205138888510980100) (lf 131950455947288) (lf 909828289865531414) (lf 9740205138888510980100)) (node (lf 11745419427) (lf 8412580074508629049372) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878448541828) (lf 8486529206778466173004) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 125909316706469) (lf 130854635290686) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879456905) (lf 1116992771199516683) (lf 828755800662294560) (lf 11879456905)) (node (lf 3288719399) (lf 1008926174841929772) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 16442933274) (lf 1679437) (lf 1679437)) (node (lf 16175186096) (lf 6494001586253917896712) (lf 16175186096) (lf 16175186096))) (node (node (lf 120407194837147) (lf 1117015861950873696) (lf 7453376411968333201450) (lf 120407194837147)) (node (lf 9002857885867424759956) (lf 9150620987438333214772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132505178579089) (lf 1103490770289606676) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162395) (lf 7674566187574735667212) (lf 3162395) (lf 3162395))) (node (node (lf 53328528793625) (lf 1080969471201902616) (lf 8781623070961850581072) (lf 53328528793625)) (node (lf 106115691372719) (lf 128655746039872) (lf 106115691372719) (lf 106115691372719)) (node (lf 999919527894007962) (lf 1103489671851704356) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244369) (lf 828759098391920660) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 7674755343157132083220) (lf 1204357)) (node (lf 1008911880453079184) (lf 15704162328) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691389105) (lf 9150620994035402981440) (lf 106115691389105) (lf 106115691389105)) (node (lf 1827035) (lf 1103512761730449446) (lf 1827035) (lf 1827035))) (node (node (lf 112710479126669) (lf 810742499986800684) (lf 6272613645666841002010) (lf 112710479126669)) (node (lf 96768164659336) (lf 1080949679992766492) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436416071) (lf 128658162090068) (lf 5436416071) (lf 5436416071)) (node (lf 6913040457) (lf 1103503968992739416) (lf 6913040457) (lf 6913040457))) (node (node (lf 1220629) (lf 1035933474257109003) (lf 7969930276531855818784) (lf 1220629)) (node (lf 11215908654132681342992) (lf 128655344173108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 936861435992506508) (lf 1103486371437723656) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007229) (lf 7231979435594699227144) (lf 2007229) (lf 2007229))) (node (node (lf 1279038238836817932) (lf 136355146424440) (lf 882809992917844030) (lf 1279038238836817932)) (node (lf 855784546461073558) (lf 1026930678686318664) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 186922681532436) (lf 1103492969447112726) (lf 186922681532436) (lf 186922681532436)) (node (lf 3162411) (lf 7969849200743446724620) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 8191075027137100775446) (lf 2483134469)) (node (lf 1351717) (lf 1117018059967332376) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 1035947774485250120) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 104465416306736) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 81605370723245044590002182) (lf 819754097288069172) (lf 7305676349792728727578) (lf 81605370723245044590002182)) (node (lf 1053937981860438178) (lf 1053968767111708700) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 119311039013063) (lf 1117018066544164964) (lf 119311039013063) (lf 119311039013063)) (node (lf 130857656139946) (lf 7453151213295266594824) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1237015) (lf 1117004866834595916) (lf 7969885242734605287460) (lf 1237015)) (node (lf 132503030833297) (lf 8855337974269622157364) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027448519) (lf 1103473177566429196) (lf 14027448519) (lf 14027448519)) (node (lf 3449251) (lf 7305577262904345001996) (lf 3449251) (lf 3449251))) (node (node (lf 121506572181645) (lf 900814488306286616) (lf 7674737351848366751806) (lf 121506572181645)) (node (lf 105015911276715) (lf 15705260218) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287332425) (lf 130852219371546) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522869) (lf 7305586274501646270484) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 112159246352408) (lf 7231889371298733047830) (lf 73735)) (node (lf 15369281669) (lf 8855247889082935050268) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 1117021363871088712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772459235) (lf 134704134553680) (lf 15772459235) (lf 15772459235))) (node (node (lf 5435957261) (lf 1080962874132037643) (lf 7969903251635556663322) (lf 5435957261)) (node (lf 103915460059301) (lf 9150449846254446313516) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206509478091) (lf 1053968771943546980) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943823) (lf 7969687068957837836296) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143619751945) (lf 126458468032614) (lf 7969930279830390702118) (lf 18143619751945)) (node (lf 1482805) (lf 1117012566435889204) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298454544) (lf 1103464382010146836) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3260687) (lf 6272586616372495335436) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 14631256088) (lf 8191264204709729747014) (lf 6375858207)) (node (lf 12685058221) (lf 981894682815037504) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350171) (lf 1103500666699710496) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162439) (lf 7969714097152671875092) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13490004101) (lf 810733703893778460) (lf 7674701301061115166742) (lf 13490004101)) (node (lf 15503581351) (lf 9150449837458353291292) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 1053968770332934220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155788124324) (lf 1103500669115629636) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 14027202705) (lf 12482936843) (lf 7969786161343779700768) (lf 14027202705)) (node (lf 4228243499) (lf 1080983768879988780) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 2007224) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 7674593206973476683784) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776339) (lf 128658162089991) (lf 7969903260431649685546) (lf 102815008776339)) (node (lf 1499191) (lf 1035930181091246134) (lf 1499191) (lf 1499191)) (node (lf 132506252353681) (lf 1103500665894404116) (lf 132506252353681) (lf 132506252353681)) (node (lf 3391773) (lf 6272640659568023879692) (lf 3391773) (lf 3391773))) (node (node (lf 53330676293661) (lf 1008916274136809496) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 1026940574693621824) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 1103496268921569316) (lf 15101305037) (lf 15101305037)) (node (lf 3473749) (lf 891813891221798932) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 6272586621870053474326) (lf 1335431)) (node (lf 2885984291) (lf 125358956118040) (lf 2885984291) (lf 2885984291)) (node (lf 106115557171361) (lf 918844280784126024) (lf 106115557171361) (lf 106115557171361)) (node (lf 1827023) (lf 12349423658) (lf 1827023) (lf 1827023))) (node (node (lf 112711552835717) (lf 900814492534374444) (lf 7453205266386399789082) (lf 112711552835717)) (node (lf 1400875) (lf 128657491460124) (lf 1400875) (lf 1400875)) (node (lf 4899528713) (lf 1080990361923141716) (lf 4899528713) (lf 4899528713)) (node (lf 8121098341) (lf 5903588682303826657288) (lf 8121098341) (lf 8121098341))) (node (node (lf 46732801187861) (lf 119860190306376) (lf 7305676355290286866468) (lf 46732801187861)) (node (lf 11216124835161333661712) (lf 864790090139303988) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1695823) (lf 1103492968507588616) (lf 1695823) (lf 1695823)) (node (lf 1949918) (lf 7674728314962298044424) (lf 1949918) (lf 1949918))) (node (node (lf 103914654638235) (lf 1117024657037197323) (lf 972885284000301124) (lf 103914654638235)) (node (lf 136902151184567) (lf 1026932877709574220) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967054535) (lf 1103503964563554326) (lf 14967054535) (lf 14967054535)) (node (lf 3457325) (lf 7453376395475658784780) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 85770966892555) (lf 7305649325995941199894) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 131957099724824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 8412724213885960978504) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 1103492971191943216) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1695889) (lf 900818890580885556) (lf 8191120065332397817882) (lf 1695889)) (node (lf 1417261) (lf 1117021360918298652) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 131957100593264) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192090855) (lf 5903633718300100444168) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10256524826167014998022) (lf 123154362794068) (lf 7969930278730879074340) (lf 10256524826167014998022)) (node (lf 132504104607889) (lf 9150503893848021368884) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972619) (lf 96766418878476) (lf 14966972619) (lf 14966972619)) (node (lf 3178761) (lf 5903633720499123699724) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939724) (lf 1026915279751708696) (lf 7969930293024530235454) (lf 8117414157133615939724)) (node (lf 855787295844221098) (lf 1117015865373425760) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 48933972287513) (lf 1103478676466827296) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522871) (lf 6272586620770541846548) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122439) (lf 14629928971) (lf 7969759134248457289750) (lf 1122439)) (node (lf 125906229436549) (lf 119859250954268) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 1080976068271833164) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 134706147819630) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288604689) (lf 900819990092513334) (lf 6125057710773940551712) (lf 3288604689)) (node (lf 103915728511117) (lf 1053952275510788140) (lf 103915728511117) (lf 103915728511117)) (node (lf 129206509461699) (lf 1117021365750136932) (lf 129206509461699) (lf 129206509461699)) (node (lf 8855513644349823500462) (lf 7231844327605877866504) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330573015638421454868) (lf 136354072682616) (lf 7969786166841337839658) (lf 10330573015638421454868)) (node (lf 169328347742228) (lf 8855446060660679245876) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085573321) (lf 90169885884436) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162391) (lf 7453178237092054122508) (lf 3162391) (lf 3162391))) (node (node (lf 14966595743) (lf 15704997912) (lf 8781587036667273412678) (lf 14966595743)) (node (lf 1564735) (lf 9150485886046581620800) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 130852622024736) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293511) (lf 828752501322055700) (lf 3293511) (lf 3293511)))) (node (node (node (lf 221195) (lf 864776894657298443) (lf 7969876227838769135638) (lf 221195)) (node (lf 11879637157) (lf 1053952274437046300) (lf 11879637157) (lf 11879637157)) (node (lf 13490512067) (lf 9150666036628746534988) (lf 13490512067) (lf 13490512067)) (node (lf 6912794663) (lf 1103496271203270726) (lf 6912794663) (lf 6912794663))) (node (node (lf 1812111379) (lf 126456320278539) (lf 972878685319921696) (lf 1812111379)) (node (lf 11879702695) (lf 8486529189186280128556) (lf 11879702695) (lf 11879702695)) (node (lf 1495237412451287052) (lf 1103458883646619656) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 7305676339897124077576) (lf 1859763) (lf 1859763))) (node (node (lf 837756402579759250) (lf 1080989263955099748) (lf 972878686393663536) (lf 837756402579759250)) (node (lf 105015777091763) (lf 8855464076158700388406) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609906966672) (lf 1103469879702585366) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3522845) (lf 828755799320117260) (lf 3522845) (lf 3522845))) (node (node (lf 87046201075363972919820304) (lf 1080973869248479256) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819325087) (lf 1117012567241195584) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1103512761596231716) (lf 1826911) (lf 1826911)) (node (lf 3277151) (lf 999900282278887444) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p35718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cb602b81c701b6055c017818925a54cae18386c107da0af23f2c05b0fc9059e0e38166a45303d491446738e0e19ca1b8c70906e10dce384837284fb018c13e448d80ca12320a4c061029101ee02f807a8cef1c1c33b46758e0e19d21b7c70906dd0dd6384837486db1c241b6523b8e1248ea300c0450c0147d603191f4a6530c3c962532782ba07f2992c06103b60522969d2d300d54c8e0ed879180c21e420b3c07f01fe06240b352bb8cc600a23cfc8230f3d06ee06d92ba837306ec38c81b88e1f173c38747a585e2037c20483168f2f1e5c15147998f4a1e62990c64904254c7e0ef863f04214c762c285eea63716142f6528d8d821c923e2c8010f891e3e17c805b03a20f843c7928ca6331c64212478f8f1e209c3e1476f906a1dba98bc07d01aa0b1c01b8088a62b03f40a5813ca6270094237531180c6076c1c38148a61f076c066530d804e11ba985c4870b5d48560229214a61319ac66c426b80b609aa983c0f70a6e0332982c0f7260714e40665301864e033297fc32901994bf631f85aea5f71f5c39f472f8202073c39752f78bfe16ca3f2c2f525191f6e3ec8755906e1f923a8c2fd01990cde19b80cc816f02dc3a88755106a209c39f87db25ee11d297cc06305fe033297bc00700dd000e1bc8002a5eb00b404652f380ae126423b47ed8fda154a978c56f01991d6e3ad80b6a5df02dc3a888350e7e01ba976c05702a204fa975c751016d4a46948826aa5d30134973c36b02554b8602b92e0a5cb1d0c3d352e382a20364039c05700e54b86018806aa5bf054406c82ef00054a66204831c8f2718a42ab400380ae000c400879304d2003c00292988007015c3a3876700054b7695287728eeb074403f8774a5b7089417352d982064b0a3f0c7c70fc11dd61f081670f8a20043ba47538ea602da96bc3030dd94b56967840ea5a74af40fd52d18e861d3a150c08105414ae6952878285bb03a416e92b8a59f20b43e552cda59a272c5a4811b14a94b369668119023a2a52966ca17023e26c239dc73b0ff1491e2c1862e905b20bc41647598eb202da3f9c8390fe51e5e3cb9247062d4b2e34a8bc2a59309fc1c752c78ad61bca962c53b01991e2e072878aa58701840f3838502914b0641a8796a57f209c3c752bd8f061d0e4138742a577016c95d472f80b21cba3b1c0f50c92085a397c0b70eaa1cbc3b18140a47f010491f52bb805e01aa3a6c8370e994a2e9458318a573012405152b7906e1e62957c05b255d4a8e06a82c706311e2e01f80a28e6b00fc02081c08e671f8405b87350eb51ca63c587930e521ccc39f87df25454ad63aa80b6a5474a8c03752b3904e1f6a958c79310021f7a957c22104d54ab621a847c800701ac001813ca557022418b92a98e9a1e9641b87a4a54f14d406647578eae02da952c8270ec51d5e3ab923d02791eae39987aaa547001c23b475f906a1d7a94dc05925354a2603580b725121cfa94bd2970f154a861858392a53f20d43c54771906e1dc23ebc8350fad4a760b480b70ee220dc3a9529b820202dc3aa872f0ec604fa3c8c10302911d963b2881b0f214a6609e806b0ebe4a5e41a873ea52b1e043aec8370eb94a4e3998792a5231e4c05b87330eb14a3e18382b8a51b0884134528b816e1e8c944c8350ea1208602380a28e731ce4410528784aa49323dfc6c70e411cf639e87be8e771cec418528583ea18ba941c0970a394a0641587af90721eba93ec70924f91cde41687370f96102a93fc311081549f61a1836e8e231c14388527b845200a293cc8070e761f3c206483b83f210323dcc83b0f711ec63d8840d0e6e1f2a93bc5f30e3549d62b786f28feb20bc3fa476b8e761daa939c7050e1d49c61e083c306a20ada937d2690e0549b63bc926b905e1ec2195c33f06560332934c023004a199a933c23306120ada901c6f7240549961ea871aa4c70c1c15a5261860a0ada92fc5f309ba14522c1c82d105e20122bcc579017e160a338c7070ce1497600b802508d1496e1138225078949661e083c524af089492ac307056d0b5e11282d70569494e1f683c0a4a316a42d28114a44710fc911524f8a7a10fc276524d8e120e8c1e8836c98e731cc925d24b0d261a7c63d524b98fe1a5463c4c7398ea31cc34c8c6ea493492479884971e554926254849b1e510006002800105de09ac18c878b248f20d43d15245879a0f1218dc2f106360f8c3d187c1906a1f02921c3d30e35490605f80c9042148fe02f80ed00f548f640d8764a4770f2c1a2836ca47303140144229844e08a438152378a7e13b291ac6ed0dea0c0c919c547019948c62fb8518a45f1bf42d6460181da017c260807a8aab14942aa86010fda1ff641a87fca45b040c096522b8bee147210cc0b901820852109c2190176084a389c7050e2548a632085390b01489e0638214a44b03cc1a052238a7a1392910c6470e35487e31c871aa43b1c2412a8676a437077c108863b0e35484e21c9212a43314dc03284b1086e123290bc05f0a6e12e4246521580be03c425f807aa427140c908c53509c9483e2c385890e021be41b6920d84be092c014520b8b8e1c32904c5fb240f0f6c38d52058df2480e1ea92018bf61c6a8ffc309057147f611582b4a3f717dc38d51f98abe15cc06651f7822606028fac22b060a09f28f9c315059147c62a6855118d9) (ReplayFast.packedGroup 6 0x4140bf412f826a005c09742d786120b5aa21c0eb0afd11c621f848c88cf119c00d8470a88303ac053543f8096142ca1ec43908d150ee3db8358a8731bfc33a44ff88aa13faa1bc175038150d619d86eea8670f4412a8374a86303cc32581df246950be2b88652a85b1bf4339867100a210ec234542b87a21c6aa14c34306e1509e1e8836ea84b0ab492254238b6a192aa10c6570d69507e1058426a83b17cc26e85e6a83717d4a0b54198cb219c2a0bc1750bd1505631a85838b061c32a09c65b005150463fc88310e19503e19d842ca81b1c1c38d540b90061fcc2c9540983f218d2a03c65b0cb200a2a02c5490c69500e0ba93ff8b0a17a29f4c60d0c9d0cde1928336a7c30f3438d52cf8d9e1b34066898912d315dc32748ff8d9e0332447c8ff111e25a430693e10e3d33ce38692cf0819262610482030199256618a82ca92670c3c36f48ff911e25a449989592766223c4b4860713121c8c38f86b111fd264e08f819691ff01fc0408cf31b5223fc1d8871a93131c7c2a089758dbe251e1878722926717c44ac491787be1032469c6f70d6922b615686b6911f2624499895927fe245c47f88ad0e361be43828947132616e49f393eb111e05d430b85e8915b01f404093e9079a0f2c3bd88ad11a61e7c1668237047625d4a00c6570ce54ffe47f895927f30fb49fbc6170e45263e15683be926724cc9fb888e92674fe448b93eb0ef61fac4ac808300fa17cc49993f109fa263c9fec54927f71b0437653f980fe020c47f83ed0e4625642eb85d51b694fde2fa8958a7eb0c249f9c225056d4fc6041807d27d94fbe1968424a7cf4f9c3bc53ed8a9e13f29f5c07f00fa06529f4c07f00fa0f3c447819583ee06529f3c82d0e194f9629c93e38aee03329f0c6c113114f7e2a086de8017016c3ef92b325264ad4005826aa7bb039c06653db8be617b29ecc04b01494f5e27484ed087248aa9bdc0f526f54f5621a849f27a711dc9e8d2fb00dd4c0e0ef80f526054f3e01980db279b129c03753cb8cba1ad23acc2f108121d649e4c7c507c14f1e2fc81c2a78b17c42fb8181002e02929e1c03f01494f0618186eb0a761b7a30ac615277f16142f353bd83c2042c0bf53bb8bc247da9dcc1e102914ede20481cb25a54ed60e9837902794ece2c285f10c0a179a9d8c17f0306044c2f352bb806201ba8f4c6652575474e8f485250a5e474a8f4d1e90a46475a9d7c6830e054eb6384871aa75706cc0d8871aa5334a6495753a98c1a192a220c44308821c0a94ec08105ee4a729d3c3d906d94e9694b826aa74714440d980a48ecb0de407e87e50eca04f29d0d2f308d11086210871aa73f14dc246539d8a72130c2c0539b8d9a1c7a9ccc06501994e5e10e92e1272b4a5c134539386860db29c8c06103ce03329c7c641042d4e3620e871aa717183439152e7809a040c973538983d205229c3c6d70e3d4e1632b8670a7071b0435c530f80c24c3a9c0c4ef01154dfe068802d00d54df6065857aa6f7190410a537983d61012007c2f70ede4b040e8800f054507460e88168a6ef0fac0665375860207ac982523383d648ca9b9c12d026a041c1b65371886211d29b7c6c301994db60288468a653079c0309328a6d707f4045874d0f014da6979846ca6cf0e243815233861e48ca9b2c6570d7546862d191a0895712ac315807326c74af40fe51eba3da14cc8f5536186ee10129afc67f1f3d4d761ac87af0f92102a9adc62b03f94d6629b857aa6af03ac0db851101494d5621b846888d7009c23552b98c4e07f495c813e8fdb1f8c3f65353804609829a8c127048a00a2092c58f02494b7609f92dd02d14d3e35d86570cca09829a6c22904c14d2e0379349a52e1f929a3c74300dd4d162a2843709194d0e384870507554d06202830f0e3d4bb61c292eca67f4cdc9108216a67b079c3c8533b8ae21bd299cc5670de94cde02480e705c206c40515335804604341b78260a407117c9018670a6671d0c0355331838e062401792d2a65f03ac28780a6a62b10dc236530780d61cfc3af881a8f2f0204160821f0f2d4bd62fb8214a5e710f421d8702a5db4b0c08683c525d7101418792df8c1a1c7a95bc73f0ebe04fa958c37b0f721eb2956c0f50af54aae9588476a5331e3495b82a28f2f0bb43cb529180fa4aaa41cc05b25211ca602e87288f2714943c9483785e24a6241ac5330c0520be29592ac904f072498a482380ca4c1a40dc1c925d920660e492de902f148c979481580fa4bd2037c05700dd01ae02b806a80e3015c038406d80ae01b2134c05b04d1023603e808c811f01f4047416980fe05a20b5c07f02d511e602e847888ef017423b408980fa022223ac05d08e911f602e847c88f7017423d426d80b609b20a0c059028104fe02c813e827b016409e44d181061342045c07d011520362a784f885470204151470f8e0a1c3a3dec82f0f791f9e41c87e68f3720e43cd477790721dda396c8270e59202641388148fc720d497547d3906a1f8a3e8c7d30fa11ede3e987b68eff1f4c3bf476d8fa61db2403c809100d1fe640487f88efb20243be47eb90461faa400c82310191f1e3e388188fe31f1c3f847ff9002205a3c4c8010f111f5640d87fe8f0b206c3c2472b906e1caa3c3c8370fa91cc641b878680271cc4009472d8e5a004a395c72b00254b4e06c805725a5)) (q (ReplayFast.packedGroup 6 0x52c76254f580c240dc02f8edaa897007400a812d07b204c281bd03702a2055c7da50379f9e05348164fd991a254ec4464ecb9d96052c75c4fbd829a41c275ec0c10172242610b83d50421238e1d4801d002a242442888e2921301940309089206e127c88848e3829a05447ec4851874e04c2319c0c101721c441d394e1042e2424319886110a207dc47188409d630f6ca2548e3803a0054098884d11970f3c42e88bb8bea05d40de4633921218cc38883a129c20e9c2da806500c6017c00e801511ba22ec0fc88cb1d6204c4a988fbd11c60474aa58ebd1d831c743474eb180c6018402f801d002a3b040a581311d5922ee38894e1121218cc1d3806300be007400a88bb1d62245409895312a863ef6032805f003a00540989531023a19fc75a4eb18e220e9ca7088bb0742242446e863300ca018c02f801d002a1a3c0989531023a3af4756871d11c7018402f801d002a04c4a98811d1d4e0de475848dd91c607e446e49098c66030405c871129c2085c1d080c500ca018c02f8ed91dc63b8433f890911ce5514387858092131c4406080b929c2085c319805f1dce019477080631db219fc0308ebf074e16d41bc8edd0e3a1a3caa546338e2253841d385b500c6017ca7a890910c221443198848921316d438883a729c253d44848fbd0b9e248caa488be9213018c02f88c3127e2424319c6331006202c3d787d106b2103c11b8311052d53d67de94e10e1e4446491885503f2241a7dec01d002a1c441d38131018202e4a7082170b6a018c030805f2a56552caa691111f7a218442888490c5a200c40587af0fa20d6411b82970622102c1ef872110d71b044354fbd82a2055c24f8fbca223123c06280b92a2e15ec00e8015026203040328061093e129c81891111fa6440c30b814d29ea143c28681c303720f3c0c2551780ca018ca8b554d891e030405c8217018a019403185812a9a545ea8b867f2219553606280b9091e1604030954f0d3621baa95c48f018a02e40308021002a54a4aa2846d0b0254acaa6954f82a2055c7dc554d894e4412aa5c96710d22454468894503f2552608e863306b6551e9358804aa8b019403186c70d1d550e08e8eacaa83143438d553f8e3617ec234553d87961c6aa9dc3d9240154e61f69537879210a243bc87729e954d62fa871aaa67018c03083fb06960e5aa98c859127e07e4484552f80ca018402f906d1e1a054487d552d80c601841a18392aa57215443786a110c954a603280632a4f195434655258d621acc344552385de20e2394c72904d5548637e87010469547e1e683c0aa3b08749a3c2fb04d51fbe9a387eeaa3700fc072807aa47348e424655198a8a1232a8bd0e9093243aaa8ac6d30cba1a22a89c50b2a2310e4272550f81fe06340b445e18bc20612a86c0a3014e542e1e79200aa13039c0ce80a2aa0f161c2238702aa0b013c23752dd8be6135430a4101839e04040c4814b25b9540ea7d8702aa03172c325947923f153fe106856d0c9d53f61ed81bf278e04140c24c19982a1b4460c54fb8a821ab422384e6a9f32624a7454f7a9ee53e44d6811d152153e608c811f142553de4e38a5102362d12a7ac84110b2047c4244877a9ea21dc08e8882a9eb046c08c88c2a9e70f2438d54f18d8e1c7aa77c3a10e2516562ca94ed8ff653ae3db835ca9d317e432754e787e61c8aa72c5850bce11c42d95281a5020d72a71c1dd28d153861d4871085af195c9b282d70d69537e32a8670a87b19cc338805128795376935835aa9b7116c2318028a627005c98954d9809602aaa1dd43b1021535e1268374a9ab121c34653a5a74a01baa69c5ff0c6153461e8836c9eff0b1c7bf54cf8dfa16caa66c2f50fc5532e2e68712a993159432954c78bf61462a62c4550b21530e19d86f4a983121c26454bf8d7e1bbaa5ec5c129770474a5b54b9823e52de1ad87b7296b20cc38654b382320d6aa58c593295f0d6c3db87faa7ab14a49ea54ad8b0a185c2f7473d86fa1c3439e8832a8571c24a1554aba822164aa54c60d0c99529e39d85929ec3063c0c48f60a94b1b043794f918a9e021c7c854a3831a3dc2a50c04b014d527e11882330e05527638182330789526ea2083db0149526607b857ea92f139c27694958be64ffaa49c0830a561f8aa48c10d03ce0e240a4548f83c60eec0bf548d81e6522e0ee80cca91303cc0ef80cca90f0bf41689485844a0ad2a41c04300f55206351869f18a1312e34c869d0d2a312aa3cc06128f151f60ee947d0756083c10b83d90bf24eb2a3fd1f5052d3cd637e868c89e713cc2788f34a8fb077410b947b8b9a49caa3cc0650b61422e2a2871ea097422c33e904aa8ef148c24c93d108f551d62cf84430e3e1a0c24654738b3e1a22a38c04d026151be343827ca8db0c04202546ba6661d3a9c0d2d101114dee068802d26f619042bd81872701049601d8124a8d30c1c06641b38c7606cc10a54678e561d02a32c0fd031a073c96e546380a200a2a30c65f0e051e6604c82e685430bb418b87990541517e176821f05820a82a2ec5310cf611daa2dc6e5063911c629e84709f7b3eec7de859f1f6d51661a183d906dd515e0f183bb060e1012a2ac3bb24c5514ea05862ca8a3172c234544fa4d61f2aa26c427035e1c6aa25c5fb0142070aa24c42d26ea194aa23c3a90e255116126836c826b) (q (ReplayFast.packedGroup 6 0x14bc2498eb31de63b1c0d781d50cfe3b7c23e8f030dd61a3c792891512cd11f633f82ef01be002c23e800d0022548a809c06500be404aab2c75910a251f6032805f22733ae478e84a11e51404eab48f0c894721443ac957700ca017c84084a3202644e475a536b858a3c141458eeaa3370194031868ca02755dc3ac88510946404a77dc2ef1df5128e00e80150c8617e409684a2a0271d64428901321021c6a75cc4972ad9128e02f84a31d71420602f801d002a1c240988d009df70bd477d501380be124ca258eb290a3129c4284fe386f22062046c2c70119214624f875900ca214475bc4ad23893ab620c947c90a301943ac849f200a123c06280b92aca01943ac849f233655dc802806120f2007400a8649220605443ed885110e11f6e34e86a310d2537c43241af835e555a3acc48f0042005423486370eb2123c00e80152af204c41b5802108da17fc41786728eb33f8c31b8759093e017c277852f00c6015475c8ead0a063adc21a87da9fc7125c3acc06500be1d647f1900f095a3ad2800c21d04d13f8e2479080905f019403094ce8eb355dc31b848f105e4204321806511be1c6c3248021002a3f4c3ac84689f6f030400e81851d9f0f3c0c0475980be019475a80611f6e054406c81d50c4617fc06084ef0a06143c2b5900d1e6e020c295802d1d9e3f0c3ac93b1030e4daa3acc05f00ca3ad406c80611f6e018c7f180c3017201541e483cd07620d048008ff106f21d62767c1511d9d20be24786370bfe017c03280c5017215ecab08eb50a1e01847db850d11be008400a846d0e3654a475e94e51fa6340c0a890128fb719fc3ed882e8eab1d542684ff79d5e3fdc24c8ffaaaf3123c0329579093e42047fb557980be4204757473b8e761642767c0d91d9d06be06080b9035e0842abbc6372aeb17fca3c55738936129478e55718932406aa9dc06500be127c9245363894e12bc8e351cfa6c6127c8e7536380ca017c92452af85ea4aba48cc99d062a24628e7c06512dd000e0e98002a103008400a908092c717dc234463792c618dc8e4c60d28f1441676a83cd02fd3c8eaac8f2a9d531b4439048df80420054383846c8c6f258c46f848f00ca017c01080150c6e3aa431e8f2d092642047914ea98c6e237c8828ea8a34f007400a8709026144e6a25871aa21305d41a583c0a20b123c02f8021002a125c24990811e3d3aa631b805f00ca258c3068f2c8c6f129c31b4d23893e468a31bc8df12c6348c7548637003a0054a2593ad02613aa62478021002a3aa488284992102473c3249108a20b0194010801523924206ab084689d533aa40328061003a005406c849f234e42240e48131025a0dac0c3913926c64b82754c48f0042007400a8ea908da11a4098812d0e0e54ea754c06500c2420424c91c920f218fc7545081a102473c83e863f02a24412840c63d0c9242040a8910892c7348c4b1556989263c2aaacc4931e41552e3d7835a92df12b425791da91bf019402f88df1d6a25bc256900e92df237c691896ea02701947e18fd30372552c79b496f80be019475a9013095e404431e89638c6625bc34e86a312c5237e24f88de9d9f062c767554b831621024b1c9672a52258a691c6231a3a552caac8d2300be018c75680651d6a123c0108015092619fcab48eb2aadf123c2e94d238c46348aaacc6230c66556248ac6bd00ca018c33d868f10d207e4a1a8914aadb124c78f4f2589263c92ab5c36b28e155a6236952928a62512691d54b1a45559e32a86729a47123c69180c501725596ab0857aaac71bf42d75561803a0054098812d2abf1c24a9d4d239a3a017c691555b85f2000aaa5cd1d2a96123c31984af093e174c06280b900ca476caa28580aa97347424780c50172019424f84af094e556caa58e83238e476c887955d8af63af4aa0555b891e18cc2e984af0c660194030908702a221c434e8868aab3170c2db894caaaf3af438d5553818202e410b546b895e51aaaa5c6330ba543e6835815121f151ae24f91a4a223129c24f919aa13b12b47864ee7a2c60b0c8be4ecf805a51ac0454ec19d8242740c68f6a9d83063c0c48f5c9d5305448814e9f89ba1ad268ec4ad00ca125c02f8d1c9d3b028428e47db8fb6134274dc43509a1340e060801d0302542c0c249238e0216ca483c82b11c71ebc1ac48df80be340a46ec86b1d563a6c0c58ea890d721ac74f818d1d9d21ae0c781891d3918cea7092730c66030405c886b042e173c9e988dd11be241c38888e30c2e247a483d1111246241c06080b9042e0194031806100be3b9c76c8ee11d7e19fc1bc8ec1124d237e06080b9042e007400a84ad2a96554c0a588df02620e9caaac06500be125c78648df80ca017caaa48dd818202e410b88df11ba12b4aa55555892e3ad29e9c3a10e213b76008800527a53b067608edcaaa70194030805f092e3b22aa5c06500be125c770486b8c66554c2a4954b10d61bb2aa9c70f10a922ee1e788baaaa3115c3c3874089470194aa8849909464012aa8c06500be3ad42488eb2a9eb018402f94f4aa9b1cfc3eb8474873f0e7c388554b90c21544437554980ca017c265554380ca017c79986811e554b9697283188c6718cc939553180c6018402f8ef9209e05448764ee7818202e402f81f9042e3b9aa95cf1302a63b12a7ad03729ea3abc030805f2a2f) (ReplayFast.packedGroup 6 0x1f1400181bb095e46320ddc003091e1e0c46f808f035e004c0dd8065091e031405c8015103625bc2bd949b244106ee759848f00ca25bc75b8ec7095e053406d80c5018202e4032806300aa454c49f91d505de06ec20c873f0e821d349bd8eb523c13b1e01080150a0611a275bc4af1f453ad60ea94929d67019403084af210d000e247878311be06bc009808f12c6000a3aec1d50279000e3e2806500c61d740a680fd00061064aa9863f095a45448c591dd0376075495b40038eba019403184ad22a2462c8db82ef01b6000a3aec06500c21d723c1c08f00260194247878326c6258c4284ea3879e21326d8c315081d261e320947892cf082c1d1887692c7031406080b90c9208442bd85fb2aad24fe06d806500c60184843915323720bbc00147c58f061f12428c4a71d6d1f16032848f0042005442887c508d24d8a48ac28b0ce51f1621195530c8a1f12428c423104e030405c87c50e36083c1ed806512de108c41380c301720d0438d856b1d791f163e2842300ca030c06080b900c2007caa9820f0c921c6c1e783db056a0a2c2569085226a3e848b8814d058a21123e2c4230f061f12413c0c1017217ec97a481b92de143c9b147c5818202e49d5820e8f07123c03288df02811e060e9955a811f023c3b2c0651b9d1d762569084811f023c25680128947055c017847d83924b4a047c08f002606bc0308065210a03f40ab82e181b200bc98342df8be614620e3c0c301820ec4202408f891e031406180c1017201940318061003a007c04781c9038e072c0e6902120ea422416f8fb70762178c0bf871d0c0e0f6c2c082b50d725514825898685bf023c0e4806100ca07348448d95002606bc90f806100ca055c06c802f091e031405c857b09de129c83c806b0a1e1d047a6874d024505062538e70811f0b7c24780c50172023c2bd84ef002606bc0ab80d9005e0194030806b0e7e1d043af874d024605047a642df818a02e4247808f0af6004c0d7815701b200bc03280610a1e01ac39f875f094e41e40a0c0fd1035023e00981af02ae03640178141011d0b6e321871a82834ccc3c1408f8c46004c0d7815701b20304032806300c200740fe8187031e023c7bc8ec11e9a05fc0a083b1076a3e543b28f80828303040c3801d00ca06bc009808f1d8206042f8818f00ca351c38d408f8312061c06080b9003a005405285f70a1e141c0478141276606020a0c0651b621c6a047c0b9030e0054051818902ae036401780c100ca018c0308055003a0b6c17083cd02fe434485390b7219a42b4810843325c203f439587408027019402f81af018602e400a8d1b1e1a023c79581411dc2004c2518f290c8611f406980df1d463c1438d938d05be526c2b5834088fb190c311805f00ca0184764814b1a3611f438d44a38c46017c03280611d92072407e814b027e4a943c18d1b018202e407081fd08fa061c0c781891d463b549e2871a8027017c03280611d9206bc78681411dc2072407e814b027e1d9c3d5923d0ec2123c0098d1d1e51004e02f80651dc2031405c857b0b021b8400984a3006a00ec751850f1e39128e277874d00be01940308ec901fa018c77a805502463a8c2878f1d0a0e128c7938eff08661caa251c0b9002a028c15f806300ca017c77a82d51e0a0bbc06f83188247063c251401389de1d743a6805f00ca01847648ee1029603f40318ef5022e030c02a8015003e061c75887811d46143c2838f1d1e4e00ec21981230e56020c00983571dfe087415b8eeb270a0982395c08104421caa3c0c0350947034c045414180ca017c0308ec901fa128caa9840700be01940308ec908323c640e980631dea108c78282ef06f205049e487668947019402f808f1e5619240308ec90c7e3cb40ea84a2811f017c03280611d92123c06080b9004200540a788270b6e163c78e8469011e1f143c085f704211f1602f806500c23b240a785b50182007442888611daa16c430281808f03017c0328d1b0e36017c03280611d9203f40318ef50f0204fc3b387c5122a3b543ac8f1905f20de41f2491580be01940308ec90042005423480631dea02e403f94651d4650fc28780a31e4e3ca416d82df0a423c1477d80e32535023e247882700420054032805f0b1e3c7423484ef0b6e0184764814f01fa045c061801f030e17ec48a8ea3006a258c49f8ed50382073c1e783db027e0ad43b08eff0e9a022c04780d526d5258e02f80651d46045c77081c301a611f249fc05f00ca346c0cf871a922b123c010801508d2019402f850f09523ca2413c8271275214602f806500c23b240a78ee103122102413c5b500ca01842d885ff0c0a18cc49f85c312991d66060801d0eb11e0602f806500c23b24060801d03a6073c78c8ed50eb3067c1d8817e8c6f008400a89628947017c0328f290c7e3cb4292864500c63bd468d848f0186030405c80550042005400f947d08d21c6c277841f041e061c0d883cf07b63a8c15a807d006a035c0458eff299a1d2a23ec05f00ca018476481c901fa018c77a80c30182015423e81fd0f061e049528771104e4ed41bb8f19082210141d881671da911f6032805f031e3a8c06080b900ca017c00e8015030e062488280a2835f123c06280b900ca017c31b875910a2128cab2857b035e558475a41afa102123c06280b90b020194031806100be)))) (q (q (ReplayFast.packedGroup 6 0x16ca840d3bd0b6541e62dc85bb139d41d62fc94fca097094c9a85021839a4ae2255c0dd0955404e08193349fb30354948473b8a821cea7dec0e328b53ede06c93269e6b0374a3b4c4b8dfe312a046c03701191cae02d872a9e67127c9b14f2f8d2a52020d9c1df03653cb6180948c9e57055c998479381c21e4a41bc0df106d3bb62fa8eec85c307941704e9d8bf63a72794c30d28dd3c9e2fa94029e4b042c9dc4f1d874650ca78dc0e72745205606888149e1f0f249294f018d02223a681c3451a05044e0f281129dff07949dd4efb808e4d5a77cc6af24cd3bde18291fc9deb01241304ef389d2139c0138445282e0aea776c1750bd53bae0ba8edd8bd21c041e24ed78a8e3b5618480cc9d9349b41ad4ec78a9e18b275ec23b05993ae610594e89d6f51cc9394eb5810201f4759c23b1d4b0b34751c79d1d4349ac1ac4e9b86960e3a68ec3ed0e41341e1f987209a070f2c1df4c4b87820f1c1e69266988f1bfc346496f83920544aad496781b61ca24b1c34507960f0249fc0eb0151237e16087a490d7150418486b10dbd1ca676e872890c3161430b85aa90af185c9ff483d809a04ca413c69f0d322f023edc9a7134a16f44da41b18362528c85147c581ee03cc32847838d421a6c3528cda8ecf492424f896e8ec3328422a8c7a8eb31a4c350869f18a51cb66268c4b188d1786016872c8227044c2f0475781ca4f0a3aac04124591d2e33080288e771ac4a4b472f84564982396c0d1270201aa268c10b2585124633184db0d690da62fc92068433088c13e41cf855a0b8a0e3c04b014506be430806500c216e443885b10bfe18ca009c681268d000e001849f002500ee2fd81c28027017c00980611a0d004e001849f002600ec0d7800300be071c0a5821906d219240e74369802651f210cc48f0ba6123c06280b900be1c143198eb90bfe15242bd882f233608620e3c0130076123c0e385d30c660da42ff882e86d3466c43486710d2e21920e3c03b038e173443841c78fb6004e68e848f0076000c0d78013038e053446f8021002a11b423495290433018c02f82190cfe3bdc4b18ed88433251408e811b1fb1071e01d81c70026347422585b510b2173443085910fe6200c31a41c7889600ec2da88710822216209fc13f1061004e248803b0026188cab74123a5ee18b2009c4910c4606bc0a581ed091e237c03280610042005431985ff105e16cc23684690ce6161468180130e3608640e381228027004c0d783691d4621da248c1af029600ec43085cd007606bc0a5887110b2112c2da84118e761c3217dc05f1a150bd63a587d309a10b862f1818084cb1be42d941cf89263b7a0e3c1af01fa0b820d8c18f03123d8a01dc003093e00ea09fc8070c6904f603280610b6218144af403b8076126c0014123822e017c43581b91081035e79a85ae807706bc07e8003091e017c06b81b11dca072409e85230a523cc409f8f2f0ec23b1c42c874d1e42113c01d88570246141c752413d81ae017c0d7811703623b9469280631df2004c001848f018a02e402a81cf06ee0de478d826509263c8476387c51e5e3a9421a813d031e13bc420857b278e06e420881c684cb017c68e8f30839f20f40e4805f1a4a03f424780551096073c3ab80e101a63cc417a8ea4839f018c02f8ef905de0bec7838f33239e1bac43783a10d4a21c20d8c0032a76017c6928013091e261c0e7841f0361073e24780c5017206bc00180d7130e15ec277858100c6017c77c80fd0026030410a8827030e12447528035039e1d843b3874d2526022c06a8f070dd63cccaa1828b2a3a3bb20e7c05f1a4a018c77c93b5027e3c6c0e782651dad18de2078635093b201c3e7449180be349424782f58f8a556206bc05f1a4a004c00181af091e030405c814b1dca035c79084911e620bd44c3821685eb107c4b381b1818a030405c857b2402084206bc05f035e052c7728d25091e030405c8021002a035c1088ebd2a7d035e24781af0026017c0a58ee51a4a18dc06b841f0e35035e24786370006017c0d7814b1dca127479880c10172083c06b805f1a4a1c6a06bc1870a46018c02f8ef901fa030c0608055003e06c40cf83db079e3a9476b82b500fa035c0e78f0105ea4a7439793611e35127602f8d25130e031405c955c802706bc02f80130e5a12740a6814f1e251276396800300c2017c762849d20e51cb60d78117002653d402f8003091e01843968ec51b1e125424c906b0eaa3ef2396c1af00260534809805f002606bc0a6848f022e53d468a872d0eab031405c86492ab9004e02f878300261cb6aaa8f108027000c02f80130f0655a2009c1af00be01843c18ec501fa018c7788d150006123c02a87c51d4224fc27785030a1a3c3c2948435027a3b6c3aa8761276a004c78481cf1da609963ac871a80271e0c02f81af00c2004c762413d806a01f407e81c90246034c3a7874b254a1cb43f18265027924fe247881b8042005423447c5818a02e400a850f0af6526c31b871a8f07127c0014219804200542898468837714a474d408f8392004e07e813e800701940098003222206ec00981af00c20194001906d029a394c047802f091e031406080b9003a12b48d186490af613bc286850f1f1a034403587410e9a022c0c3818d04324314a79817e8377004c032946b0007023c00981af00ca) (ReplayFast.packedGroup 6 0x2a1c2f985d90e0e25e438d4afb85161bd22cac237089616524bcc85707621c8a2ecca870be6500ca7885d912f229545238ab1156e08ec1ac87b310021e7c3368697089656e453f4979950e1764ae4947d0be6500cac984d512f22bec39193310762215a57dc11f0be62bec11d8b7d06b61ed4a3287f90896114c62b85930ace16d4adf4b7d823e53c42f992b92b2252ac1af84710b6a1eb42b385850b5a192c3dc8723026e2df41ef837c95f72c24a118afa92f3047c2f9871f0d9e30344bc835b0e461ebc1ef83ff0f920334206856f03da07dc3278cc6ab93135446a872307fa0ffcae3c0cd0ade571619e86f4ab8716e45ad54138cee19cc2329412a4ff0f7c93f55c18676109296bd2d70de956fe28e878b0999569e32a95a68bcb179438155bd818e083aadcc567267214741888085059d568e11d8907920e1c3257dd5a915f5561e2b5864ea8771fec3b68162a84752ac2b59422a5ff15ac3254d5f867a4bfa580c5670dd92b8e2c285aa950f176458095b9150e2a542ec95b9150e133c5718ae918ba325c11d808706b21ecc3cf87eb059e569427e4ae3ab722d24543c5d916022b8c6af8a87148e2ac422a8ef3847650ec3364d5f94aa2c062fa8eeb27363bca571c5d92b7a047c58095a31602061c571823b2b0e139c0138025003609840998d5e9603061c5808c71010e561c2738025003602ac0998d2aab7b53c45b28b6b0d2a1a5c5b995bb8e1e2cd2adcd5432b0e139aadbc049015556d611d83589dd717d41e78eeaab671154a32835eab630f2499855af8ae21bb2ad6c6f90e35569618885490de9568e22a9594a2a30adc17e9150ab0f14d4851c5410dd91e6602480a48bb30f343cc95870bb25694851939b09ce008419b80cd2b460b9a851c0bb0192139c00d80a5214556aea758810ab235644a5555a98b7252aaad3c2790d19569605e80cb064a139c173801b0149568e07586f4ab0b0cc4ac255a181d60292acfc4470ccd17663cc85d906620aa4ac584e700420094223943d29b619c433b844704ba00a2acec29d2b371d5c1755599aa86139aac5c5350a821bcaa81c58d02fa17a29abc4552b2d31f629a84e68bb31e64ac69587079a1764a78950326ae31f46528695193931f663e84552b162afcacbc11f2b2b0d6ca32d4650f69562eac8958a98fb31f4ac8c5b510c14d5ea789503192e16149ab9590aa072dcc5b2869516d51766382872326621c7c1db85d92a05564e1fd872298fb562c63e5591ab16337aac7c3310de9562e386958b1055563621f853d09cd562e3f985930b22047c5588455150d562626280450995561e2fa81750bd21be49f0558584a20b8aac1c43924a5429e0f385b2a1470cc41734799879a17cc26a90a726c21c8c1fe93e10df2428c19b8799019956060fb81f3144d4c9e1e99326a5034a04386557f8d3e1a8c59b51fda3fa29baabec5c30b8e27e2abdc1f7136155e634f86a118ad54ee1ce8394a6d70f4c998529d800624b2853d0a726d617ec1ed80a1253a54ecabc8185038251c409882eb00320bf415e55798046009415e80cb09d954ee06380c92a75127624e840eaaef009400d8130a53b4dac853929d0e3d55be2b480ccaabb0084aae556d8b0e00a2ab4d2d50e19559619882eaa53b02841ed85fb0a8213b4012801b253a04c40e0556184f21a3aaaec0c509d9556e22384ecaab30fec393555781ea06faaaac3370de54dae853936b176d554e2a083092a75550e22384390ce154fe11982250ce554ee15e802709d9548e2dc85bd1885547637e85aaa9fb117ca6f54ed8caa1a22a66c391295f07840858180a94703d42c0549b8f620d6aa47c3df19e551f61f68722a6d74dac853948f0e460ffc38f854109da51f421c856d013248aaa47cb53190a2a7c655811f198216e4a5b548d8a825206a8384eca8fb13b40109468a8ef047c55b54738b12040c2d9546f823e51ae0fb8198a8cb1fe42cb545ba9da164aa27c32d240d4dae853936aa8672af408f8ca2a82f111401287050b66541c1a58148a6d71c1438f854109da1114223936aa76b047c9da53c980520d4c9e2c5890e054f0e08f8a9ea77716240a285b2a773047c08e89a2a76b07dc9d1c35b289e103a9bdc11f15614dae38183b70e454d8e2b786f4a6c30ffc39153578b6a16aa9a8c0e30fd94c1e99885050de9429e98390a6a68f121c43053338b721662983c4d90be60284793933307b607042f4858d268e0bac112804d260d4d1e17e82bd003204c2999cf2709aa13640b9816f01420f6c99982eb268e0cbc3a85347803e030c15e5333844a4cca99ac33305d54cce1279306a6631c1438d50a78be6429c9ff5327865a0baa983c2bd018600a297ac4610a394ae62dc94b8a56f119412e8674a14f4a7485352a59582047c653529d87761c8a94dc1d901994a4619a86f2a4cf1a746625261823a047c4d5525384a219d245fc003117d49261288676a47b16dc2dc8c56a43f0944339520784a20baa8fec1f513d1478618486f0a39f3fec7e786291ffd46e608f85949103000c4404929800624a248ec0031239454e0fb8192a2a30c2437750a789aa429a115c22b060a0af2853d105214d444625b868ea20b02f405d82bd004605fa866c1f71839431608f90b7a95e1662853d0a70e4542b619782eaa14f0c1ca4781e3003a0332851c06100ca)) (q (ReplayFast.packedGroup 6 0x582c64956d38b120d3c38156d18bf21c6aa63c0a1298d5b3e1aa8702ad9b051c2d956cb820e042438156c9817e032410b56c78bf6146ab62c5f50bcd5b0e32b921ead8304342d756bf8a965afab5ec095037d41d64c480cd012a41d2ac1c58d0bd13b761ed8657055a1adc76e96bd2b0530862a895e518415afe22785b723995af615683db0142094417456bb812a0b9a76ec1750bea3b7438e83c2ab070ab432b86bb0d6e1504ac184e4a6ef0fa49bb56b98bf2490ab5bc3db012a0ccc17356b5a8363bb4a65c58b09cd4f5e1d494ca89a748c49eb84d3246d26deb5a85bd0b8226dab5acad90b9226e2750cea10f3a0b229c4c5af271216aab59c6950d3e2db244fc003113d5ac60ba85ecad5f2c1c11d8b6ead5b09c41c953e38ac64f8ab55c29b29060a52b54c69719cd5a9e2fc942aad4b0e8ca0756a3abae0db239bc7370e195a861fd938aad231154b4854f18c1a53c2a64c5cb29915a5e306969727155a7e1f6938aad3b2c2c11d8b74ad37172c32956999f560b1c8a056978bf21734a65864d2d2b08247565693879e0ffc0b683c0ad23114c612568f87fa5a3636787208ba31744939568b8bf24b3c38f568987fa57ac1df56878ada156c06654038bf2181ca0156858b66121c2e956838b8e284a3bac0ff0ee95a06195842cacff16d4386567d8e061d2e32f874aac731984b1c567b82ea0f02b3cc39d2b8159d62b394c2acbf0fec74d55d7848a094c014546184f2197c240868c898b121c2624c638b0e5182284c50918c6597a779c72f052d318eb0f8cab2c3e2bd4aeb8ef30b72318cb0f9674acef1bfc3445675ab462d4ab39c6c729e21bbc9ba86ec98c73bcc2dc87092c3e1c34a85882b18c61fcca6256718c3e1c7a779cef32cdf587c66055d7ac3e3212aaed5d701993a6e1a5955d1d3559b604e803aacd704741ad43a5874a1c429a9c04d26a559a62fd9330accf0c54b1556658f9236c2b31c31526b95276a4e92549de71c14a858ef2acc31c84ab7c5470e4515662ac956e9de71424779965fac3e32ca779d65d0e1e1c141e796612cc6597c22895351de62bd2b31c705079e54d45a95661ac3e30e2b2fd61f18c558160ba9604acbb0e9c388565b8dea0a342635659808e04c2b2bc11d216d2bee3388673097a2bea284d61f0a1159562a79408ac17171461847398e721f32284d60b0a122d4ab0ac0c90af5582e1e7940d068a58540d3960aaca7526407b80cb0681594632a8eb6ac9f03242bf564d8b0e11fc224564b8b0e1c0ab24c53509d158de094825f06e514261ab963729c2587c2845647ac4e588602581c08a1358dc28495e324e616d46428bfb0e1e318cb108c391006152c31a81f914415916140868cac87118c33a4509995617d40ba86170a1217aab20c5850e0558fe29f84e6ac6f587cb1b8b52ac7b1b342b086ecac6f58dc660563b890e132ab1cc2730d1958de6558c850b7258d6a5a870d0f6e20ac1ac87f3046e16442258676ac670894af756318caa19d2b17c4870d1158b62ff8722ac5707e420756298b6e113c2a5859109f21fde3f587f6ac4f06f40e080e7014d58863f996210b2158960228296ac2b585492c8672ac47095c33b562198c6113c61c561f8c2e3c9ab0bd6172c2558762dc85bd0b8227dab0dc5c31919586622f8670ac2f16ec2df8c44ac2b1bfc32d9254ac2728bc50085b7143521560018854ac2357e41df560f82e24962316c5830c59583627495d38a7e574ab05c25506e5581e02f806501720314b035609884e0a2c21456078afe131ab02c3cf2be60f04b01c1dd037958063528b32abff2dc43528b34abfb2cbc3528b5eabf70f04afcc35106a600a2afbc4092229438e8718409224557d61f684269233246445955f3837a07040738216abe30f7c39155ef85fa0adaaf6c3ed24e20f0caf5c3090e4157a61df8ef90e05579e21c84e6abb31c1caec55e58a9e152c61d55d7840e10a2acbc3df0f631ec41ac543386960fec1e0481f86960fec1df4509abae10e4af295e70a12574c2734509875a51f422587070a12117c281850b2bd20eb4a3e94332b2e207a523c11f06b5207e5238a7f14e615442db83150e3e1af437485910fea207aa19d4332b2957a66518ae9185a2fbc2a883150e461c6c1ef83af26ba35341628e26abcf112c647959715515796aeb84392bc613ac2738eeb019654fc15b55e38e0e542aaf0cec90331577e386882b0f5e0d6411b8676abbb04bcaedc2131ab534d60438d34abb30d4432d8702abaf0eb4a6f87230e3e0ff49ef4cdd99ba1a7c3528c4899bb33743518c54abab0c5411d935caba7150438f55d18b6a52daae7c1490b6557360fb862eab97198438155c7808e03a4051555d8e5e0efa92ac3c524aa0f029e1c54b0c59471625484a509364712983c6ff077d491e923870ca50704647648196832b021c0ca45d98cb6091c33943ad8bb232142ec955d25061c14391939b07fa0ffc27684e9019a11142238703075a4c1a941c5d919821764ae38b532aba493c9cd84ed0e3e111421c86cf250616ac2da93c32955572638c85f903020f12983c33d260d4a0e9b080cd0ade17ec94155c78bb24e6c27455bf823a164aadcc05108d956460438198a847008c15b52ff8b6a132a5bec6f70d112a1e2fb92fe92931ffc3ef45d9950e4d842ec871f0d9e13544a495c68bb3) (q (ReplayFast.packedGroup 6 0x2aba9bac71f26ea1c82befc5f10bf20602b90c71905cd466601f9720a2b70124a2045e58bca0f12170c2ad07860efc37f811105c21aea7acc65d22b51ea68cc87a91eb15f76283804728815f6e08281090bd14e4e1cd9392afb31afc9e557d786125d0abeac7170e2a06f28ccc18f1eb145268cc867f2291002e177867f001555beb1c865f0051554610d86b1056d54ae019843309ea554484dc0d100dd4266ab786de9f930c2415e4fc3ae6e1c8a7b4c64b01ea19327adcf5b031a06247b44f5b9eb6063c84d4f379f863cda79ecf3d1f92062c7eb4fc39fa6062c7e14f599ece06247ac47a9831a42620ffc1ff0f0a1ea2783d52b02ba05448394ec39d8605740a890689d873b0c0a98f06afa7008c09557d187aa06fabe7d49f05695f360f183bb27615f2ea4f92628e5319fc39457c985f21f8abe3c4350a5211dabe2c0bb019215f2be1c5352bcd5f0604389c0af7f020403f8f56af7b009c012835525e5452e8a58379233129c655389af03f229c29adc0e126b557ceaf981db03795eee0208130907303b410b400d998a32542dc8cda8017002c23b800d002220e2bdcd51b05254f6e26e93daaf6f17c430385e8af6b0f249bb8d030ea21092bd9c0db25ca01babd8c30d04314c36028930d04c15ebe2da89068aa714842a957ad80a20982bd5c329067a0a1406686c90d155ea61e58372af4f046c2cc57a584aa559a32fc65f09121a32bd1cf250b655e8637e85e90bda111cb1f579f8bea4cc2ad2c7fb0fe61f44401840f2b4a18d2a1dd43b0b315e7638f86172f3714fc27257978e0216b24ded797137a16e44dc579995da2bf42dd89c0af2f171c2e08ae6af2b1974345579387e210aabc4c3d12f115e4627185e6af1f16242d7578d87920f0c21481d92e855e2e34384c8a4fb0e6493e578987324e4abc3c3d3066a10a2bc2c0512659510e2839442af07185cb6b496785de259abc0c2b1054a1422953c1d901ea4a9abbfc1d902fd51360ce81d902fe00749ee52ef80ae4bba169c6b12efe513416986f90e2a17a2169c3090d621504a2682bd0572009c169927709cd5dfe4b183acaefb0c14066577b8a5210d423a577985720ad411986b48c4f189c0e68fb6aeef076c10857758cae1adabb9c6c10ddd5dc636086b6aec75d8c483576f8b6a49cabb6c11711755dae1ef962caed3036c0375767a406581abb2c65d115949b61ad926d03255d8e11b8296ac0b17d4b0240138a62087400957618d62139a95ed3e10a1107ee2e3973c80db03640fd92bd00d9491e2dc924692a32544bafc06500c25d762c286170b6554b61cd952ca8cf519c037575b8d825082b7fc3350ddd263e1e6898eadf722b41569306a89f0f4ca274fbd85e63ef2047c14b011d5b1e2ff96faad630284b6356a587a25a92b1bc5f52d61554e1ec9636a89b1ac4aa941cf879a073a046c0d5011906ce07381b2a2ff17c48bf41738bea05ca976c3cb2dfd4aae1ea944c8d03079c97640138d024aac00957598ad61afc2734333a2ca1422191c33306460332b9ac5f12e695d5e027925d02595d564a3871eaea7010403d544587ae5112ba8c53b25bd5d3e36e8720ae9b09dc345574b8ce21764a6d574987ae1c6a234c04f08d15d1e1a4836eae8b184c327574381ea4b12ba0c72106125a241e1811103015cfe1069736ae7b0464a5b48ff8d9a23fab9dc4252e730c0ca44573787ee0fd406657358c0e193aafac3c92be9548ea918c2d0b86323ab99cffd1e2605348395335812a4cd2b98c6b71dee1a42791cf331e455cbe0a29562ae5b05142d796f50b595cae1c88281072d5ca63808390ae4f0ca436586f0ae4b585c9e2572388ca588ab90c0e5014d18562fa8614ae3f19dc339865908d15c7632d824704e20d3411a571b8ee21d02b85c3d504164f1ab62c0cb061a5c2a30ad6c50bda18540f280ccae3314d42bd57178cb60924339571583b20612b89c1c3037e0414a385711809e04c2b87c34f03095c360ee81b8ae1715ec3785517805205c4afd520d8b0e112212fc25f2419067e302917f033e19328bfc60527fd40de81b8edb2a2e3aba8b2c3cf2da1456e35f86b6a2473bdc3454f7fa2b63dfc88e4f93a2ca45fc1618f92a24307ac1e04f759eea457c7c582c522453dd67ba82c1058e3e127bacf7505864482ac1d6172c8105ce0b99582ae130bf418186b6ae0f50f4a10570585fa0ad2b0ac0bb2c295c0e0288670ae03089415d56ff868a0dbab7ec1e303094cb621c8028a30346045ca85bd174d46062dc9180a20f3b347eb8ebb02a23eea81ac33505d53b962dc89d49d9b3b94766815720693b960a5814d1dc9433e8838f21230e402c99690ceadf714ac8e956f9860e0af2b7bc44509c91dd617b8774a41b0f6490656f58a861232b79c65728421aec11296e4ade34e7ca8c86f0addf05bc2f456eb836e0dcab6ac6f52daa1bba906d20d2dc25baab76c2ff0d155bae093836eadd300bc03656e7886e5b828c0c5c3172144be8c0912f058245a2895d17f22560b048b2509d892e4272b72c6bb0d8a0ad2b71c12700512b6656e85b915b15b861a383490051585e1a69616a65f012c99756df87021c0ab6ecae115fa16dc57656db81921232b6cc59d0e055b5e2c296c4adab14ec2bd5617869e00a2b09c5390af527de4fb89f30b8e309a4fbc5c10b7227dab05d6172c26) (ReplayFast.packedGroup 6 0x29dc08f8b28937b26f4bcc50178b4e1c0a7fcd61707213fd60a385ac9e7717d4b774f398f523f3a27ad0f91e1513ce279900889e313c480b84f51e7513c627b84f11e71154e3d48eaf1ff63fd47fc80330aa51fbe66985bb1949154e06e87ef0aa562766fd80711ab9626e218945cb13318449cd58978b4605346c7589580a211ba099c047026527fe025870713fd624e027813293ff10e44ff455389e2154ac48ce8300e235ba706ce0d0cfa19fc7434e0d9c2e19ec706588f80e23402c1cc04b3071623635f9794b11749140f183be935f26bc549811d14a562260f285d70305621e07585112c25621638183b70d75620e088817eb10303c4ba949a59e462692c3fc6c50ddd12760fc849d0c5d61f6a1583d5025d4e8e08c93a2b0f712848ed5879a87a119ac3bc247280161d693986c130161c7c37685ff0c7a18cac39c4b10ce161c6ab3827d052d61be04395e0b0db021c695586b846e241a79ec087023e06620d8c1b11e79569e11b95669f0f121cad34f7f9efe37a416082c51f0d61a625684a720113f7616282c31fb9619e1f9938ab0cb00b4355909b0f8e1d2279bc0870a01214624f88509dcf3b9c7c64ec19d823cdac31c2890d1961861e682e6a7df0f4c9f7585f87920f0abf9c65d2fe561762b3871908be147433b82dd2671616e013802506a952261ed9488b0b30f34c2b82a92c21615e014817d2bf5615632b8025055a0d4c4569365248a15040be84e4b0a70ab41e681cf30a30ba407480a4b0970f5c12682e2b067185c38f4815a5a22052c0bc7050e122dd4c0b8ca6b03703b4a4158138b964ea2c07c6f72fe1238634a8a3a916f5acc5b1869916cd212e38488e11096047445b57ab81ba036c721555da5f21a2aa44c3232ab941e628380eb0a6a15f26a2c331267130a638a938b25be4ea4a54830f303e5d0a595c20b0c99280610e82ef04d527fe285846e93f71324265980f13f3143c9ec49f38e0e1c143848b69023e2ad23edc60f0c99182e37c85ac8b1f23fc96f41218c3e4e6a038d079140216d437c8d4513ee01c4239860d0b5501c683c8a011a8a27fc2da81170e0e1c5c384812100e2163c4f98c29165605640ad8695023230ac53c860b278e546c684460b8242158cc10981f302660b44c44121b0421c5432592d70ca61bd4305948880e341e45008d4513fe16d4383856b08ce39c472880710b8205646148dc90d2a5eac6154071a0f2280438389ff0ad6119c7288d450b6a608408b87150e0a1c244e189f913e61a5408f812113f61f6cc0d8d1900e21cfc3af97ab0c9a37242d4808f1b255eaec1086f7303e604cbd586eeb0371c5437b87172a360a240e081c30d160764c094d458e0e16f4c194a0193fe16d4c1087070e0a280424d84a9095e1294c25960b0ac615dc2b584671ce2346403d951b00364e7c6a2981f302660b40664d459a8a045c38b93c73035612e3838e751a4239fcc24c045262960e63839314b05b0ca4377581bb0421c54382864d1b92183c9f2818f06521bbc3628abe94031c143848c311672047450058158e0e1c14c1649ff8e0e6054c0d85bd0b8227fc34f89f8b0371c1cc0d98338b921a8c509581b8e0e30a434f8c2eb02b1c1c382981b302a60b664d8ca70d4230c2c0ac11d3029606e3838705146e290c3508a00b02b1c1438489cf0b7e2ce283cc5b530421c1c3828709306660d483c942f30726052a17c7070e0a60ea83cd079018e02f42da9821305941e62da9821306660d4a1790790b6a6094c0d86210b6a6094c0d86f9019216b49c897e8b03f1be40ef81db0b59606ec10981b019950be2da98210e2a50bcc0f98491312080c3059500b093608438a864d0ca6183c8fc58358b6a1c1cc2485c1309650bcc1a984f9462613634c8a34b09717042dc98410d2a289ac24c5b50e0e60a4a1798470d2a5a0c6455847991a171c50a5839b0722da43498b74b08b273c11d8a36b08718842d658418b72170451450798e0e1c14c1d87050e1260e483c8b60b03f1c1c382870929ee60d4c0f89b5307f2a6408e8a58b06b60a434f8695306960f62dc85c1145960ee64d8ca70d263282c1cc7070e0a605408e8a43306f1a4c51b58358b8228eac19d8210e0e1bdc37c84870d121a342d785ab04f20c340f485470292005c01280cd00f2132c264855908dd60c61868720b05f1b3c377582d865223fc377400d8d321a7c00658298e0e60a4c15c6990d3e3252c14c707304f326434a8c9eb04b15d4ae258238b722a5ac10c6f900c201942d7581f8e0a1c24c0f8693194e047c5ba581f8e0a1c24650811f16dd607655d8693158150be38a942ea8635ce4376542f8ae24ceca18942eb0371be405f84830ac248d42d558198aea1bd2c0bc11d148560563828709147a04745b758138d965d0ac08c6cb0ddd603e07580e50995603632e86b6b0171b0437693750ddd60261d195c0b00f077ca3e573b87da5984391872107925cecafa58058cba1b4435b5803812a0baac00c30726f1420684085ee888b11142ef84ecafff5b2c01457fd87a60fcc9f757fb87da1092bfcd49f056d5fde32e97f5890e5fce368868888d7006423557f184f25352bf7c5b5268d5946b28871eae4b5c9401457398a8e5ce2bf6c6d10e3d5fae26e8eecafd3188439157e787560a52890c1e522415f96368868aafc71614b7b57e18d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x53c45b588d50b9657fa46ac72311aa64547b4864d0c961c7cc8dc53b29156466c598b64b22f4e2ca4592dead17150496f4b6b96d6183446a99151ed219349c581dd0b1d2dae5a48b6b29e317345b94b6b96d62cecc8b8b35089e272c2da860d11aa1c3441587f30b322d4c08d917f14aa05bcb454b6ba9e264645b98b6b322e1a7459a55f1abe21032c8cc60d0b9a2a1ac8bc5cb0ae2183432599158be22d4aac3c5f72b0d644e04c84d2b223181c38f58bd87a662f2c87d8f723ea0efa918c46708da012c91854638a76518ac86c61d0e3d642e0668f3b8c364e1a30ac61509c2033430cc6191e75642636893cab20f04341aa590585d60b941e68fc89df73becba459038a760f4cae0940f01ea522aa18d4310de940e6027846c9e8340e47a08f44b2030e6c09758ffb0b61102c7ec5af02064e22c7dc2b304694396872904902a23bc2c7cc29331ef0c2c13e439987e60e627f2cfe50e455fee1e497fab1eb185cc79c58528391cce02e8732b1e3446c8928379207963be19c842c88fb054423e5865894e19acc3258ed8232047453558ebae6e5fa447f58e98c225b9e36d871ea007117c33b4fe5884e1094b9c87209fc70194b734fd7a0063fcc7dd8ebb1fae3f8c7f258e7809e55dc2365039810a3d0481c82c720a5639600c80230259638e1859378ab7b02f4ade58e18252049c3a55369809e4da24d7c9af31c2046c08f89c8b1c3285408c8b46b1bf039c05458dd8a3a17cc2768516a6834d0439158db8e1e0eaaaa6c1e7061610129add2d92fd2052294acb9503f22e12092c15926b64a5409244998932148caa658d9837e011c0de577b809a01240e053d1a7a25deaab6c1092ad957960828180ab43011cad04cd981ce029602380a486c71c2438883630e053196360872098433084af28c648f071aec17485412a251cb639687832d521a8c34e8cd8ad531e0cb548ce0b1af182479d56a98cd21e0cb5458d5804e0ad415d83090921626e26e93828e67626c2988732b1a70eec08958d1a49e4bf47ac58cfa80e19d2c66c2ad079a0ba212cc12904b155961279564b05f04a4bd4574b865260bab11d74b0bb2501ca6d9622b1970cd437a536f8d8a4dbac64c3d72dc20dcaa1cd439250d590e32a9642a4fb0f44bc4804d24f9631e1978296b18b121cab05527890e549a964c3d7049a4e4a1ccc3d106865e241cc92c90849096612c97a89d9f3b3c1df5501817e4e2c201860d29ce172ca8086510bf2083ac61c5cb0b61630631096ccb08f611c08d811d14ad611e54b811916952d06c238a8d02322d02c23c11b023a293ac20d841308d62fe2b2922aae675ca42d9570f86965c3a757d7331d5e3ed40ad8ec49d5f05540a78eaea83f0f54a0f58bd866a1092c5dc3d5079205fa816cb6b0d322dc2783cf0720595d263849748a74b087401893a4b1730ab435d58b789ba1aeac5ac0eb014562ce12895668fc714940eb87e2b1630124a84548b861e522ac57c3d508515c360f1970c9e5f0c0c37583408eb3141ca20801b18f91cb63968f2f0eb23162c56c5070151528628594a0af530d14bd44af580ae02da3c4c03100de1cfc960945e85db0bb457a449989323c521c5c21d00623c5411f87890e8d08b6116838b04f962ae32b8674adbf05242ce96deb15315f42fb8580a8bb127ca2e5493839a524a94cc22125314b1607b92c484d35da40028268b14f0de413458a58f820f8a959d2b32ef5628e27684e70be617a2c50c6850e05627ea8f872f078d622e3578702af8715043569496a58b0c0c962561d803601eab05c2db0b01518e3758580a6a3527c15e52fd8cba1ac4345521781e64c3a8e7c30d235f151436f51018882123287ec6e526a143260e582f10fc53ffe04082f725693fee97994629e7300c478ac0dd00dd25264a484769db70c242a086b109ce13a401385dd057a4f8415b4af585820c624a4c9490d4d111629f844493ef140cbe141ff8f4a10240e581fe93574bf42d949a9819a23fc9cd85390de51ea619e86f501e20a72315c3fb07961c843608e9a8aab582c4fb961d0aa717242e18a1081c3154cbf481eb03ba1c3c07085cb0ae219422a9d7e90d0e0c342a2848d004e100c13e40e1afd2100c070422f934e26ac2dc89b481c35fa436083ff0d0e0c34794822f045a008c00c821901c21c2438197990b0a154c14293a7025a0dc22a9c687061a12ac794822f0032086405d93390ce6029c343830d043215542a98af48aab155465946258b82171c645455595ea3dd42aa85c10d2a611a2aacbaf0b762efa2a9cf75148232ac2dc8a1689570cc4c254101995616e464240e188fe1a1c0708287242e1bd2070cf2900460064098806301765fa42a29737075611fc0f181eb0d82525c343830d045e08b40f381dd038a1b84b7790370dd60cc42ec8553030e5f540dc9799014e13bc3d480e11db643fc87e910101ba1892070c0e12192040483840e181c212ac8d786290aa912ae070862b0956155478a47a99ff63ff475784ab1f9d154e1d5903708fe028c2a9846f09de0b7c4d487a91e723fec7ff91cf01c215522a9c48f0aa626c24d4d037135143ce20490f2af33166c38156ef84320a72816d0ff1db605548164fad82aa056c0ae8faca07736041628d2c9e8f0f34c4546258c4a15527a0cf41058a0b047a34f419e820b0c81d50f997e6) (ReplayFast.packedGroup 6 0x6247b74ce997a61a845ce4cdd99ba337cabc8ce8afc714f4bf159598bea655e0dc8509030965564d182eab0f7124cc3d4f5f80fa020c7af45df8bbe14fcb7b570fae1e3b3c0c25725879a0efa848d64b2e4912062409676a1074244841852b2111424629785292121654e38199518b1a162c014594f8a4e1b942ab591f8be21614302991f0b5920f641e98930ce96536c5c85411159494e32b9252b29707d4533571b82ce5c6c0355949896611c2ca3c66505561adaca2c3cd055a0b9aa6bc3d729ad3b3e76783c6a57b4af432757618a825d82c41c17d0b1a0452637c1e30772620a000c2ef01b60004bd94c5b9846316c2298c6ea5cb036c97293ceb28702ec0648580b2830fb41e483beaac7558c9174add8b7a16e456e57ff80be0104bff593f808a11ba7f9c5850b593fb66958fed05863fcac9ed8471366047c4e650fd8a4e43f27eecfdd1a55450e7bc91470586450ac9dcb0716161a4c58157398e425ce4391406b805e03640ab806ab27303dc2c05937810201f47c0592b8dea146407481c69ed33da4b8b94daa8b30ab4bba4515873651620e3c519038e1452aedc5412a214a863038722a15708dc3d84bb18cca08d25d2c7af1075268e85583db079a297c1e690ab174a0f5c1ed812f3256047c5d892a103ee0f4c4d195da976342ac4d183cd17616416198825128021bbc1ed825124921bd4b8b9904b26b07940c15933886e422c24652a9811a4aa4951593188be4e12c97c5ff2b995dae21884989077200c3e481f910765dac317592d87be3192c95c3cd07ae42ac58859298ebe023ac93c54109c9649612883310cee1bbcb8b94010dea64164fc99049ff3183439194a903ba4d027fac60f1fe93a9e0a98ea69ed33fe433849a38c1a0f6cc9289a30b6a0f4c38c8f68b24b268c2da8719018202ec064860f322e1932ab1d6f52ac5647e32681db1ed14a8685583cd07a62e1a7fcd40704ba19da5a0d6171681090e121824f00512d069508ff8941f2d04507811f1389268e4d183db07a61c64c8dc60d0c9a3da4a4dc1dd2fd13da67b4820f0c994ea639193a92bda52a24d1c9a30b9a42ac1eb83cd32362c44a4d811f295642ac1e68bbaa937526c1ef938aa937283c0f981192935646e1ed90ab079a297a4d1c5cd21560f6c1eb83d3323629ac53b8a4d2976268ac8dcb21323652e45f3591b8b9a2ffac1fd91b307e046c08c8b4cb237286c4da811f139d42ae1e983cd07b6301638c861710ae1c8cc2e8c04a03f620c937817e9da342c484b90ab203e2064768591599aa16ec6534a5196b229440fb8b22b14f15ac37a585d8b0a1c6438b86173066215c391977d0802100cbe185e70a824ef422394fb0d5a05fc2d9802328ea1a0c333985d0dbd621e532811f163162060fb811f293560a63028a86af87161430b97c2affb0a241cb4c0583c64d02515c321065e03324f6c9ed180a2aa40f98a2aafcb28b44f781f71365433666a90cd15815f0e9ff93bd0b595efe8fa827d061a5dd2bd3d4fb0bcd5df62c2861710ae1c8c38181e331055d66b7794e4ae832acc5b38c9929723382b77c5a1277a4ffab39c6c130654d4637d870126a158a66108e58a117187c84555ff8dfe1c04a4f822b1f921a2aaf6c0f5323550e612a9438a6b7040c9ad55eb888e5f0aae5c2f9314d30a6c108c2885c30f34170407381b601ca9c7c1df271d4cd61ea9334833f17e40cf53c3a7861efa79cc4ad1e71518e07b9462aa9b0e34aa651cf8d0e473a31cc639310d3cbe07b8f2eab93076c3b155bb873a5ff2a21c65d2fc950bec14942ea13700b484d45358a6a510aad2c0632ef953fe2fb94fe99b306b466c557b89866202a8bc07d2f7d27e607589f8a9930ff4ba052cf8bf24b3aa47c3cf2a2d505e21f94168d03134434053f38d925d629e1d5452ce54d861fa95eaa57b17c4ae441af8b6a06ba93dc0db27a9404e00b9012a06b0f4c81a50218bee532276ac3c92bd92dce30e936096e30d34ae54b6b8d6a1aec2a28ed496bb5bbc14d4b5389624d625a4c04d24f52cee0f194688827104c38d4b2786121ac49f94ac782a640824f6c9ed03ea07e453949edaaf627b24e5c01904a601dc9c998f7052d23564e58b53323e2c9c59a8b7311aa2d742e38ac70c2e523c3914ac7b23e2c9c46a8b5d03f2272a52acb3516e623545ae8b490b721b84c8f8b27322a2dac5638b3b062a153c58b850914aa18de0fb8636966b23545ae8b3516762dc42a595ba9ddb17d495e4b71ab765dbc59a8b3b1692113c46a8b5d323e2c9c5a98b172c52164426787f310064f0c31a85ff03ee3bb452a4b358e0a2cd4a858b1696cb185c42b872309a2539259acb6516e21c3c52a88d516ba647c593976f03ee2cd42a8863510061fcc4e595ff16912d96bd38b65323e2c9c46a8b5d14aa07dcbb795a50e222354c8f821313962c9c5ae8a5503ee5dbc3878b35169204bc08d8599094e112c755828f0ced5e9ec8f8b2711aa2d7452a81f72ede272c3878b352b4a2d2422997a6a05b0e747f24b6b96d640b2c91c3d50672081c2165921867e6062c8fcb5327f22c5ac81d6ff3206632ac8ec61b273557fe08d859296d72dc434f8b6b2bfd64661ed9330a89317e41ea9449283d5336a19834b07f6533246ac60d11a964565b8902d0d3e6462a78c45f24912cae2fc8b2a96d753f45b248d591aa)) (q (ReplayFast.packedGroup 6 0xc42680c1017218cc06b85cb042e000c05b813d022e232a09ec0d700062164cb682fa800718cc06b85cb000503761e7910880234a7c39f97688007243417d80d70b6a25440fc816104da24344a881f9018202e410b801101ba0bec09e80d70b6a000c032805f09323b8c77085230cfe251423d87dd28761f5408e88d12a5a239c09d8603248d12660088951018202e410b890d03f209b406e814d0eca19fc17d813d28222512136c63300ca017c120c44b098d004606e8003121a030405c806500c6017c41f8951042e07e48748ed9029a3f3413690eb0022439c019976a8023030405c821700c6017c76c806521d20bec49d8003003a5c44ab5835721be00c479c8f3509321d0434a80110e620902136c95105f6035c2da81618a92505206ec06300c2037431980d7018202e442a8161204d0376486863301ae206c43480af016a155c09e80dd05f61c2c05b80d70b6a24ec001887b10621dac0af802f00de1cfc94f826d06ee0eac47e873d07b20d141ef967b12ad21ee17d967f01ad21a62ab80dd05f6000c06080b900ca018442a883f12a2085c818896724164b544864855921a18cc40d80d68aaf243431980d7103618cc06b80c10172018402f8ebf02c3172c10b40dd81ae18cc486881b05f6035c2da870d10621dac00180c101720194030815f02c200bc33f9031042e1d8c31f8623210a422406e85251e2a1d243f886990aad2106041807f204520fe06b85cb0c65206e0fc85cb12a10bee31980d70b9e65c205bc633027a035c48680c101720194031801d002a083c2e785cb025a254405b81f705f62644438894d02363f3433f8fd285f718cc06b85cb12a202dc48681f7018202e410785b5000655a4386882b106220cc3bb88070fa24facae68635081a149407182f103ae206a05bc63301ae173c2da8883112602dc133c877295502de31980d70b9e224c441893b0b96254409e888d121a21040fc92470b6a1c3441888070c6a149441f801d002a04b406080b9041e000c032806300aa0e6c43d885502760bec0a680dd1f9a3f4c13380b685f7030405c820f05f5215606080b9041e01940318061204e19fc818481b80ca017c6e78af51a1518ce06b85b51276000c48680c1003a215431983a7125a206c44081f319e60f7c47989632ebe060240dc0d7127618cc1ec83a70e125b442e946338006035c319892d117e21542da94bb1239204630294e48c67000c0328061123e51ec2c28632827b0194031813d0d1a1974494413d827a035c2e7919b0cba265a09ec0d72a8a018c0328003121a1a34a94813d124a21942e5882f1022250209ec13d00c60194486868d0d3e21bc2e5882f129620464a885ff03f2491a09ec0030d3e24aa06bc06500c6018406b813c901f0954a00413d901e04f44349273132220442e08944902349cc408890d10d2206c0f681f32952223240dd2731022000c493805f00ca132c4c392731022017c4348061003a00548838dd7025a512cb68481180be01940018927099613244c680c5017215fc22f997712e5203e09e8003121a030405c806500c2017caa29273124e21a44c884cb32e615244a8821703f2171c76686352816251209ed273027a206c001890d018602e4030805f125a21c44c18811101e07e44a8997306822464761481180be24ec33c806310220a5c12683ab2a66240a408c33132ee2672407c05f00ca000c49684cb0186030405c8063101e0a5c1a086eb32e6085c6ef867b1b9d203e4c188b300be019449d8003125a132c2a484c9089621c448680c10172007c11b97ad06d619b44078811100e1f446d8899d32e6254410b8635029f018402f8fad1d7e053c755413d9036031405c806500be257426484cb08be43b42bf813d12ba43b402f80650996132422f80b9018a51ec2bf50ed92ba206ccb99273018202e410b8951121a01940318871129a07e42dd90ec92bb206c939929c90371a5440d869912b9206e40d882b0e1a443ccb5997312a24cce2e38858a21f206c415870d32f6215240dc69500061ebc3f9881b32fa21544928677243a08dc45f835f023a247240dc06500be206c42a84cb32e615244a8957510b1206e48680c10172019440d891d32e6254410b85c703f2443ca9850eda1da443e33f910e9037112c001933332e6206cc14891ea667170406080b900c2017c4a882171d9a4cca4aec003018a02e4032805f125625fc26484cb08be15fc4ae860528f165f6032805f099165ee2e0891cb2f31a644b959778d3e1a4c4c8597587b665d2a54c5f9295165d605082eab2e715c4aa454118b725044999596f84aa0a6249dc93b2ebe2172783d4792b5218344a8493b9e0e5d7c49d4f07b2e665bca7a811700c2017ccb68f06b2e71c44cb8d75f12bd65be06080b9042e4bdc032805f0b9651e49c784cab2db16d4a5544f580c2017c27a52f780065d7c48f4633a5ee18cacb5c06500be16d42dc84cb0ae22542abac5b92aea18b2cb4c06500c619743688690921b5d7c48656bd840e5af2b10c04f2c41659ea1286fb0e35659638183bd2f9d658e19d872cb2c35cdc7f2595f8d6a1aec18497ce971f657c5c7854f1735657e2a5855117414bc62ae92f0aca31b44b2842238cb6088c339595d88065fa2cadd68f0e421bb4377871f07fe4c12c75d8eb2e6e1c82abcd579031a062c7ea55799a56) (q (ReplayFast.packedGroup 6 0x17c4303991100c317349d4405fa4f218d202ac0031dd6506c154995080435c540e1401f835a04ba00ec00302525b8a00ac0f725f1000e001801507521c4400ac0a301860054010805508de17ec00f91a70246000c209805f003a000c05183d52c11017e091801f234e01540618015004211bc00180a30bf6108200ec0150006007400f81310746160a02ac003002a007400f81310746018c02f996e803f030c00180a307aa048c19680c10172008400e8015003e01841458055014e11bcb8581c32802656202ac06100aa000c05181230bf64e32030c01f0006048c19d94f510e221bc120801f29ea216403080c325ee028c0918003065a02e4031805f002a117c14c80a7046e5c2c0d782fa80c3007c00183a329ea053a00fc0c30006028c0108015003e3c74aaf846e803f000c051820b0246030c97b833b018a019402f801f08be526426585b50006028c10589510246106c0f687230bfe18bc402882d0e1a65c200fc0030246108c196806300be005400f826680ab048c001832d00c6017c00a801f0e121c1c130805508460a6202ac0150e12048c001832d003e1c1c130806300be015420b829880ab02e40918003065a030c38a80a307aa070ca5087070676018c030805f2a76015409d819b02c221c443782418d3e21920cdcd591b8e0de4425413b802a1c240918003065a007c38382610146061c203806300be0902061d2f70006028c1ea818702460cec203806500c6017c00e801501860e8c2118417073a0a2c09884c70276581c2fd867700761cf4283938d00aa066c1bc82419b76343c6f0803108f9066e00181230186108c20b8015003a0e8c09892f700be0194263833b0276581c05183d50076141c2fd938d00aa061c2038dc71ad6128c68b405580ca018c030805f00aa365c6bf8d571b2a34146c880830a520364017815703964a2417c8d8482774bdc02f80650246030c2638015003a000c1d1813101460cb405c8565014e5c2a061d2f7091e048c001832d01860194031806100be007c13685570c66066c09d906d20923b1483584310cfe00cc1209969056e41549578795253e1f8439f8477015e01ba120c1230482264209dc06500be09b431980032872018c27a8f0b1e1a3bc433f8431027654b439e413b80be018c77880651e1a4bdc24780a3030e048c001832d003e0de409c813b08f23c243ec87df0ee24a4c9578efd28aa05a476944f580be048c136863300061c24051806300c2053427a90e51fc2106c95544f58c664bdc001826d2872019409181512a5a1cf409c8709091e028c196833b0186018c00f837909ea507c8a591972c0e452421880332a1611e415a87d90e56458227ac12304da18cc38492f7091e000c19680c30172005400f841b09ea54bc01984310cfe11e43ec87e10e561d24877909b056a54347b3473d8246000c19d88ed11ca1a7c474419b8006028c1ea8123065a101c061806300c2017c00f8375247640f488d8ee9056a054488e90e10836066c89298f10f1e4292319c14f04d9160e031805f0531155e031805f046e0a62136c26d0b6a005400e813125ee028c0918003065a0cec031805f003e0a6411b826105f653d4105976685f721c4483884884db65f497b414f8aae21c2051c003003a005405183a304da053c438426d8146155c00e80150146000c1d1814f825a000c05c806100be509c75794f5263e09b2051c583002a007409580b90246000c19680a3029e21c444988d9023234ac0438937253a0bec211902112a207d46ad42fb818202e4030805f1d5e53d42e58210829f053c424885910ee5744783414f829e5d7c463414f8246000c00a801d0256018402f88772ba23abc17d8423029d160e00a801d0256048c001832d1166225c42288730232227c2c182fb0b962544ad488a28b07170445145578246000c19d886f0746018c02f869f0532095443240138862004a17dc00300c2017c7578423220d099e130829884830954001833b04ce0904cbc82678d2a1a7c4c6424180060cec12a897e8247018c02f829b25ee018c02f8297046e099c4388123129a019402f84c908960bec23d88d8824721c417d88d925ee09042a4806500c216d44a6811d06ba1ed4403895f0b9625442c2812284cf017c031829725ee0bec12085570b9612f42da82370a92031405c89510c6615fc39e8015003a04c400f85830c5a18d42ff81ed105e19c41308eb104cd18ce4a885b500ca018c030862d0bfe20bc2d98afb0d1a161439e863310b91cf648388c28c67482c41587f32b7e233434a88d08aaf017c03182970a92031406080b900ca008400e8015099247244a8975f304251e409885ff0aae18cc2bf846f2ee6094419980a732ae07b43188805105a482c4264633817203041088877002a0074098947930422544032805f0992018c14b8003018a01842ab857f286a1c747eb996b2665155e00f845f0a1a18ccbd6424185f6090224cc5f728550bee001806300be0e8c14d424185f64bdc032805f0aae126441587f32a9216d446182410b2118ce92180028aaf4bdc17d806300be55242da97628933019402f92ff0e190bee97b82fb11b221c4032805f098e112c4a6847b823a565217dc00307465fec481426d80ca0184491416182a2052c680414f9f5a3a9c0a7413d868a650206bc5fd0e3502de11b94008007) (ReplayFast.packedGroup 6 0x1c7a3b2c0030c1a17343b248b38cc6592a451c5f310ad227e23b88ac912f181cbdb94cb0bd5224e00186c131363cec446990d054e0cdc93a990a911b1b0426e989b2ef20c1c632488380060f542fa86c10e361bdcc8e8c650e3e1ad4b9b85e3067e081cbea96bd2fa25f743794881ab1a17ba43dd7592f8521de2c2938b31ae4baa439c3d52f3d21c69d885ea90df000cc748fc290d3185ca734865800615ac30983370de61b04c8988fe90bb133cbec48598b4a5f3a42ac2bd1f922136183872090971974b98484980060fcc81648458c223ae241fc9a301420ba2417c279288520b6001989927ca55523b5c3072ef21dacbe5419ba706066cbb8481b8fba1bb2402c00330151f7e19897728fbb000c9ba47d5821a4b0a3cad7f30f1f488cc84476badee177c9c34765a7524b7a39ec3cd32cd1cae1569307317118ce05594d9009262aa210c0032e863cbc6e04417ae1203a41a041afa462497a09dc13b07764f6a09dc4dd0e3a1ae2053d41d2fd61bf423e40638be24cc2030c3cb275901560d793f7082e04ec5ed84210e0a06bc03183df07f62dec0308c431dda29fc0fb840d0f961ef41be8055026e16d4051c5850145015609d841717b60f7c0308c4300c606bc21087051dda29fc0fb840d0f9e201c6169881166a0154c97871e80ab018c1e5841700c2310c1ef8421035e0154c8e8c2d02762f6c38e80a714fe07dc20687c90fe6164c1d3811725d9029eb3496b480c306bc30380613221015602a85b5082e30b40d7813b00c627f4b0f991f0b76310a02ac1af27ee06bcc19841700aa2354616871d00c227f408e80a680c3000c21081af0be2018220bc1af082e108430b85b50e261c8cbf6858510c216b423884d12639105e2109875035e185c20b44a3879e54d220bc4210e0a06bc03187232fda564c1ff84170cae1614381988506a611c4ae7447d8be61374c5b97cd0bd5105e2108723082e01541ef8063035e3c9cbf698f50aae1cac23e8c4118a229f43198c2288fb128c23e472b94f230bc6138c1f0c6707dc2a7805e8947128c540869314f511f623e8b308aaf173420d44a3823e52c2210c1af0946315c21085b50836548a210c4a3035e10842ab8c4f0d8e60ca2abc1af0c2e128c62b8c2d035e018c386882b0fe6164c08b869518923c9c53f811f11aa0954bd44421835e128c6168cdd0aae195438380632c3e16143818a7f068a235408f84208aaf128c62a8c570d32313a251c4a30aae195c0d786d11d3e5c1a251c1af0c2e128c2ab86570e0e06bc031858510c21c0c23885ef077a4d92251c5d3035e018c30397ed2b26128a2c1cc312d2231322abc1af0c2e155c360871e8aaf5fb439644f580066544bc88028883717c420d44cb8be2181c37e85e70d5a6442251c5f10c0e048a24ec3cf286d11f63498b3688f311dc38140a782762f6c4fe8c43014e235223bc00323d1108646a94b718ad106e00186072752644220bc055035e04ec0318bdd163a105c210961f083629a2210c13b00c60fec5bc83df06b61eb43da87b90ff20dec131842117be1c4c2da859317a9108609d8bdb0d32510c5ec441780aa04ec03183fb082e0eaa20dc11f17a9105e02a813b163a1c1409d806307f62de45ed83df035e587c30b8a6917aa047c52387ad0f6a1ee43fc837d0b2604dc2da9797082d015602a8063068a0f2c38483ff07f606bc20d83a706de1e4420b441b80c601541a28709035e590432b865d0e59105e2c2861730663fcc2d987030dae51d212cc6d12ec9015662a80552cba315a02ac3df02762f6c03183fb16f606bc4fe861700c6105c205840d062a07cc56f8a7f04b2015220bc7cb0fa21ef4a5a837d0b6a04dc7f9441380065a8a133c003048a575c3319952835f000c1338c3b035e656c0314267800630e40318267187a1a6434f8c37186a5fcc32e870728024e142ec843700a24f22133c1af0826099c56d44139872018cbb29459186e1a4c61a4267a4e616d40d7871f0bfe099c619813b08262f5a0d7c13b17ae30e436886c1186e30ec0d78c3d082e0f7c3498711186a0e9cb619401165a2b6c11b9662835f30e436081ae882f1c8c2ff8c390d8230ec3688c3704ce30cc09d8bd70d2649cc61a85b52d862b6c209c9f5062a1272133cc3900c609b413342fb8c224e1a136c3fd0db21c82133c26728f630f2133c0031872018c1338c3b0d82319438f83ff27ca1bb2133cc390d3230dc120c60d2fd9066e331979a827704ec0cd8c3d1872018c1f6872118ca06be3688c3b0d3230da0cdc00300c60ea4b9d414f8be653ca09dc61728fa018a091d3ff1e4a5392062c6c1286901962f984dd283a17ac902858d02fd018e0318b8500ca53845ce406597322e4cb398b9917262e6c03280c50c2e60ccbe196ef0da25392062c70b172617c42f98b950af22e3c8c080c18ba63a42032c063170a2e4c1ea85f50d3e50345cb40639726019458687090182018a061c6070c99018e52e806303e6274a031c063173a2e4c0618b95018a52d43e886072be103162f885b52f85030e52e81f70c46018c5ce840713a6084c2e385d31bb1018e0328b0d0e122e4c03180c187b254d2031c9d300c6101c94a8065161a084c1d38dc480cb01945c88b9513a602e608e85bb014f2e941ad40a38c2e16b2032c06500c62e72032cb91297a274a031c0031726)))) (q (q (ReplayFast.packedGroup 6 0x408e2bb80cc89a7629c07484d29da71f146ecc5770de937169e18076988f0144b124afb86624cea417c2372f5d1cde0f580cc80ef1c2c39b80770e5a20bc34a869f193e1a5434f8a3b0b961704a5e96b307363972417c0770e6e1a7c34a8c9f0e6e1a5434f8077105e333c57d8ab925720e64b594afb80ee1cdc6ec882f8d2a1a7c64f869f0d2a3054667882f157207dc95c96b307363712417c69f0d2a32ecb0f8bca80ef1cdc35180772092015203bc7370d4620bc2da807700a920be39b86a300aa20bc39b869f2fe219746238ca315f62352623c279090e311c32f839b072640c48164afb8d3e52ec4d992b9145920be41787370d460152417c82f2fe2197403b85b520d6235203bd7f10dfa09e42438c47318a603cb9790230dba630457d80cd00ee562426480f71da541ae39b869f2fe2197465187370d3e412ea5d8a3ea05b09e481682988e6f412c39b938b07f62f12825d04b0e6e1c2c39685cb0d32106c65850558c1a2f6a825c6a500aa1cdc824c4870b964e2c306951d0b620e343464ed380a20a5a571c60515c518262f886530c9a18244614c99a97a326240fc61311851cde769873719921a64662882f16b2322ca5e8a2681bb0fec06e47379da61cdc40f870906860f6428a939311b232d4a83978284f709ec346482f87b214549c982790cbe236240fc73716ce28d42e394bb19311d2e36e86db01991cde769873707b21a6428a92c9272623643a58aff30820e645188c0b03f20c54ab4474b84f2197a39bc7371bb23b4a39bc81f104e207c5c486a520960154811882f04f2207c3a583df080610040668b1700f2241c11b829706221cda3a5d04b105e207c58b86a500aa408c13c97f1090e631437e86ff0dba63041cb80cd028a01e43a5986b052e29e4ac485a10e45207e7698699103e0fec06e8cb0903f3b4c1e7834b0d4a09e402a882f2046207ca19969328c24122825c5b92d054126284978102e2090c066903d80f2631a7fdc1f919e53b4e7fd8ed319921a64662903d16b2289c3128aa52e7a289a769ced31ff641241cd92c92476094c12283991566303c0fb904a9b8b084c6e2504b87961c241a58c99248e17fcaac881f299a3be460f50499da63f9281ec39b20793a6e1fd8e9b29993b4e7698699155e20bc5584ed39ff61a64824839b259240f41cc8aff181607dc18a8dc51c663b4c91250498d3241245b181fb1461412641788d503f628ca81ed23b04a64b241e58709069609e41c9901308261d2c220868ca06305144924ffb9ff62f0a816d02328c209e403b807912560e3c1c984012721408e24286db2ac140861f880cc9fc33f8464a4ffb978a20bc4134fe59566326495c8b669fc32d8c95c8aae9faf0f34b7d4fc9963a1c0a7e1c58715f53eb610698ee9ed304140964f678d7e50d27a4c3d130113cee9ff85851e193ce627186b49e5b17d49ff4f0d8ba63c942d64f0987b602842fd81be9723082cc574b2b84162e4459546d38da61b54066453d8da6545429e93ca9e0f527c15d4efd869607a40f2989f072d3bc60438d308ed71b043b58c649ddb5d2c774cee90de93bae183819a9dd315bc4d448658c2221923b5c76b03353b6684c872097b72f6c38f4c3f989a55f461f4e9b84ce3a6a76bc1f31b6121ee30b887a9da702f49134ecd9f920b9a762c6d10e4d3b0e05f80c9041d0c8e0b683229d7f187c0664eb99e9240f416290549d5f14ec28b4185adfa0614753c6130e45377e30f96e6804300840e04dd987aa21226e7c4012e9d371e36891fe9b234d04b8687229abf5b6c3c84d0b8532315414a4c5785320a540228c5581de01ea628cf252be5313e58688e9019a03ac9e34c4983c6580a621c3a9172d3106c72837294ff048453f49978672265a61dceff03020d4caf44c398c0e51f261bc0e90151000e0018ed6986b000c94d4c3380064bc2618c00332c1307e001995297bf000cca84bdd8006656a5edc00327512f6600190909693000c5a44bd780065ce2121c003048528ae0018a2a9733000c7b44b4180062d025b5c00316d52e5e001973a972b000cc8b4615800618525c9c0032bd92cee0018b3a9723000ca244b8f80063f925c2c00328612dee001990296f3000c6af4b358006633a598c00331912c76001956c961b000ca7c474b80061d2a57dc0032cf92b7e00198e09503000c9b74a7f800663aa53ec0031ff529ee001978494f3000c9624a698006522a4d4c00313512976001948893fb000cc2c49f58006615a4e9c003280d267600193c8932f000c980499180063f0a4c6c0032add262600197d6930f000cb084983800660d22c7c0030b1d0c8e001832292ff000cb9b497380065cfa4b3c0032e85257e00192a692bb000cbda48ff800623fa4abc0032c452546001978c929b000ca47494b80064cb24a2c0032b05097e001825e9283000c9bb493b80065b8249bc0032d0d24b600193e29257000cb0b4929800641d22acc0030ab1249e0019680924b000caeb491f800657e248ec0032bf524660019412921b000ca6d49038006538a3a8c0030ea123f6001946891e7000c796433780060cda476c00327b923a6001898891cf000c96748e580064c0a46cc003209523460019232919b000c982432b80060caa465c0032469231e001920e819b000c06648c3800647e2014c003005122fe36082ad0336) (ReplayFast.packedGroup 6 0x52dc4838117046e19dcc4c88e9140a184ca74932f1b2130be34e86a30822335a5bbc69d082201dc5bb4b17962e0152615cc2b0d3230ba58bc4110d3a439c2089275162e1a74483870d046e20ac33b87f30896164493352758d3a1a8c66b4a6388221a7493394b7023e298a933c4111939458664f9161199d4996ba5827c91b31a743518aaf192a236495c8b62a13b4274b6a51398c0e31bc3914c3b83ca30ea84ec0eb05cd348e4289138985b42746918f108d8f1b1ca1a48298676629c38688290f722e441ef837b04c6241ca5b8237022e0a5c8cc970a88231044616841127861a94651441188220152825c11b1a55337638391fa8823412c66e825519ba16f42084185830a05bc3039340a097015446a85bd0d4a4f0c825523582e64492913c237089658c2208d63108961042907c12f1a5547a69c5860d29fe25fa8d7c8d522d352dc08f8abc92e72e3c618897331dd3376385916919b921deb0f8876a2d3015435186c7306632ca8afc5c90b7a284a8a5c20b0a111b26364848b0d1d2e6e5e5869d17353b3e1fd8ecea2933b0c328511b8dfa181cbd39910a1e70f6ca06506b91ca10aa753d59b052d315ec829584940b28140664c21aeea4d9436b84e496835b2c0964b37809201340e1482fa2d243cc8af437183d20e5a03bc077229620bc1b8825511a90dc603b914b06e219dc231845b12562cdc1cd919b24764e9cc2e8bb6966f20bc03b914b11a90dc6610914900ee452c417870b166e0e6c1b886731d4e19dc232845d241e1bf45a085d30c1a46ba610c077229620bccae812123c22de488480cd30320dc446a482f905e01dc62b906b229647a4919923508c6116c4958c2130d6489c0a2838d22364992913c077105e315c835914b23d248d4913867312ae48bc25993baa44f01dc610914b07f647e2610c077105e489c03b882f18ae41ac8a591e9246a118c22d892b184149961ab925fa59a52da91ac07720d6315caef9233b0821a648c05231853a0e0c14b51af8e3e46bc2d95227828a255a8f4d38b25be06c420088c32a021b7a835d0ed105d3e1ec1280cc98af3e1c4174c21872e09d476c4a7da39253ecc19482f80ee4524383882f18424e2c30699332776315c123912514fa161c1c485b298af4eec48c8c57285a16ca62bc385071a315a610c82f00ee452c8a487070e1641ac2aa85d323d2095c123866f17b224ac21b845d184147a638585d300ee483c339865923d130864308c20a3d31c2c2e9855500ee452ca1691e9184315e46558c211d2147a630b91e8a41f117448c92058b125cb2835c82f229201dc383870b32ba04848f091090bb22de4066925d0dea03c42e9906b240a29f41168381053548163d48387052d47e630b8bb6a3d347a42d5482f80ee19c433b8659224a452437e882f2e5947a6a8c871ea3c31004b465149a29201da8e4c617277d2cde59b86992c012cde59b869d16d9469e2fc9264a33709549c95197993e52f451d5181b07a32442e38a18a2c34ae455c514b8e0e195ca00938521fe487c2ec912514f629f421d834b32bd4526383865504f2197cb699567224b176412b8028a23b156c327511b88c6500448689d32e2e08d4284928ea21f172cb1d4515803a145287fc7070cae5b4a7c3cf8700ed43be15b82fd23c10dc61cd834304aa487433983710cb211a2835d42d181a16bc338843720d528a653881f303ee28a2873c5bd2c3541ae338936d0ce53f863cc82e69e273c4c7fe815721fd3a9e48c81032851371601489d308ba19c248cc67708ba2462606c6592ac52f0693496ca8363100c7534077836201dc2c7d89932ba163c502cb791bb125de4d68a05010e26fa315d4d9233213320d8c077100a18ac0d88cc691b31a8c933462b836201dc40290e7192e28cca5d88d5073618aa0d8c695036201dc4028dc53082327451c94bb11aa23645e441b1836243bc03b8dc5198a1a7402a906b198d06c6877807717821a7402a906b03622ac2315cbc311aa4b2431541b1836201dc5e0869d00aa41ac87786e1146625dc4bd8752836301dc5e0869d00aa41ac87781b118192f0687780771b8a3f841cd92c90c562f02884d74b32ba0484883cb7926c60332877c0770d460154876d95d02422de437a974b0aea26a2875d2692da541ae3608c6520d61bb23a9c5c70e1a20cc3e88831100e20ac3bb81f9250a18d4ab4840d0a4a038c0eb82f125161fb43a98087032a1dc40cc816b81fe05aa873c62521cd23661a58709073648ec97692c904a6091446c85090cc62f62874ca2721cf16e450950e58be21c6a83ac3370de926960d182e8836301dc0d883e787920f9cb3c41b180ee06c44d283ef07e2408e19d86f5286a14ec81149a5836201dc1ce833b0dde1bd4215853b01ea15c410280cd061a5aaa0d8c07721ca439c19d81b12d4a2e4c37a41b180ee439c8728dc50e160cec37a839d16f60cec1f883ef20ea14ec5c985d30aaa033421680eb0ade03c43d4871907aa61f4233829b071a09c48838261002e006cc5d96f103622692873d0e500ee0e7419d95c127de10ac37a83d501ea08440ef81db2a765ca477b80e12d994396a1a8076a1c3161430c50dfaef21ae2852c57b255a03dc2155091865660440665089adae4ef498e507587e20fbc824506b88061004824c5610aea0332818c401019925a606697df12d1)) (q (ReplayFast.packedGroup 6 0x131620d8c84897f095cb21443b897e3f9403b822f001a10442da84c5087617dcc0944bf897e104411785f7001a604a25fc4bf045e0034208807708774c4c88785cb090e10ecc9f44bf81f20034208831b0b6a1312117c8d5097e1a64501822f082253f456f422f897e1a641178a03993a2adc95c8ccc845f2b7c25f800d08222ba41178c8f0b6a549cb1d812f24c20a246b4422fb16616d4315870b0b72171ca93963b137a08bc50182891f212ba6ad3890695bf12fc34f9292954f1d5ca3f4a9399921a54667462d8c2e5e8c9ff42e595721a54559400d91aa104417285650c5a2b7c00684bf0d322a9c2dc8a9295bf18b456f8ae90d322ada574c0f922d22a5a316c41105ca1594316800d097e1a6457485b919990036208856529fa0032316c41105ca159456f84bf0d3218b256fc41105ca1594a7e8ade85cb03e4208855f05c918b6a5c8c9c85cb235431686990822489c1728ae98b6a32149a38c9c85cb489c31682e5127e3bec54a86990822241c11b8c9d18ba2ba4b188087097a3542913c62d0d32104491385b50b7232ac9a38ccca44f18b4a5c8efb0d321c3441587f3156e241c91385909df73f94316c0f9082212fc2afc55f1df624ca172c4110c5a157c2b982e5251325fc9c551978d2a465a4fcc55f0ae625fc43786132e9e230a316c2e50c5a49244fc944ea35f07d431a4fe58d3e3f92316c4bf0d3e439c25f869f05ca15247f2862d16b112ae24384aaa2c314ec38f462d8c5a17fca3e8b149fcb52dc9bd8c96897f03e48c084be89575e8c98e42e588220b942b294f1001b12ac00642e581f2104403b870b1fca62cc924921f04a227e490c84bd05ca0c849e0916111863b640f5871ea2c303e4a4c85392a393f9607c84111fca00342af8933a71624cc96f400d81f21c2c0068ade9fcb10442558efb8ae6121c9c5860d25be172c99485b0895710442438adf0b6a218425580f9197d35165af85b916952b7e25f84ab8d3e12aa25fc0f9063512ae9498a54863746bc651400da53a00348b0869506350b9617291f52fcd0c6e7f28cc88457102418d40f981f2563c20885610aea15c411584bf01f235141ed80770662093425582eb23ea0a5c56f974b2e924d44b754adf882212e42618fc9173623f2115c0f91df62b7c25f8d4508224a14255972704560af4011898d890e26327e4c9631a0605b4bc080cc9df712fc07c8d4507b62b7c198824d05d612ac38495ff1df60dca56fc0f91a8a12fc12684ab250a1c241a297a905522b7c7e441e98dfa1bfc08a81e91d4f079c3914b8b8c421c7a25fc0f91a8a0f6c20880770e1612fc7538b8a897f0cc4c5982512492561494491f5319612fc14b4b8b81f20cc45c586f4887710ec9c4529da2361a545ac85b916892e2e9e1929d01f210442b0929517154a26bf391f505c54a161ed809b2ac93a9e05d80bf0aea41d26a2c07701f21044c9293c31a8a3a9c57d92889d4f0cc41eb8ea709553e1e3ab82969d4f47d41268ea69da705ec48e85eb0e02448248ec17b0bd905de1e68025002e261c48e82a502ee03325c5c33711fe1bba493c7ff0d4d16360669391308505e61ea812114fe02ec103892681f310447698411304a03e40bc841112ae4a14b1e974b0b121c1c19980cd254e18840a183df0b5a16cc2da84b70dea0c445c54179882258f4ba58f87082203e4b1e929b12ae0094273974b0bb20adc942858d02f217f4a0683dd04aa487433986fd02861884962c5ad096616ca955d4cf0ce116361a983ff02ee0f1a0bcc58d0c3a05e42f752a7afd223fc390529b8ace400c22f961926720b7432c98dc81f3104476980f8a4f316e45d440f9a78603e4284929ca1c3438430b934081f3104407c8ed38ae2183409092df0b964e2c7698a690ca1272e19d933a81f34a6c9e1928508224a9c10992ab0796048494a968f16f24124066927900f203e468189cb01554aae1e58567267258f45bc83ff24f2340a953d3c3253b4b2c5e44b8ba96a1f442058b8aa5374f0c944d26725114a561ff97e8a5134f0c46a890725124a4e64b8cc725722ac2944c6950cd62aba942c33b0dea10442ba8a7ea4f343bc1128b76a4eb1bfc1a38349121a19c2933d8410d2a439a88dd5c3168d43a61a99882a1cf1894874504b86760a7414d8219061a1bba09acc6f03c604d41b74fe1985e094c1228baa99c743842c281732b9d335e1e7891f2cf5316e58e98fc98831c041a49388985f0f649d38375025224ea5d5c3d9003a24ec1b74b9b83d6079c2d84b77868e310250ac6ef26321bd45c9842c90534124378462b927e18aa208c0550d3a20a42088c2f243a112c50a8aae96c7021c8254a158b7a172450a4aaf8e1a20ac3f985911939298e2e4973c905320a402a4a058be2446a46ccfe105c520a620886a50d3a338c414841111b228141ed85f9281a30ba502c69d0d46298c50299251929298e34e86a3324a2d8a502d9250b7a1a7435194b9155d236641488d907b630bc383920906620944c0196d491b320a4208992511b120a602a84110d3a20a42de8c9c9053235434e86a3105210445028a630bf20f3ca068cd694c7298c34e926694c71a742088a62962f113c62d4a63a8ee52da502c69d1052104428488d92c6a3272414c05508221a7441485bd175520a646a86a5162e10445318b9b16ee20a4617974b00ee) (q (ReplayFast.packedGroup 6 0xf441ba94d105ba3eb43808427264608144d580cd09164f6a16ec3a30e220e6416e83a320964f0c16ec2dd074a145a342c5372601145e1d183d1277a4efa1d2d01307460f4424483a506ea0dbc1a48924874b404c16e83a306cf1c2414e804d06ce0914803868505350b7680983a507460f4498c8c2d06ea0dbc16e83491472145c21f8924985b0e9480991fd08e20c9c19695c7185a095412993150a2e650c41151fda026122cc9c87092f4a01548fe93691e6547f602a901307460f4451c8f32a3370f449b6501387460f448cd824504a647f4809836ea3fb2c742e998fca3370e8ca6890138e020d2487e4c2d87460f44a688347260e0c9c9ed43a5874a0e7c1d283a3185a0d0c384844124fa5e241e8919b259209148fe92392dea162480985d30b5947f65229788874b0e949dc857923fa0c9c9e393c907464f6a616c3a3277215e461653dba9a20a641a3827ca78f4ee42bc93db09124f241d183d106ea11a49e353dba77215e4bd2846726f54f2612a8467278f3ccc02a4d5f8ba615546af53bf87460a72920d24108594ef61229306a773538419d91fc9fc74c8c2e985b0947328e47f15377ab1a3d6423851fd8ba60e641e883a326ee28e4bab91fd06dd4dde1e883a3085a4904956855526ed4eb6991974702914d5601893d0a6a34d442364f338ba63c7a606c6732ace30323b3c76726aa3c7e79884af094a12a478f4f239e463cccab94fc1a5be14ec4994f5b8cba401a6afc5792759237676088dd092a3d6c6958d5f03163f029d6c46726ed401e9e28fc300513f4e2389519284113ce7a8905d0586419a278c4f109e6401a6afcfd1092a3f4a4dbc9b715da16fc4e04c0d8dfa1bfc32c8c0d06e6357cc7e53a9804a11b29bbcf3100a94dd6c0d93769e634dd425084a71e61311662c8c250a9e31127a4c5fb08cd13167a4824507a21314c7b495d856e0aec05e80c70196257298fca430d4228da215d31f085530b6616805485f70bec4bf53a7a3e231fc65396bf19a94e3e18482b4a70711dc35b537b9a4601529bbd23f06e94dd68e684ad1e414dbe2829718a6db53441a38f10a6c7141463e5145a28a12548a35351886e1d9a999c025003604b2996d37306e94c7e05e80c704210b461689632a63314dcc9c530785364c16c7b84249e2363e42124f0b9e2212b42508f0a912f17c444b53038a9631fa980d939294610b297fc0f50afd48b61b6836f009a48b28cec3030dbd3cde2a6844f1e6d3c4678884a723394bdebc1847110c14bc62fa940ca5ab06c42f892cb0c0e6444438854109ce225c967c02502fd4b2e1fd92a0a1c3587c870529d846e0b32061c5f101854a4e2f991c8a4eb0cdcc0180cca4bf195460f522ba7ea1c92230c09f08c2014a913d5a105d5134e26988caa3fb3f8c6205169a75e16ca8a4c1f3194544e624490fd8ba64e2274ed3b931da27924a5ce9d1296531a864cbc1025942b630b85fc9fcb4b7c499853b1d864fa27c8d93d308e28627afc5f915793c36620847f12753afe3108ebe99730cc465c4efd889e164277dd5bd11d9354612a9002999b0bfc13e4cc7a0921bd265cc2e305d647d4bdc4ca394ea07e455549ad935a56048fe8c00993b422ca3a4c0d8caa30321fcc3f91df921963038864992f038cca74c778ad648aa24ec5f509391cae1e6872a98bb03d49c74c5b80fe3d7a3c1c7830d6d305602b946698270bcc87e4bcf818e532230ac5850c291ca624f872884d30bbc1344add81be43220ffc0df03fd2b6656c96dc84bf097c61749ad94de26b40fc8aa495b32b6456e85c315cd2f2604c90ac8abf17cc2c286170abe3c3442b4b35ad0a48ba15ec2eb05d20c8415e4ae98e0244e4bdb4adf91d206f236dc6db18612ade2da963a948b0d0c1cd827907261c240a28c63124928e6129804f06e928ce8bf8bb6845f121cb1c822e8c5b0ffc1fe80cc8abf121c2c2862c8877618c26344118e42187c4bf423597961a545e240f984e608d2006c00d08761a7c5e18c9701f228cc66385b90e1a305441587f30b26045c08d97a91562093428440f9996603e420885f10abd08be62083a3249a509c1298c5a820336c4522400d845e10440068a3911aa2ba4bf78100955f08dc3394a39af4a08be208843b0d32003451c822f17922f3c65c4a39882203e421d8699001a095493a9003250e48cc3868831199a28e463b8c13100e5952006caaf001a17e407c855f08212abe208843b0d32095493a8ab707b2554c1b98127166a112c4868adf147232742e08aae956f104493a928704aa559c07c8ab708212f3e2fa850902ea487ca7897a083830704b648c34887710ec07c8cbf2c3e2f3a586c60731d21c7c36e8b0c982b52f446a4adf84e6549a2afc55f30252af62e59054956f172c30689330abe452254ac3a3098928fe6078695182928264708a349407121c2c28ddf10ae185c2f985b3263a25ce0a4802509cd1316c748972887703e426280f9140610ec6514a0381f22af2262c4c50b82328a262c0f9147d10ee07c870d10561fcc2c9811b147d0c6e2c496c10e05003600688d485cb0b9434c97e0846b0aa411a400d801a0c6c34c8c9d0d3252f451c431b81f2328c07c831b0b8228fa006d25f001a2a542e089b0801b04bc92f85b5087662cc20894fd097e02ac117800d098a047c2e08d2b148e51946ba84f71411) (ReplayFast.packedGroup 6 0x2a8430b8ec48c5f26cc516915327ce16d40518a22833304d44d68a3512fa3324559898124161d4c2e38831091e201c31785ff1d8a1cb2080c345079604fc1ef83c10d3e046c09a8213135a0404bd4828b260e48b434c8afe8203045c0b290e727ce52d40c987d10201046e09a8213023627bc0cc98f517f9046e09a81650d3e26b46008a6f13d2171c9f3819302362faa09fc13507961c2409f8a7512ee2b5434f9149137d2b564d690e719e525de4bb869f2fca26fe8c08cf292ef084c51a89ad137e25dc18a8d31186e370253aca7515aa1a7c8a48cf324ee171c6564ad5935a33cc93b85c7195129d653a869f24ee288a53ad277143d04fe09a8213263e4cf409f869f033329d456a8c0717c607d42e3808727ce066469881172b6e5ea209fcc0f135a30045f085c72416153c09f533d93de1a7c4f4531f826a1c241e5927717fa4c6634f8bf6a60f0a04a21530183f207cc556528785221bd261fc6bf23f92eae5d5924d03f22ab21d1cc3f0b920e8a92ad2552482579293ec3c523e25792926c9f1175629da920c0c7056e47c291cc47f318512162428cbb0d2a32d2919d2330e1948b618a8dc081f3198407c5229899213347948f2f052d47f632e962ea3f31974891d1230d6d342e07b8d0aa3e30efc0f183c4a38f007432e91c6a39b0f5c17551c784e663ea8d9c3450cba09340e788ad055a0cbc7a386d294cb29945d6811b13c1280e50189b49f874e9c62291cc9e6311c41e880271f853c66a41828d1bb13c5e78c8f17093e46ca78cc4a709263c6258bcc451e621a7458b51c5a66640e28cdc7a900f544e602292152b8a01ea851c4c11999342eb84834098bf571c1a080f70a392576333979882f33334685895d02f117b60ba85f50b16138c2f6448180360094013938318be51141268331054e120413e829498bf5c14377494b887e3f8221ec027004a10f422c8c5f049a252ca319974a027198c7f1d8d50d093f0e33183989f5b0c0c1a04f318d3a1a8c64a4f1da38a61ec8e68497238d112627184489e23324c653854f18c13156c2882e2988b311462a8c9a9e17609c6534ccd853a333414c4c5f8d764e3c35a4c55889e114c63a4c4588a2114c63048818b3e2202620d1f1188930c62f89502981317a42f793632146628a5d5c1f503e6302254ac693148528be34f8a089317262c3a94a03945e07dc4f849eba63e1a943518a3493572004336495d817a09f2422c7110ba50f46246951908e2032c86f43a3946e55f45134399adca1ad21b3c0c701760d0212fcf25267a0f02117ca2913d504d61cc83d100860e8c09a8fad045e507c1fa83f712fe230c422422f8e120e8c1e881351f5a2a54117825504a6097c492893b06de30c45a08611270e49a2117c25f07460f4409a870906ea493437f8347171e5ffc1fa822e84bf0e8c02183d1026a009400d812d13560dba09ec693160d04d61d183d1171e0fdc1b3824d04be09144ae813d04a60954021965d0e1231040148bab1276162409a870324d200345018bba98830e8c1e88b8f07ee0d9c126825f048a257409e8043004a11fc2c3814923f216ca519c6d72ce1097e1d183d1171e2e5cb2e8367048a094c519813504be2eec616c7090c2e60cc5ef931d09c61ab449d870284bf0e8c02183d106ce28cc12f8079051a49046184a33849a0e8c5cb83d1171e0914931825307ee010c7f0802508fe161c0a485b30e3a4e0a12fc7090746010c1e88367048a094c5c78a3306de48b47ad8b1d04be63dc19c829a94670d9c12983a300860f443848a3304aa2e5c5c783f70e020d2449d814908fe16cc30b8bb90d3e2eca51ccc6b0b72317a347c6d30d1d28ce19d8a150e3508be1e893930746010c2e5822f27b526ae2e58f0c918f1c040f590a68db70c9c215468589b61aea28bc07905351316c8a8a428933115465344858d3e0e9634c8cb086cf0e8c1e8837529a25e241b3804300f21c041d2436787460d9c14e43a5971e4cf412f436786720c9c1d194d12f12010c1e893db18621b6c242967684bf30c4241861f0b6505e6a41807b00820dd2021c3a304be010c7f0801b02f20f449ba98ef00f5097eb52817907a24dd2021c04302f21c249438f1d0dfe01045a0404382f2097c141804307a20e941b7893b0cbe0d9a1d2c17904be0a341e8923f08590b7622085ae84bf05e41e88375247e10b40bc83d106ea010462a417987320b74b53965d05ba0e8c0bc825f004e0f4446383a505f6126412a8f1089330b741d1817907a2174c10093ad040e0c9c94380cd2f2e150c62043a587460f4421682dd074605e412f83d1118e0e8c17d832704aa4f6a17dc025227105e616e83a302f20b741e883a3074a0dbc09482fb0e22174c02a8499085a528c91485371fc512669a88f1e874b0d2438083a307a21c4487e805514721a1479942fb86760bec16e83d107460dbc09481270e123f847e183678e221cb217dc34907460f44388870100aa15542e990fd263228e479842dd85f6619c16e42fb87460b741d2836707a210b410682fb098a5aaa1d2c33b05f70bec16e8255074a126423343a585ba0e8c1e88fad0932015478597510af90bee16e83a305f60d9ea68870107a20dd4216919b26460d9c4d542fb87460b741d282fb05ba0e8c1e8923b026a28ca213cb030d422c2a17dc3d11f5a0bea1d2c3270746)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b567928c2c815702ac5e940538b0a185c3848b7706e61bfc1a4995f15a2138c2d98029096612ec0294a7580760e9c12a940117a128fe5768c61010e2a620f4c1e9022a16849a04a3d873600ec1d3938b026a4bac0f1917f177527f665e8693196d25deaa78eca92970d941eb824d07361c24b8b921f243a643c37e8659009e4e8481e8f6913fa31541ff88fd0c3617bca7d871e927709f4c7b9830925b24b495e48c7a4221bb241fca43306e28f23efcad714ee2f945b18bf2887b084c21e4485af5243a449240ab81561a4c60b8485160d02ae6088485160502a6adb8c370f1602a40558297017a16ee00c827c8a7b326c2dd8cca89bf184c20244dba71618347e0969529d11216980922c890347fc947872088c30774391443d95ae29dc5f2924d1de10db635b86b90cc613920e0c3a702f300ec5dd412983c604060f2872280771c24080824d07ae003401d86d10cba64249e1994702520db4a6b8179179247ec24884d712765ffc027962f0e1601542c08f3282f304041eb824d0252003401d99090da2510cbf9853d0f2a252cace832f321a4be2094c101001a00ec36899470cba0f5c126870902521244a21828505d6027c59896cb005104a6080800d0076642412694432fe614f43ca843f014b029414291cc814b1b44ca3865d0e1202941b28047183d0296368980d16620244c8695a4807704041eb824d02520db41a394d7014a4b2401d8ccd00824dca094c0a508fa05e401dc709020204d400683d723f609345e480a132ea20fcc668321055600ec094801d0922136c21e96b0807717ec0e0803a88b300a458e81030b5905e60808a3f001a029412698f502f2027cc66897682f3040451f800d014a093422c82910e1663d40bc83651ed250944bb41798e5a11840bc445982020f5c1268b77259202945e4800d0e120bacc25809f23ea0a9c14b807b02f22c743aa8b411d7e48bc224c4bb0b6505e61eb837316621bfc26d84592c99029608092c9001a0f5c12680a52476137c61781790d82120465c417982024b2400683d7049a02941b686ff09be30bca6b8129068e28fc0bc847f1e1a428c224848489bf0404964824d014a535c1eb836d068e4cb40208ccc85ab50940d198cc814b040400687df014a0404006824d0e120b541b28129024e22cc23b801d0e060aaca90828530950b56052810125921c2400683d72da2093438583730e021bfc1a484df05220c841978615118e0b543c186bb244614d426390fc918f28cc515970d2fd1137e080824d07ae0dcc37f92c9001a0bacc258095013647d41538b3109be033414b807b08fe231cbf444df89be1b5c35a40a5820200341eb824d14ea296c05286c10662489c3794a5bb0a6011cc6640a582020f5c1268a7506ca28fc006870914b60cbc05282e912ee161430b87030d5e1c7a53ac13502024b2400683d7049a5ea41b986ff14ea040412697a9147e08d2568c14925865fa253ac6c118ca5dc4c00871e94cb4de438f4a5b82024b241eb824d05d62a9cc254101820228fe12a8a2da80200324f7cfdd1fb5257623f895c88932f7c22449e988ee3f8c01449bf88ee3ce4014410188fa04024d9c6672c810e3e2008275071d209e1c98755052513d6459965e83331b4c35b413fa4760f2c1a187091d35040603b8100825b4a840d88607322217c420093df10e104060cc8709001a209c1a2813f104e0f2c1a2819924760914006810104a613d4976927d0e1204b4084988b25bd209e080800d048208d2080c827001a1b4432e870b0202448a413c00d0e16040411a476b8c2e028c75393408b1b28fc34f8699181508d6413823489971b04b39876b0e3d06660cc847d900a00320ccc39b026a003438581991366132c23e85b522be183496f938b1ff228cc02a93412fda1b640ee87190bf202ec0f38b9b0ca2163491c84b9243216244928b77245111f623e89db17122e7c5e28ad117521c3418a94b5105655a43e887f303da2ecc2058efd0b26030cb9a860707be01540ab84c30ae61c947d68d1288fb0034aaf847d1765132e26589bf0b6a106c34f8bb8899717dcaaf89e90b6a3fe223ec607099611f439149e98d3e1c345d68a65294d26ce09a839b001a1c2c0cc89b321ce52d43e889ee936726cc1cd800d0e16066434f98f5177126ce4d981350e160e6c0068199296a1f444f489ef93b62e245e28bbd2cce2b424f4c39b001a1c2c0cc89bf8e1a20ac3f9869f174253145d649b3a1ce262e34f918092fb63d40064977904e2ee2470c6d123f1066608081990ea71b0496f44f58c0e17c461884f48c5f1a7c31741998202066408082410909066630385f12fda064e55e8122827f22cc7f0411b85165dca080c805020204fc08d8fe0827f04fcbd4930704a6091409a8345020258143848193230228fc0cc862f8d2a32ea0ccca35199207e40cc8cf28327581498c869f2c0a439c0c9819987be066209fc3450e1222cc0808345027e05d41b591c709090666459894c8327287c7fd8ca8827f0d141e58709078a0acc459801c82030d1408083cb027e0f7c1e092ed020a104c08dc709068a22ca080c345079604fc1ef83c1026a046c080819903265ea498388e10d2a1a8c1728a93111e262a0c9c34507960f7c1e08f2504260efc0b281170c5e45248c083df296a4f9c3b6819302be296c1bc8dbd23ea) (ReplayFast.packedGroup 6 0x614c02598cc89bf079406644db858e3e32265c5f10bd112aebba9421056a032ca8844998176593a244c0952aad12166918449898e0152220c5590a3910f64e98c1e8827031c2018ed888031b44bba43d98c7a24dc1ebc4010e450f2e29d85390e490e6e92b922a87271c74416438faef6589a1bac6d90dae03321b9cebf13210dbe2e38ee4868b1b041a28c64869315e48d6434585ba3bac38f42fba93e215212ac3f52e9d07a6c7a81e884a717044ec424d9bbe121c2c286170e465fb425585b307ee25ca0f4c5850c2e60cc391830f0dbe422c2a0908082f327e43039735041a21ba0a1d049252104d607b857a824f58f494d40f989ba0b5a029d3850019013e9b0948480771594908401d809e014c1e5801d148a4e4a00ed65d00a60d14027870918c6049c01d8135049a03e400e97a8826b1c240278053068a318c093803b079604d4bd491c72da2142209ac0531fc20d141e5804f124a4c1cb0741278e12013c029834518c60f2c30b8127078a4c7439d94952f39049e3848053068a16143818617009e3c9409a8b348077013c029803b024e050c8d98cc08287014c1a283cb0e12013c496865d0da21c0c34485a52fd904d696f860d22d1049e02780532f5200ec97693071981014eb2e804f0e12014c09381790b0a2dc402783430e12318c28a804f06861c2409a839b04f20e4c63181452f4a4b2401d8a4508261c6413c88270726051c1c78ddf205a4f0c06691c5244a03dc62f93e904cd049e027805307362914a144053809e04d402981790b0a185c09382530ed607a42af93330ba6050c24384ab2a0a16cc3aa84c72fe631f2129c617009e3f842448ce283d304d40bc81270c2e1614029804f180a0dbc1ba834904a6249424482fb0b6626340a4954d2fd1050ebd2804e80a7013c09a870902f2161430b812700a60d94381865d0abe2cd421e81430f21014e09a8179024e185c027855f04aa30140f4824d00a60dcc1a4843c84ab17d467184871e7507a60bc804f026a049c2af86170b0a1c243b585d3090e23842d9843d1e4a0d240f493c4824f4e2c8bf81e325d50296368980d2fda1c8415384de80a7013c368980d0f2a4f2c97e84e109c60292027d65d0e12049c1e58345009e4b241cd805309ea3f82029c12700a6013a09fcc330de1014e1e5939304a60e6c964834507f650cc09f810b0721013e0938053009e091694a81212d1e441a027c053009e049c384950a809f095409383450796014c3848245049a2f24bd483d72192027c02782eb05d20c8475f8ed90e3e0ffc066886b1d5d0f5ec7a82ad24f9091612a812707ae0d141e58053026a1c243ef83d90882091449288812a0e4a4a220c34507961c24bd48b77266626cc49643d98bee3f921ebc2550076014cc7a868084ab049c1e5805304aa354466e85d31819049e029803b177663d45e840aba2720a5a029c0ab00a60f5c97681272476094c1228345288a3f841ec87092d2613d40a48b1d11661104284860d0b650f5e029871100762f44029871100a602ac0bc978309c63f82133c46700aa15e42aa85d31f8502ae02980ab2476094c1eb825525da1c248648253048a0d14384826702fa30b21ebc053015648ec12292ed04a62c741a29445079649f438487031df24b7c06b43a79fea230a1a3cc450b0502ae029870901564b24126944529ae1bfc1a393332ffe3332055c0ab00761c24265965d17a102aeb2e80ab00762f42055c80f2cba00ec05542dd8d82299463242d5893231fa12fc6bb0d6a1b64a4241c1984210e49b240538e120e6c1d38053049a0f5c16a83452f52097c0e0982f06d21124c87801d163a0b7422085d30b6640f430f8ebf07fa3f22224c2a9134a0f120e0c39b05aa014c1eb8345049a5ea412f81c10e12112430b8585129616cc381844116ee199a224c1c1074e00ec660443d95a2112216ac03b074e2f440e0c053049a07041a297a905aa296a0e0c03b00a60934a0083a7038259cc055cbcd178e1a4c5e9405387360e9c384805307960d1405586170b0a587c3818a05087a52747928ff30b6611042e984850966639490e895c887b04d40298345073602acb0f87090b0a1c0c5028213074e00ec0548617079659cc32b8665321e136c08b836b04be10f47f985b3107e16d42e984bb096e4c0414b8311081e1f243f98dd50b263c4226dc709068a1614381866511665ea4242825315a902ae029834507960e6c05586af125a5a4c28484db25be183447344db89b61422496d8e524a91abe402803b074e02ac1b594010d0327f466140ab80a60d141e5839b0e125ea412282550156490492c87df1102060449292df2716183426d96952c965a2477c892c8157014cbd4828f04a60954122834507960e6c1d3803b026a1c2408d88b3133a249423786fd0d02357c0558171078a045477c871f24a2168426440ab88de02a4109883f01564c046e58c67196e115464446818dfa4b7c9c5860d0d5e1a042d985ad0b963272440d2410a1249643ef818080a7014c1cd813521c207023efc58924dd014e1d3803b0e12014c2658bd08893185c2c2876b26821c8c2d981e3110102ae3ef89f080a70e9c53a803b147a0e6c0548135107e2eec30b85850ed6174c5e8805306d663949ad8449268224ec1b3829680a70e9c09a839b00762eec3b585d3180a084c029828b0155)) (q (ReplayFast.packedGroup 6 0xab495b8685123e50947a391f70e052cd611d866c966702f405d84049663038c94587ed057e13bc8cc4b258a0a1c6a265c63f2efe132a58ec72131c61c7a582d103093e3b7a3eec6eb0fb92bfea838c7c95f7005c9d44aebaa0e1392571c0bd26f92b7e7ea8ee3029a40ca504c34f24dd0d26504834895ab61144e04ab98046005c1304ab3948a16ca4bac9750e3d2aaeabc90a12af23d847e34aa788360f64b9a47918ace117c80192032cb64e14241929a8db71e4436d4a93a70a500487f845b224929d62ec87070cae29d45494aa58bb25c8c6e24a938bb2500487f96f314f64e121f9d1e106760fcca73906b0de91e461ea87909513404c014912508ca62aa542c6571d3d29d61a58a658ce219cc0288bd894c330cc28e4a5b957e047c6524a539942047c55d4a4995da047c52543f19a563f741638fe6872b0fc40a38394948b16749b34a3d8cc605c423b82430136633251cc2ef1fb104f609e8b0a946b051c0ef9732945f2bf44e081f5149528a60668a812b16437a26bc0bf09ae156c0e34a27869a09c4114949f1761283e5ba869316dd06be80981ae94171a8402a4a09988233549818c58931f0d2c1fd898e940f013413043d983620f620a1ca81028527f636094a518ca1c7c0f58c3293f311b481c966c8f2b02841ed85fb1d621e540df49d39ebe05e24d9c5fb013a4bd24d2c261044a4d3a0d7c4dd035d2636114802892fb4b4484d46b98bf60f3cad686b891270074418c47d0d46015400697f72d661a7c8cb4795820a5c42208c4110e3d1e3e75f872286470c8cca2449189221adc15980288d731374b1b436fad6e2502129c36f04a62e9a317c3751fad18ae96c84d10379171e1a98242813f0f3415698cd013e0264342891f130e47c4316837509ae1ae2053c6c111263a7c37e80a718c905e60bc858d801a1a8c02a84cd12fa5fdc31744cd8d822c021d1ca3323d10d1626e98b90e561bf405341798cd205e2126c6bf2dfd05e600e817883f700940c04179815208dc0bc83a3049a1a7c4838a39068a09341d181790d3e1a542668c6b151207ec50544cd801a3d9c6348a8503f6281a126c17901521c2c006824d0482492a126c6a30d2a0034315824c82f305e41d184cd0b1a1a8c363800c8b1b1a7c34a858d15722a4c95c98268b1b101c1a244cd87461a8c266878f0d3e1a5455c9357304d13360548237120e16d402a933b0ae22bec146930d09990e8e0bc840707461e54418957e87471a8c34a83a30f1e5aca1d1c00d015218ac1d1800c82f3003435186950d3e05e402a83450b1a30648fe4345868a00320bcc8110d461a7c02a817908fa00340548237120e5fdc54985c7141105e6351805508fa1a5434f800d02f22f2c61c8cba90231a8c006847d10220152315d4bf0d7e197413f868a815300740544345ace61b045ee8344815318ac51680a90e1653dc0978077075635a24c5c9a307b91b560d883750e3e1c843089030814b0964052462b801a1c2c23e862b0d46492c363d7f700a918ae363847d003a003451686a300aa1a7c41886d50e1618ac4c593571e162bac12c8bac93170b9454b8a492b520964c43462bab4618acc1146d58d3e2aac9ab8c908c57568c2da82bf0c561b52418c00d10235fdcb5948078bfe0f7c76247958d2a00343ca8695003a1b049e197730dda446c5298b5b0622152431b4795803a4f0c59246c7840a1b1c3c7c24100191b1e516870b18e60074516870b0d3e27e445b424d849a308a1d1c01d1666093636095ae840b1d4c00640a9945a02a410286c70f2a0074385824d0b6a0e8c9a384872fe632ca126c78f296a1edc4d9824d0e1a0fb4a3e88310e4217fc40386d11d8e31c23cac7bf1ece0fb45e146c78152081451690e7003a11f445b82e52e7a613a126cb1513b65cf453040a9840a093405486c7131502a605495bb134902a600e800d00ee1a7c34a80a9100a2c145b68c790daa2ae2126c8112b7600343518055134a09343ca4811803a28b400686a3100a0154bfb86950d3e22dcad18b048c37186c38f478f944e2a94b9e8b588dab08ec69a460f8476021c7b94205803a08120bcd7f302f21e3a102c60f131a28b4006812f29ee1b54408865d13a61a94102805493a7326451a4811b09e204434c94bd1929204664c984e8dab22dc5b386a500aa2d3c2e5848715c5183e4c68a2d0d4601542e5869f001a04bc7c889d313fa1974102d1fd090e1b543468d69090e172c1448285221e230c102860f1736204432649fd8d3e1c2c63989f985ca28bc78584550b8243124e9c69f1f2204bc6bc8b4b0b8227324d9ca35156652cc5b349a5865a0f4c9938aa705c5263696f86cd06764e2c6ec897e92e70094902495d8e3261f2342c6630d09252e2fc8ade925b00749a6473389261cca09dc4071451029e09d80a6924b061c507478981b61e22440d2cf18f90b86170872286470ab4395985f1fae1504191486fb0b6541a41fc3c906562504212483d87aa54d2416d1e132ba0332413c3db25e1205609792cd1af1204638c8428901f5b2c41e46db87e6341c36d90988fbf17c4408479187e62e3a3c1c46308b625323aac70724850dce6ef83728de31c1c8d346af8d825dd2340c3ed18c9199e79590da8c3f0fb41e486572bea24542144583821a1c0a2afc3cd055a1e0a28ac81526fd13d638c82ea89c3) (q (ReplayFast.packedGroup 6 0x2a3e5088be9057e53846498ba711262ddc6454a11974e2844649800d003a2d0c5478c91062a2aec557869f19152aee368869919192abe649800d2eea0a7c51682371d412a3e508847d192528465088c9130ea323a508c315190200745a18a1116e2587c5474a95a09241d2543c69319223204b398c8e950716d4939855494bb251c47443d787ae4d024a3c607128e6442529d349213526be05e83032ab926ae1dd96f8934f20dc56e87a293171ac48ff44ababb612aa2a3c547019905a6081804102d125e64bc984d146d25e634a8a948a2b0b1c28a497582065c42262d181098925ce00e812e92a313bc0544169803a04c207fc0ff02d11d3e959874e85eb0bd404648c7942207dc4d348ad966623f2412c7052a15203661982de8ec300745a2473984a228b233ad8f525ba185c4ba44f188161ce4374438b846e28b215ec98b0c2e25e2117c9a30e0e094433b84f108ca487c37f94012e2e53c4104992531660afc334871b19ba2f24286851312320af403d822f27a619d2117c01d025e084cc87822f0ec23e441c58767918e5f92117c12f042626bc1c5813b827608ba1c5cfcb1faa3f3475584ad07151d860978213259a27b47e58fd51f9a3aac34d838a8e7b329c60e8b7515824ed466a44f187a60cb427846758ba625ca336d52117bd183e0a685148b272db475d44f18e36144c17544cf8e0e0da2104c3db1759029e3368c17179a082455d80a7194213c42678cd089e3029c2788707179a0f348728cbc89e3082455d8ca1014e2f3466d84f1003a2dbc5298ec92b2a112c229876118a617dcc5f8085032e059439e8ce489e333441048abb1942029c3368c17179a133e00e8b6f14a6339452393b50f6a0c443be9945010a51aa053c01d16de2c1c1048ca114a619b460b8209157632f4764835b19ca1ed43d787f90f92164c2da80a703da07dc0618cd0814f082455d866d182e3cf46d88c7b014e339a104c4f1179a254433a8509197a17b40ba85f50c1e2c1c2678cdb0412339c1e7823b0ece0f7c66b87612ef658846f84675979a339465e85978bea05d439e44cf99ca0824673866d12a233445e68c171dba195c5838315115a4d94bba84cf0d7a165c63d854f0dd2207441287af0fce1f44406840b08960f7c33a8d03046e0d645b748ad853e00745b7820919ce2f3476e8b070cda305c32b88ad0f661f346d881ed197a5db41ad48ad8f3e2aba104cbcd0412336c38388ac84132f3410488ad894632f2104c01d179a339436086f72ee222b410496af19e1254665e940317991d9e1ab866d182e2c1cb5796628cdb2f341f6866d0ece2f347eb8ce48ecf26ac3368767066a2f3467282ad0d8a25424d5c767319619b23b3c9ab0ece2f3433682e119c926ae3b38bcd0cda0f4c4d582a5078605d465e49ab8ece2f3433689ab02da617c1568ed89357297405f862f1db11d9e1f68bcc8e2704640fa95e08cdb13c4672866d19b61c1c3898a5306ae2aec58386570ece31ec3198087101e34aa336c71306ae5abc3368c7b19ca1d9ec7a8cbc8cdb13bc52987612b5619b2389c71319b61c1c41e8cbc8e272c1c00e8b6f0c1e5abc3b095b513561eca307cce50b2f2f3435c8cbc89e300745b744a9803a0a361468b6500a90a363258b650bf22a1c25480a9051a13c4028876689e32a1c32585f9095202a41468f1e895312a427886f505161c4a146c28d0de913c632585f116ae2d9432585f1150e13c46448c67089e30f2278c4a90c9617c42fc8c891546047c27887fb0b2d13c611b94ea89532d9425486770ce6559c9a2951c895351ec32585f9150e194437a833131be2d9423385f1068e183c911812f307e402c80484f109523092307cf1d0cee2ce46268c2515062b841a3860e96cb192c2fc865126761f144e58461041d2a2629c8736822b1bf437f811494eb17cc5b249c7938e272434989cc941f1c3c02a49ef941e2da21f8c3f113dd289e00c97d2906320c424f84971dc520c688684ad1dc10e7e5c1883116fd0d2632b921f15260e7c32b870730ce0e7442490ff14ea289c5448349224a161c5f0995e944f0e7487f839f0e0e619c00c8027144e2f742ce85551cb92f864248a8912ae0e7cc33839d14ea0d24aa19124869328b42e9855506912f76014892b2d592f2e5248aca90930f244244bc5a842488ca764bbd8bf2082c5c894552fa12ec61ea8bad8e0e48025d0c1eb11f9181610596088abf17e49d98605033e2c9432544e18cae3b7415698ab0abe62dc2704b9f87da0f245c4872128fa2e6c8ce80bd061210a417393ab24352e6e5c48ed88ecb17e43b24b8f873a0fca5c4cedd05c12dde1f6833b286a1bd42ec974b2ee60adc4a84b7183e64e8a50aca1529e52db6ab8901096c763a40d88dcf01991d7612e8249005103f607e875c928b25140a44b37923e0f1a113c227320d29c6a4386ee84531c0c114811114f5234e1779000837f070c0df81052f7504ee538813b03ea300a463cca303ea4524603439baaf64a1a104c22516da17e415a83cf281a2d8c00d8051009a012459b849d18ee082410188c721de19041cd48c78e36231c54088d296db20142849700918f1ac446342b5844a0ad4a43987f2e012c165828493094e3b825b1c225003a0982191c3ed06460b82557caaf23e52d662ec8677008a311cc3880bd2d892d0638383450cae) (ReplayFast.packedGroup 6 0x4b2c1d883ab1ace47ea1ecc1850aae0074c1f8123032617c41ec92cb27c20eac6b343d9871217c4303858501865fb4c8886dd0e465edc0f1893731d25cd44768185003a048c066812d220a0af41734389a766030cc7486072fda225c391818525aa048c0f1934107620034a2b8a0515d2064c2ab801d0bca60fc9a18d66830b064c06199110dba181cbf6872331d2048c2f88173161a297445d83d90e02179cbdb98d7030a24dc1c4958d12450f660c980c331d2297445d8b0d0836048c30393b30c820f642838d908c834ecc0618b0d0326644436e86072fda1c8cc74889715fe078c38b8c4e832700740978193024621da0c9c0c332221b740d88193126e007430380c32fda55dc63e93b2832700740618b0d025d04b607980f72e69030e0c9812d2e6a06c44a388c3154e281495086072b26191432080c30be221ec3ef8c4f0e2e2912322c53b322119064b9812d2e6a17c430397db128e644429d85852f6e635c0d2896911865b44998861d8e0e1cb2096d911025a29742a093b28bc701dc45b85e30c3a029a31fc9c115960474576461d823a25e22f1c077307504b600e819308364a84c8886072b2606c409185f1041e21c407980ed01ce178c09686b105ce1c6c37c87070996008c00b8261246104b63039593025a629c96a45e38be2007409182bc8abb60fc0bc94f68327181c2f881928a5b067477d43c79d3a2932091c52d024608345ca412382465cd42968c390c0e17c42ae80bb29fe178cbf683c7112d178eb9a855d0ae6048c2f88c3910f5163e34e80548abb14b494441238c0e1c8c9d983f507aa14b430383f7189e5cd44bf8573008653fca7397350c0e17c4abb8123048231f2296c6070a5a4584b9a452d8192181c61c85f104165a2c43844d986ea227a26acb5729662a8a254c4a9150e21644e344a9939a135425489cf2ca2235226ac4a9139e1c3c4e4869b1385134e41399248953014c516866f0d4a003434c89c32fea27221e3c8812761080e1e393b32a86080a146c6770ce219648924203878e17c414682030ea658fc63e864e888b1114295853323b111168eb852d23c90f1ea3d8753040a3302194ca25191216fc61e42dfae0619ca16cd113081246ea146c2030ad65cd42fb97452b0e1d4c269420385b21924376863f051a080c473428d85b2191432486f5051a503412b875305a2315c19d801d01e61bb496b863f07ba3b0c61a8a69261e312c1e38b370ce21c0421b85b285b30b6416f938b17260b7c9c5856311e61bba16fc4a90dd90a36a3d828c85b32e1432486410c8e2f6a146d5670cee19cc37e828d0c92190416f428d851a0b64211801d0dda03cc1d58329088a1b3447444458362083a146c445003a0a32222d5670c92190433986770dfa0b7e90c85aa851b1bb4ab3828d0ce619dc32d82df0e3a192c300858f19990b7e5eb82d985b20b7c20fc6770dea485414e42dfa676010c20f82df0de60a34a0642df8e0e488216cc6ef0d9a1b3c4748dd9041e184c23042af941a5f044da42a987d654da146c6450c760a32152ca712ee904fe06480bb018e077c61a98a280c304fcc4d806081331c6c37d83be80c304fc04c85f300c20a94ba58b73186664aa152c1750666071e38b86fb078901862f98061075a135430e89ee827f17cc09f84dd038e0ed42f1871b0e120eb20e3c099027e13748a882af046608c426c85f3038e111430e8c330dda1c741e087170e05071e60483ad0df254f209fc5f3027e1c6c1da931a827f17cc37c891d0bce04fc0e382de827f1be42f985e7123a04fc0e3c55d0ade1d4400186ee827f1be4b1b80990be6071c07486f4813317cc1e68ac905523b4c19882d905d60b8c04c82a5000604fa16cc2a90be60f3438d8ed3159227d415282d9101927d619886fb079a0b9cb92809911a21bcc2ae862c85532b241e685f30bc613544fa871b079a1bec19891212a3e0f1447e80990ade0aa24facac909b213542f185f3079a008c00b835313ea44841e288fd066e0a9404c82eb14c217cca0693392b712b2656485f30bce1be42f993e085530f3417382eb0a3a0aa453d4ac9868a00741d64a1587921c1c19d8a1495773b7446a4aaf8382014a547d83f241d212ea8d81be84ab1c1c368825510965fb252bc25109c11fd65aa88d505af2abc51682510fea181c557870721ca28b452b82d709c62a3c91a83dc951f2abc38387f514ae17c432b91a72ef9295e55787070fea195ca018ae92c811fd65578a8f145a08dc5a58b3d1a8a2c6456e8ac915c24d9414f8225160e2f7cb1b8a57010e0b343ce87f50b232aec2c84b07955e2b9e516805100a52b865578a2d04ae138c5578b190cae1c1c48f964095bb195cc5c824904ba615427180289577112c0294aaf955e5acc5b34aaf96ce0034bfb957e951f63d446a49cd950e2732095c047020a068c0954a8788fa273c4e2d87511a9216642c86d111a92166c1989c49097100442c884a93df2de477648b7916e27ba508c09b05cd12fe50884bf15ce2a1c64693c33166324464586a10e1e309a543ca110e1e28449e984bf15ce309c34d86971922322c1988251045e2d64b8f4a11992612fc5738c8f174e0ab412c8c8d150e322c3578699192112fe6478a8f1922284464988930d321a946458c8d184e1c1c32b84bf29be176422d899d174d284650894e117d1)))) (q (q (ReplayFast.packedGroup 6 0xfbe1f7842a856b1f7cbc940d587e608043888f6706762dec37a904b242a1e2c9c286db01aa0ad4097855d1fde3fa46958ffd058626f236dc4c30ba508061f983d53246503c100833b15021bba36bc5d30aaa396a366c5551e25107e1f7902087e74f0c20f83f32095107e20f807914fd107e388833b0d9a107ca4180f10de9107e388833b083e003466f869717391b3600680a68cdf4fac43c458395162f940fb8c6c8a5b25dc56f44838b3e1c7a1ecc01d07b107ee4c381fb078511fe295860288c74b6c175445b801a3302212c6b7324e1aea208d83f1f9d0a365d58a0284a727ac02a414582fe0484cae93c316f2064c37784110ce219dc14686ff028a094cb9544118b0e0484cae8b790dea03d407597730bb22e3c884817f0e0e10948a8845b0696564c97986170821116e090995d16f25dcc9e9807717a110b630b90892eb9109638389a332aa503412497210cde29941a588548823007492e846932ae17f4a068ecf07b909ee32c920c84a71c74955417f82fe19dc876827b0cae19540bf870f003a109432b82372492094c52a86dc84a7094c2848213025e01dcc1f89ed1ab5094e1298bd084f719c40bfc17f082209ec231845b125624340a28589072e4b1413a8ebe84f7008c4ab417f84f61c3c22f845b082210b45498707017e139c0bf89572da619bc5168cc084f7118c22d892b0e0e121c32a827b200d10b6c1292a6884b0e7436d441188c6116c495870707f61044b698bd92e3a2e64549928e88230fec38786570cde28b45e842a18dae264420886d91d7d0a0e2c288690c2e028cc19886128fa1c8c79281e708fe120c84493ff292a052427386ad0e2a160a10fcc8927f22eba06ac29501aa0a72084c201315d035608480d505120a1c10f80ed084a07744bf874b2ce1088e2ae813c843f0354216413d9ace1c6a084c0d5050e0a0c8fa82e30446087c00c80d502120a241419447027a224c29680a916560a84873891d1ff914b62969447123a3ff446385c111a504f6111821f003247d4084828705120a0ca23813d0a5a24747f78fe91fbe0b04c9d452dacea466a09ec22323ea03540848287051200741418263288e466409e891d0543570410f826f003203541448287281e03b40ee807b019a1b34414413d87e222045818acb027a57041ef852c8447176410fc0d5050e0a2498240d5843e24ec1e983c91dee0f540848287051200741419447080e086c111878b0aba34ac1f88fef01aa3fa210fc10907a60f2477b828705120074141956707a60f543c59447080e157469583f11fbe3fbc7f4821f01ab0354150454783be151a084c95d021210b6143828908590426020801d136e042409849b792ba0a1c144801d247e4c8cbdd802326164c124dac94107812686043871292e717142a891ae8fab54dcb67446d88da012c175405b80b65f221e2c3c9078a1f541e14969a64a251e08693c491e723cc5eb49238d2e015248ec8c7003a22dc08e88d291cf607455a48d39e1660acc1d48c792f228ec51888bb8d3e029a230c61308c25d12180c8ff019a1c8418086f29073526c41c48b3a116440244fd02f1dbe05347e84897918e2792446d1451ddd22065668893159d21de00e81be8daf02fc36b84108aaf0e14756452da5620d6a209c52d033a3b0a125c9df07ae1c3c125841313b5092e9c2844b280208dc1eb92730b6a155c4d089d52372092c25444138826282c4f044138826277a2abc3d713be61d42ab83d710ee220444689d110e6275a446c705080e275c2fa91c914fa4bdc2c293f70c2e43842388ab29103155c33a89d690ef1c3c1eb455793be155c9e983d68aaf0f5c36894e10aad20b6ae984e6882761d41eb43ab803a0eaa1ebc9e307ae104c4ed4587824220b2209c00d0d2a1a8c34f89dd00aa30fc4f043d793c6007425489d7018628b411b825384a6241a1b1d26b04b70e2c1ac424b8cae0b7ca00870706c6096c12585890b0e50b44ce89e882ff185c4349783263a104cc19959307ae05fc36f908b277521c62e285bf097d21663408508901b08dcacb452d83b214b23fcc3db14211f7e0ee8a3489af17dc26b448987b6122239ec06111191bb607598ac84f7198413d46dd8fea2dd2325cc3b32690e4e3098392887b1c1c21e4647891e2c5a322c70724bd18961ed92748a7b189429e4641891e26da008c0310022234a152c2a5280105de32b98b91dba29ec5a0985482475bfcc659717066a0f4c117812330322e64320940d2d8605da320d717045e048c19a981931965bfc29d897e82ef005c29d833507a65e1c0bb8f1b1d99048eb7f98cb0a764ab4091932b2f0d181e1f68b888aaf2c74a2144cb98ca49fc4fe441b88362d84265860716be155c34d8b5a8c0f106c4e28b608aaf106c5b088d50da25fb432e8eb689971c3c597441b91aa106c5ad8699100a2d7a20dd3c311aa1b448fe95fc84ab1b4468e825487b3616c459438995ba1382130c01d0e7904b6096801d162612fc4ec8185830a59aa096c2530259064e2469933283106163da87f92b7d04b6bb78bbe82470f4c19a909d3195030e30380c32fda00341c481850326155c00e80c332221b7430397ed0e46106cc7481230b0a5edc0f180cd126e04b4b9a88ed307e0f6432084cb07ba4a3c011801719ba09841f88ad28c83048c2ab86070e460e24bdb8193003a) (ReplayFast.packedGroup 6 0x45600e8898813b002408980b100fe01f40ac88468013045400e811303420024254886327d61de49358eb506b221b405b88668013045400e8113013a00240f981910836235c337877f0efa202c3e7962b062249cc37a85b52809068608a811300fa02044ac87a10f3e1df43e693eb1dae218a0c8c11300fe01f40acc1f302320644092c77924d652ca08ad47b0139044e004801d10f202c443a807d01023a9411b823b1116500444840b182261de4935801d0162002444388c9148e24f2089c01d0162002403f807d110e23244c9893c816302c40048133003a030c43c88bd08364fac0fb877d0f9e245c9fb40b1826601fc03e80b10226242c4c9811f1d91044e0588113013a1c14099807f01064fac0fb87790efa49ac3e78359148e103c206823706220f7c39188f7079a4f8417585d70baa06cc84f4113818602c403f807d02261ed43be8993097d044e0618a47097d0396a1985d72b2502c6099800910fe030c44488850172210a056c01d11890276099891b015a267c004889500fa020405888b512b21e843be809c816326644b080ad133e020c03e80b10ef61fac4828345018624e49f689708163002444a809d80fe01f404e40ad92c2002444a8133123602b44b893eb120a018449c877b0fd6020c03e899927fa13f2056c0c312c102764a7899307290026004896100122414004809d01ba23ba04ec009120a00244b0813300120ddc03f8175075636ba004c13328f6002442f800912a60074004809d127a02e4464400980120f3cbcf409d80121c14251890e812f141ca20400982b21c1403f8081003a02b4ae9811300121c8c38f97552bd6262c85f8097166621bc5349097292e545c03f80810d8214d420b90bb216218a448888a9062a25b204bc403019a0ddc03f80812a2e42cc47680e501d20e141c18ed080130024390811302b202b40d095172ba6007438293f72fd2027404b948d30b648da04bc37507b2025c272409d810201fc1d090b28013044c0ac80ad0342545cae9801d0e0a07ac00486172c1a520491b80972062616a004c0ad02b2044c38e81a12a2e574c3828187001202c403f80810c2e544c85a93ab0d6e0db484b86650bf61c6c04e850713d206d485d81151f7e04942d090bc8343574c382807f00fa3bdc24086b30d621c840f597cb11fa177c04b8f551eca16943488f011eb9044e05681590e0a044c24086b10e3e1c84c6997ca822706a403e81a0815b05643828113034e071c0ac807f0106020485c8481060e437c041807f010242e40ac81c724c608cc11880231dee42bc0898705030e02b4004871d1b8e43649d5909f218e0dbc86b8ac7258621021b7c88f0e0a01fc04197990cfe43420e3c15902260074382807f0106020439081c72172432c240938f1df2319411293ab082e42a484f90c30812227445e823b2a7e244a0e3c159022606a638281a7835206ac38d41138e0a020c03e80811f06316c24081a70e461c840898ef932bd069e03e808301023e0c62d84e928ad06860408d3a82b310ac47c88250856071c38281592ba6583457582ad03420ee4a8b41a1b28a0ab47eb95170a8213aa0acc1c700fa069c695842b010602047c18c5b0776316c1ed8705010601f4391871b03423db442f808300fa052c0ac8f4f0b423e9a0d3c1c706de316c0d3991889d30e847c7436f8856071c27480c90a7e0dbc156994d147a545a274c4e9328a0ab4a8b84eb82da28aa215c3db2f3d071e1ed87052a6a23e40e38095013602841ed870500fe020c1f984a32c1a36d21f9d425055a0d4c1e183ff09b10e3600e88bc86df505c27541c783566462099c38d27ae266409983c9120904ce09988b5038e0e348728960838f01f404087090e2e1c1c46d894f130a0fcc3d08ebc82670dbc44a838d00fa02041e9894f120a0ab44b090e50e12071c69c88db02fa04cc08f8d6287e70dbc44a838d00fe01f43be899311b6258438490e486df0e341f9842b13325ae437b8905329a0ab41b7442b916a0e3403e80810de2261400e8eb311b50fce9c5838d871a10ac4b0801d288e16d4382807d1192217c2e7893d1242047447c83f30e2624bca85888687e7020c03e83f288570e344a943f38a96113c2cc87f709f50fbe447807f00fa02041f78f551eee3de476d867b1ef90fbe03e867d0cfe3e94358993687d7020c03e935f1ef50fa60ba85f507aa01fc041807d010253cc79386fb1b4e36cc697853f136a5d8407480eb0de50e5600e88da871b0e341ca93f912090e561ca801d27f222e21cac873072a01f4389884f003a01fc041947d2b62175c2ea812f10b6047c7e24395988621f21c6c01d00fe01f44b8841b10e622249418862856b1b04090967318ca2e2c1b688bf115909c6334870b04e20ad411d800d0d46015440289070b725fdc46942b5803a2042138c47d0d2a003434f86a30d8e333a100cd731aca1b946be40e193c604745d740d58676035407086f5079257041f583e9281e03d48248a15107e30cc42284670a6e511c2aa919f234a124c02a40e181aa0f24ae083eb07d2408a06ac3f301aa619c4e58f6706761bd4377904b1e3215dc362807b0b760a5206ac20107e63d9c19d80d506920fbc5bd86f50dde1b0c0708f31056a28a461989670f5203c4852829b071a09c4503903681c32dec19d83ef198e0e5415a8ef701c1)) (q (ReplayFast.packedGroup 6 0x63c03581cd01a61cfc3af85e1057e00d4969805701fa0b1c16183132926023c0d781c7041206cc1128db728aa39ba104ce211b5213446c441c79bda36942688d82836708945938e6728aa36d20d7ce611bd2387c5938e5481fb065c0e6818f01a601ac3a2878503fa18a42f0803525a6101c15f80fd1cb238cc7978e6081fb07340c780d300d61d143c281fd0bc200d4969840b0f961ef43e4879b2e36065c314873f0ffa4a7c3af840701fa64a41be87e505924e5c05a8602834f368c7978d9a81fb0afc1bd80fd03420a146c68e3709a236b20d0ce051c223cbc70c4197839a01ac39f87fd1069064611982312db1060e05e82b705720d4411996d882ff231c26292670a7a1a4c0534159b07e01dc2ae414f920e2c52099c72514f2193a092c1f9097d048e93983aa822b14e426f40e1a73e03c4b0e40dd8306060400b81fa8163446480e818f1f55027e1a38d6c81032904125809f146e1c1c04084a31449020604089f1013e28dc00e860701620abc3198a8e816302044f8809f146e1c1c0a78a24813f092c04089f1013e290c1f686931d52029a056c3ed07aa0c8c15687231fae02541e181e506e9027e12580810d0227c2040c0811449020e36082a48103290406183d7010628dc00e84070cae027c1a583ab2c3e020204fc083146e1c1cb204099818616d42aa80a310ae05fc7924083803a12a43348083141a286c22a9595022e60fc07085f5080e007452080dd079e05d42cb83ab15aa0e3cb239126810763d45204081825e084c146841080ff2cfc52c8087159501f609780a12e250026004807700fa002434c888f0d4a1b1c0d3407d80fe23ac0d3992d00fe01f447581a701321f24040840a80ff069c402800900fe223c34a81a7003a26043fa96c3145a22c411b812480ff01f43dd81a72886098c1bd83df1d5101f600e81a7010608dc03e80ad09c201fc004870b013e02a42cb8259117e234a04fc09f034d02b6041823700fe23da041c7af016201f403f80ad0342020a056c7af06b22322041c07d010602b44138190815b1ebc0d7408380fe01f43d781a715ba06ba03fc07f00fa1f9c0d380090152048c041811480ff04cc03e81a7013e02b447c407d8f3600740ac801d034e08dc03e88a5118a08eca00894280fb002411b8a2d00fe08dc3f3800900fa254404188fb12aa0f3c2fa817519de1c6a0acc1590f5e065a0d7c0091126071a0d0c237034e0d14471801d11710456497859711e902b60d38009068a163447d408186225dca03ec79b00fa02040d080ad03421e6c0d38099001201f4040811504e23af44ac82cb0622007446088c905ae01842b5933b035d0456450811500fe229c3bb81a700fa264c44d86b910e906863cd81a7013201f404088ab126225644aa873d1301065e1ac88988247069c0048a2d015225542cb88fa81630d6446240ad914a3af4056409d8406051204cc00908fa026400481230132027400e88d7001228b411b8251024a22c204ec0b1013a0024a6194350e7204cc006807700a63d9c9099219265e223cbd883ea8133002444980b101322552092c07d01023a9204cc0090d4a015404c80090d32223c386800d0e0e19742da8957090e0c6a058c0b127f20272058c009112623ec05880090e72240404e8009001a1a6412a888e8163002404e80b100aa003434e8f67111d02c604e9675013a2e3c04c809d0012224c05889cb12ca482c43340b180121c1cc908203145a20f43cc8739298650d4123800d00a6195c7b381a116a60e64bd883ee8133027441580990162065c0d9801d0eee04941044083810601f427f4209801201fc03e88cf11f6250c030899311160fa42f6800c838f0d6446741b38012224c4aa41978012048e449898081630074058882b0f5e002409181970e7206ca0dec5d5075906ce3d781a70342018446481a9816e0d620d0c65703421c1ca79807f00fa020431981a92a8606cc21285dd1ead06ce0d486b1286906a600481a10c6628b432b97d90d6a223cbd8938507d6530cc399344834f003400441a1840621620cbc00904b6235a091c34907ce2652058c0b11055044e101812281631ebc00e800904b622e204cc82b0fce027400488930162007404c8755032e181c0898191832222e20cbc7e7010601f44ad80c30be6065a04cc3d312f623ec1f68323055a0b84c2f81ab0131065e4b593ed126906463bb807f00fa21f44c988f682b301f404082cc81630024449882b0f3601f4040815912f602c445741598012224c0ac88ab145a229c41587e7032222849f880c31151064632b8707150a62dc184814f290905660c8801d02b10646004889310561e6c03e8081059a08dc0c881970f36020403e82cd046e002444987e70f5e02a451683d50bea23ec498835b02ea4fc408b81bd041625920cbc82b0f36020403e82cd046e0024449877700fe04cc47d86b91116264c4a14191801228b44aa41598012224c415879b00fa0204467929d026728b4004412591260022089c7070412469c47a93f10259027604e8077001102761c6800900fa020404e889d1d6a244c1b1879d01630e2c166409d8012003404e8913016223c45a08389121d02c676e88f0813b0024006817911e2165c4874009801204cc429801d117a044c09280090266214c00e88bd00fa044c08c807f032d00260588009013a) (q (ReplayFast.packedGroup 6 0x136033852b0a5e149415f85ff020e04fc02680d320d2423c0c7c23120be0b0c1608f53011e4112069c0af057e063c8329063096e11c433c8687208e0a4c5939053255e4a7c39f80d320c200cc9e640d3a0c6419421f850300a251440694293a0c64194238868700ce0a5a0c7c2bf031e420c112c4b7044a3d3c99782a2844b12dc6cb82bf058e0b0c820905b044a3be49c782a300a20a4a151c1af20f50a4e21b899c831f0afc0c781cd839a41643588b270eb240fc1638f4c839b0afc16182c11e9a023c81f418f896e10fc9cf8687039a1ac4c4690791e8206bc0c7850300a251442bc41cd887e4e7c3438067057e1d644fb8297164e06bc0c7cf4b0586415a026c13f020e019c295852f009a0a8c8d0818f057e07343588b270e5e0a4a0e6c1cd0b463b9a0e6c4072b9203ac99485a3039a43ea151c2bf235608c47c9912b011f012404b404d827e041c295851f011e01348c882a322ee0c2415280f501d644547d38409006a46f496c9018854b4ca498795f723790a8e745840705860b047d3913d01d64ca48de8409222a076c99f404d809a39220ccc209202d00d60ab8034809b14bc29581fd057e17fc18a82a3009a1d644fb924f2b1a3e7400684a7279e1d1c3ff86a90cf211c42b38674809b0afc033843f0462101c356804d0a0e62dc15c8f9708123dc407a81db042e066401d8470809b1ab415f8067087e08c420380b324460abc16082a51eea353c02682b91f2e10247b880f503b6083c0b9894485730e14091404d80a201347ce8d2b279e1cfc0b5c76f1a9e03f40b58f62854b0afc075915b265237ec89782a521c50abe7148f8501d64ca441782a584125902151c2bf00ce08c41618e2a846702147ba82c322da4f3c39f876f0466098e7f6825b820655aa119ce292a1e03f485e418d810a3dd4161802d09de140cc5b916d279e1d043a6808b030e52bc97390bd031a3fb2118c6b1164e3bca0fec2bf23aa46340fe8fa3058e0b0c89b8b2722e507f615f80970eb201243589137058245ca047c13f020e101c295852f0bfe57240fe85a3011e086e15f8ef921e2442c87a82c329f6141c7b5408f8b460afc77c821b29f657ac281850702ca3c942688377039a45748c18f89011e08862538a528437101c15f918922de073416182c1061e0e140f392c31f3e44cc20283ab002e62d4412915a83fb101c0e3962c839b10248da840902cd071e1c292c326860434b6c4167857e059c7ca80970eb20124358912d0582459a0b3c2bf058e0b0c8968b2722cd04fe083852b0a5e149428f85ff027e07340b391a323b65b1c73f918b0b3a07f4381810d04124b0c0e341fd880e0afc77c95eb22e2134416191b71f421024209910c82cf101c2d381fd0b4646b48c98e8f0436445c20491bf061e4b641c281e7080a406c035873f0ede059c86d83b90e0653ec356955b00c21b7a10dce8f057e08243818ef92bd645e420982c31f5108261c0810d2649073628f81cd23a607f62d191e6839b07348d6919323b610fc3418e8f080e169c9d7838112d2445c20491bf061e079c20286d10772525a0e6c2bf0b46468c8c581cd1df257ac223866122e2042c01482c305823e840249134839b39fc4a396df2586076c0e3d1b70812443209fc40720ce41c4849908d210a0c5409f868700ce121c0d7907d052e0afc593943f09e506ce13592af043a41745939042835f129c02a413f9b32419c15f994908e241f424785cf0b364f3c1d5874700ee1ffc35586690cd6410c593892d009213ca083c4070a5614bc29280af016a147c15f8f2f035e06cc838908d210a041cca48471050a41f424785cf209a00cc1d581c700de0ddc9ca41079e5e166c21f8d990606019c33c8687090e4ebc82681fd094e41f40e6929f0e7e0a2c82192e1003a04fc912852d020e5c4209fcb790d7e559c09f90390a59071e11081c683fb0a2c9d29042839b09ac95781c7843a417482186b105a106ce15f8f2f0a5e14940d985a3234506ce14585a306060afc797852f0a4a147c2ff96c71cfe44d40d980cd01d23e8416291710d62060a0d9c2bf1e5e44d403380bb06ce079c0f082d322e20b147d094a110a211220d7c2bf080e3cbc2929093057e101c7978525235a0a148ab85ff0a56479c181851f242e194488b80af016a06bc03b837700ce007414583a1227e0204018900102ae07e494f901b08361cfc081823b00de332c78f89192802579a0d7c525057e3cbc09191ac834f005482891590b4645520d0d09523de065e2d191de831f168c8be40fd9e4a0e04b2040d3a0ce419483184b726ee15e2047d14720c6430402dc3871e4900d60cb81cd031e034c03587450f0a07f431486270e7e1ff43e092c1006a4b4c20387430bc20afc02b971b011e4edc07e81af0366069c724805b03421cbc358847f1c81016e004805b0f0214bc6c685a31c79069e0048f2f1d220a14708805b0f0214bc0d385a31d0106ce0e680d3031e1784035873f006a4b4c20387450f0a07f431481972e36023c9db80fd057e39647978e32835f0afc0d98f2f035e39620d9ce1d05ee3ffc1f282a30a5e0ddc10d82211c7a3ca40d041af857e3cbc71382c5051637e207ed2c1057e39847278db701fa38bc16282f71c020a8c13f82211c3103f60048e9501ee0bf41428e1900b61e0428f81a703c20332047d71b032e) (ReplayFast.packedGroup 6 0x2c48f191112c1502c62d18fab23a246548e082c7279e450439f874125ce1f043a683e101160ddc99280b080db14cc6d1804d0a5601b484782bf0a3e17fc84184b70a5641bc0c4822520c906266cb8f2f0dd603dc20e98a90e3501b6026852f057e01b48438d9520da06248318f2f14f21bac20e8b2505b612620c4c2bf039901b60268067057e01b423884b70312063c83441899e5e03dc15093c080db013405780b50a3e0afc2ff86790d0e01b40178189209e16b40d9806f0e7e4a7c95781970612417a0d9c4a72fc6140c83f4197a55e09acaa8905e83131a1c026851f0bfe12dc2cd81890c9203d4a51936f0d9663444af85e8831301342ff851f00da1a1c33c802f009a00ec05982bf0bfe06246bf9027032e041c8144197815e147c15f92af253e1cfc03784a7205e4cbc79f8117058640aa0c4c157005e01ac01a92d30e7e061c94f86ed1a5a3d0c95781071e8901b6341843f057e01b48398d8f1f6a5b2cbee859b1692041c75c406d857e01b47dd97dd1ea6045c83482c3058e417c5939044822f0afc79780f7132101b621f82bf096e01b46ab818927e641e469581171f663cbc53c841d164a5f120c4d4631f66045c69580eb0a0e4d6208bc2bf05860b1c7d88b271f5d01b6341806c820f0c24083406d857e5f7425b843f00da045c28286710342065c18486b113161cec9278189056d0686ab5836b26a5065e15f8f411e5e4e3481d8d86822f0afcbee84b7087e1394bb093772f8a15e453c86431e825f6cab5406d8a0611a2026c03b0a5614bc2928533015e02d415f85ff009a41c4849908d212a421421f806d1f72065c08b802d00663d4483e850b096611a20cbc43f1b320afc23899490b36173c0cb96cb2f322d241b290432cb204c47a88019058a0b1c82e90670d6257ba0cbd07d1b321ab4af5800d020a2d2482186770cd6337a0c4c17531c9045e6cc86790d061a1cb65904d03664a7c39f806f094e41f4bcc83652e2101b62928533212a14bc842852b211a366405a851f057e17fc0368117206606243419798831310fc23899492f3253ec35695eb2ab617cc0c49003316263720c4d59f0032542428e4117a11a36640ab81a108e25e642e786ad001a0202036c02f022e149429990950a5e4214295908d00ce02bc05980b50a3e0afc2ff8189032e40cc29681a108e2652424785cf00da02040c3800d00a62474637928c834319e4343904d00d64a5c0d941978dfe1c040178d99057e07640cb86790d0e41340d9929f0e7e01bc253907d0452410c0d0958d0a163d4416382c520ce4174079875083431ac436980f301ce3d020cbc6ff0e02366423899490b9e0684358819683430764927958d0bba19c448e80610a3a067480f419783b24e1448e81970d8a2a041a5944d01e613ca0c4c701087e4094c5186b120ba3cac81981890d62417423899490b9e4e140cb837706fe0d0c03b9077307e061c3ba41978756247421186f4831319e4343929920990136295852f0a4a14cc15f85ff009a46b48f791e723b63a3c21f85a7032e406c0c4848f08e24ebc1c082091e4a199c88b41979d1e040c5a4913f032e1c0c1c083651e4a1cec8bc82c52cb23ea20cbc2bf1df257ac8bc82c1058a464c7d481a32b8d06262928e8f0a56479c29991ef015e17fc0178189222e08243818ef92bd645e40858f2526220ddc9a59156831300bc29280af016602d40ab96e900da1cfc0c487c121b613441f191be809b168c026852f0a4a14cc2ff91a323be5b1c73f80d31e4a57acb6c91a31e4a434c104910d00ce0074795900f12ea4dea083c6b12ff101362978525009a168c8d196c70a4a14bc73f851f0bfe173c0698f25075657acb6c810d029202ec4c840d3870a1c8a026c52f0a4a14cc0cb403b8a5e1494299804d03420134203852b0a5e14cc05a851f057e17fc06981071d3247b48d891e3087e00ec23885a7055e407415c808f1f5600d488c80f503b6082410782170e061974aad855f2b190ae6203843f08e2169c157901d1d324504166949f0572005c086810b1eb6525a166c2bf22f60b147d587591eb241e215cc5a71d320ae4c509311050a524488c91950812470215cd1410cf2019c8ac821d04d64a7c39f806b223203d40ed8751052d0abe74c82bf02065f745a48fab22820b1c162919522f603dc17e949f050a0d04c4695ee807714bc299810723c646c429591ed080e02bc05a82bf091e12c48e8803300de1cfc94f803b02065f747d5956b22820b1c8ca801d050a4564800837731b500ee08385330a5e478c258852b23da10fc8d88407057e17fc80e82af011e3eac01a911901ea076c10782170ae2159401d927318fa05cc9c293112f2a2472157c533020e02bc247852f23c612c48e8803300de1d1c3ff8067228219ac1579195062a0b0435386ab22f619e403b947e855f14cc8a080af091e14bc8f184b123a200cc037873f253e46c420380b5050a456480083770245041e203852f0a6602bc05a82bf2b92041c24784b7097a46a488991cb006601bc39f929f05264b0c16c918f050a4554151837720020a96145913a8547173c1d542938a5e17fc2228533002e040c04b9015006a3e92118c5a30889041e2978533057e168c1188fa5265e041a118c5330a5e168c20395c9222600d480a813f803a25d4083c1af2395034e02685331b45))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c214871b0756173c9b7405b8e2e10a49a14017857e005c086810f012e012438140358a5e17fc28f852b0036168c15f8025008e1d64024803500b657acb6c810d25865fa4b6f40358bfe147c297852b0036168c01282bf008e1d64024803501a65b640868ad0806b14bc2ff851f0a56006c2d182bf008e1d648a189f7015e57ac792837700c200d48ae8221230501867c08f990066129c9a540358bfe147c297852b003657ac0f0810b29f613bc22386fd0b460afc0238759009227dc057802d058e0b0c88f916b16924f3c7f58741006a01843a6821b011603d40c3821080c314bc2ff851f0a56006c2d180252bd63c941bb84d1057e011c3ac80490c920b6c10d8061034a6402030c52f13ee0afc3ac80b3016a01847c480351fe101860b383e10f861d0c03593cf200901266a38e23058638ea023c5a31df20c24358898b056e1cbc01384ed2ec20184346886a804b0afc8be80250d622c9c3ac84db225100968be82bf22c63b9c160808f2251006e8d085a32312006c00b80fb021a043c08590d11cfa0afc3818ef922de0b0c7cf80eb265e62d499491c3030e46d40e887730e864f3a00dc5a32312006c2d191891cfa0afc2ce802522de0b0c1608f9f226601244c640258b3a4b0c2d18e7d1df20c2405897cf293e5b7cb6c99652216258c0a383b321a20b6c02380252c29011e73e85cf0faa0eaa012ce7d2a1604bc795900c8037009c2d18e7d057e167400d916f1df24e3cb6f96d9241a02ec1d984bd05b655042bd401b803639f415f82c305823e7c899932f04f624b2007c52b001e46ac7459191004a011c7d380eb01fa4ca480c91bd020e44540589177058244f402493371e361c6a083c0b3016a01acc52873e81fb0afc0238fa701d64b6441081a3036a096c89e82c122ee0c2493891fe808f0afc16382c3227a4fd48bb40258a5614bc0fe800f2322147c15f8025008e3e9c163913d0162445400e80352032040ca3840b183b62622023c3091df203ac5b5930f03c2445486b8f2b2032011c00e81030261009615f936522ee0b0c1608fa7227a012400e89a4801f14bc29581fd015e02cc15f800f1c8e00943588e290f2e0b0c6fd808f1a9d00967238e5b0dee0afc927875913ee353c1638233164e37ea007c52f0a5607f42ff800f004a5634238856900c74ca43914025a49e0afc3ac851f087e1a0c01287013146041c07e8f92804b1a0c80b400f8d5a1ac4297852b03fa17fc0128f930162003c03140b18d5a0662031cf8b1eea3e4c87b803504c5009635686b1057e1bb4283808f244644ac07e8f2c801f02cc7c98063004a140c26e8f9d279e1cfc0cc8f71001e3d8c08581e109a25c3c792400f9f0a3dd47958fed25b24b9c7cb8187001d00967ba82bf244600947ce9385279e068439f816b1fd9018e05780b3031a488c1198025896261e200ac06d009a00ec295852f0a6602bc2ff8197031e009400a806323c646548d880b1223203d42ab8724816302c4085810321ba3cac80e40b181620ddc1c3838122b2169c38184790cba1acc015847122f6123c9a540b1887e0afc79290dd0b4e3cac80e97dd16925a62031c52f0a660afc2d191a9231e1bbc03195c922260a4c05883ab0292173c2e69942816314cc29785a323520afcae49113231e0a4c033838701623e940478296816314cc29791a9006a0b1c058901480c7147c03185330b4614bc8d49113073a3c9486a82bf05263cac80a97dd1f4a0b1c058d56b2275018e32480f503b62424592857e802b14cc297804d00da17fc29581970076147c15f80632352478c00a86e10676572488980b1202a5f747d2801d051625d489d813f2396619403b82a281633cac86a81e116f1005603685330a5e018c8d491e3009a03dc01285ff0a56065c0c7851f057e005420e8b250afa172ca4c40158a6614bc8d491e301ee02bc28f83670ec61d4400a81a70516444cbba91750d1e44ec149803102920ddc03b83a12d524d2a031c0250a6614bc026806d0bfe14ac0cb818f0076147c2d191b101620a2c2d19141280203dc0318423064e10749c68997164a62a424c86092445018e15f8d0b0cba1acc90c917b23a20b143358fab1816303c37685070a6a1a64911819f00c63042058c5a30a3e49cca1a8b79028e0eaa012c5330a5e013403685ff0a56065c01d82bf0eb2009405885a322f63eac16282c32282465414591b0816300ec026806d004a0afc2ff85330a5e14ac0cb875923523e948ba82c3058a0a948c740258bfe14cc297852b032e063c28f82bf0162060c8d491e3004a13b4273806103220aea0c1c2bf249e563403085851e0d02c62ff851f016a02cc05785330a5e14ac0cb8189057e02c48d491e3030600940c5858105b6064415d83b5292d00960138025088e0adc06396de831714cc29787591f4a00b4057848f00de1d043a691a90306147c27684e709de159404581872eee444c14980350316405486a92e901fa24640c8959e816327dc15f8759087e493cac685a708e24d8c2f484ef0b4662fc2b4810b03c246c47d58f070a122cec3a8802d0161065e11891ea831306240c7ce990b463a1a0c4c2bf0e5e063c2768585031246c42d191a883130afc397818f293e0624783418f887e111c3484189857e0adc18380bd2bde27dc3ac872f09da139cc51817d283613bc1da80290056) (ReplayFast.packedGroup 6 0x6d4284826d0c3e081c2a341b5814628b4041870700ca17f4a79408387da1c84b30947d01461c1c1e480650106184c5e7864b019a3b54106861e8267081c1504099841617e45c880990c2204ca051c0650146064e2478034829f56e423640a38146053c3859962829f028c385800d2ee61cb2051c0651126028c1f68bb28147224c03287210da232ca032c61700c902664cb98ae80cb00749fc88930132028c03280c311065fb4873923310561fcc1258b152b7e2ea2032d3f901461c8c1fb8065015208dc04c80c31126007407cc14f24f204b2051d3f90132224c5e140998e0e20f451680c30e1602642e9886927f2185c2c280a327f2195407c879103d103e632a865727ee0fd4c1993f929f610b484584b729861b7a051c707003a19c438182272589026604c93f910d260cc051861705063c9484495eb2879026600e8a2d0e0e1c2c2f99277013253cc07c881480eb048410194e1032601d20d9c3cd09a6487c37f8659024206a40d9872307fe18b419b86f501d6481a0d9c3cd0e0e4f8404597170406448438e8a95066e1bd477486390bfa0bac12e894c822b04540f288ca8353206c37741a7a7ee59041dc94ac834b100c1b887228347170c2db8c888333446c386882b0fe616445a341978332068c5ea8bf1032e1a6c5f64197832e2fcc0cc8bf103461a945ea419783322fc40d281970e210696b288bee8347068c3878bf28347068c0cc8bf1001a28b439c895704ae091c34c8be717da23841a9864483471c3c5f9889317d506660cc81a317d506660cc80c50019068e449819983322fca0cfd54305be26720ccd87517dd065e0cb83a121c22f9a0cbcbeb032e12fc2e886a117a9065e00e862313ca12fc5358b1f31da07d4aee4075b0ea0484acc8075015d064e38793c3154a064c2c489ef0323188485397e8828b048406688ff305901d610181450b0a4fdc8709833295a1b3c0f18c6f080a57640be843d019a095c5bc80750ce6196c9189870831f0f241f68986818b195c33880c52eb6550c36086af0cae080c3838c65028a2e2cbce8307080a1194159899c831b06345d7961f1911063610f818d097e2fcc54c81f7194a063c00e821f17e62d343d882370476500464d418f87be4fdc644418d8186322206ec3c928fa3b541f693f90a122f3c3108181284603720c5c707101d002600489a683130024598418380121cca0bbc00915e905ae00487e282cf0024609413f80123052093c00925dd045e00487ec821f00243ad410d80124ad2085c0092515005600a8e5a820f538493985cd017503f6145871081f71c1445940d381a607d40f98bf481a7279c0fb8a1c818f15ecb09939a81770134c3a80ae816b51ec05a404d807600745aa8035190e114c51185bf2cad00ee3508035806a013401d8cc300aa174405ad4e1195a00745aa8bfd190e02e4511403b900a00d4026803a815f007405788d48167021ca3740af99562fec64280b91441022e36783250ddd020e1e483ed0c0901360268bb901162ecc0418bb681174f0c34a8bb4809b01340458055015e133400640af8b1a32d2045c04d01160154c988cbe81171c1ca8580553262049a026c04d00aa0034402808b145a08dc00e8b55120e321c2e08a22811701dc23e8af7196a274c138404d809a224c00688bf196901365168249001a05dc0294035806a013439c803501160132056c0bd017e24a2045c69f176632cc12c83a480db200c40e863103da1ba4188953880c30fb405682e0809b283c61e803500765b0c65b86932fee029a01dca0f198100d601a8a0f0076013461e8bff00c2022c6608af900da5dd2045cbff0116330432b9365270a5864aed408f8f5e06a2045caf900db0a7c66080b700d73a8c8f94061941e2be45ff8035196e575434983df014e1c843688cc0809b00ec01a804d00aa01ac030869f001a1b441d24061945a08dc0068657270a1b44b0c81c1053e0182035c69f001a01ac34c97f7196101ae0068a2d0cae5084bba82372c32488c14f97f300c30d8c3ce869923e62fe2026cadb0d3e2bc4006869900a62bcc22f86d1178900ee01a8a0f00aa00ec02683ed079201ac036824700c25822036d4012d3e1422035c06d00d65004660406b87920fb412382572c12601c03581fb26c20ada036c3ed079228b4123960900c20034035d80707da1c1c32b94f32c3217f431d820d06ea1c92030c783270a452a026c04d1775011e1238657008e4e12026c03b145a091c00680530cae011e12f845f095500ee01d8cb7143e52f4641403b91261a4c0538cc10da2510c390980d07da3bda01ac01d141e2d5c596801d001a1a7c34c8035169e2d44a7e8bc4806b007400686990da22d42012c11d2a95006e00d85330a4a477a00dd1dd0a4e479200bc017058a0b1c70d40179bc60b0c6f2401580e2359a007c51f0bfe00ec026806d002a045c295852f0a3e0afc007801b0b46011c00b8e231c760124160808f1be5005e297851f0a56003c00d85a3004a005c1c080350d5a5b6200bc52f0bfe147c295801b0b46009415f8047006a1ab400b92c300ce3c940a49325018e02ec2ce805b0e06018438c836127fe01ac1d598db0b9a1604b6a8aa50d7e141c1168297034206e47608a6c80d73c942ff93ff24264b0c99282bf078a62bc1aa82270dda289cc5583f107521572030c0bb00b6)) (q (ReplayFast.packedGroup 6 0x3e668281611a11035e07c80d71426008464d870f00aa04cc548813921c2320a09cc02119360ea45cb8ba8826721c425f8021193600745a294b30f5e538441d819681f30084a3d8c9a81af008464d83a129de2ea41fd834b2b2616841c840bda966551c4b940ad813602b405e94e100aa114c00e88d50042334c55f8a5b247a16643fd87b7148d02f600e88d5004202f452d8abf19a6123c056809b01021fbc01281f50ed2057c0b1945b047608e411e8b092b762e043898139218a0344226813e817b538404d40ad8136007409792cd004232941d48d688137007446a809b032e008465284bf259a285c1ad87af10761c3c541409b8136007446a8aa914e602e44d8409b803a235408f809a814b114c862409b842600744f6812f1ab50086010800c808f0f34b448b9a804301dc02980470136008405288050159029600e804700a6026c402870b116e1c2c05240ad82f2332434c8cc4814b0b9495c88d2808f01dc05286570e0e026c00e80ad145a094412f886f224a011c2da86570e0e0f4418d4047945a094405685b5014a013c3b58046815b007401080c5013628b411b81990d3202b2052d8770cae1c1c052819f26c9029602986570e0e008416f8671133a1174aa192f307660ef4a5680d68137026c3838655001a1b44200942129da10fc05282b315ce2672052c00d11c262cc04dc00d00ee04cc07c801d009e014c0bc80210e16026c02a80a5120e1c3411b882b106602a43d787d1300a0ac40b684cb017905b60bc8197148e29ba099c01d009e014c0bc802101360154052841b14a22d145918cf3100e491a07cc8e1003a013c029817900421c2c368865d0136015405282590d6e0a9c16e80bd8d4a5d0204dd7f70019014e07c802108fa014c1e7800d003a04cc11b925b01361c1c32b8257017a00d405286a5015902f62f6891f183d026e07c8053079e04cc92d809b003a3bd4503849d017904ce0298a2d2c3e02f207cc0f915ce014c0ba80bc81f3014c0b8817508fa1c2c006847701f21244368950b0326187207cc0f9001a014c0b88175017a44949c2870725e60ef40e040bd88fa02f207cc05302ea11f451680bd806a224c3528cb48137003404ac2ad079e02541749945065e093c05e4095879e025404d80bd87e605c40b684d880a702f41ed8052817b02f423e800d11c208d2029c077001a014c0998021009e007405e816f033605cc36c80f9046e0ba404a861481f3224c07c417382e61c9c35b93830dfa1fe430c946c833705cc2fa86b1054e0aac39389bf080a078c0ee98d882df17d402785eb02de4d02099c61700a502f60298739001a195c516825f09c6449430b817280a7014c39c80bc80a7224c5d9802100a6029401a405380ee003432b8707003a04cc0108a2d00a6238411b94852f7a3084b0c858f0333241c0cc4133801a1b6405e884d2ee902f64498bb2815b241c3fa40a58b7a154a050c3db2d7626a2010c0bd1ebe02840108054814302f40cd82050bf2003402780a521e61c2c0994021817a00740cd848f0bf243cc06196a1015a0f6c57d84672e22028401040ad891e081405e85f903360f6c06181b1015a2d8c0e8860d12663f048458d232776546cba9802083a3263c0d880c3015a1b520cdc205017a030c01a848f001a1a942c786a3196a32ec09188e082673d7c39641238e0e459205ec077024617dc05e870b001a135c099819b0482073655e872c833717dc360856b258e118419e83008267066c9c5800d0266080c02a812319ba013c05e801d07ba073413686570316135c2fb870b07fe0ebc06689370d0a5dd47e9871d0c9e03b41d58f911fed0736c0283af1d5104cec9881238186048c03b8133003a080c38586dd0337030c3528034826705e400e8b4e824701dc054800d033609b4027938b0c1a4b7c1208a330ea60ffcbd881cd0b6a03340e887c50266048c28b41d1818607342de8034839b61ac054419b815202f4061938b25be0c3ca428205001a09045578234817b01dc061800d039a3194c4c86c10e3e184c1c98865033602f447e41cd81861ce4027870b001a02940c9872c826730ac2c786a5193d039e18a86368107538402783ed00da4fdc660406da9c201b4368872107da013cc198bba80db020c1d4804f010210640f6801d0542319439093f727161c8c10380e701ea1af42ff8bbb00c207340998c67009e07440368ac113422c2a0e8caad30de2bf2036c54f2a9601b2099c6dd0266106a0e6c04f003a60fa099cb3f00fe153c6a640a3978e08ec58d40838266020c1a485d92f7e028c14d4083810656ec19693ef07ea2d74099c0ed0541020e04180a386720a82041c04f100a1c44c9d97fb01060a7414a91991dee3dfa041c8050e22247400e804f327631cc45b81ed046e0d7c3da877d0266564447340659dea281c695404f81461ce40328083009e2eda0daccdd0bee47a4306938b082a4472027c0830146013c5d8870700ca0f241f6947d1daa192c390408381460d24051804f17621c1c032808307920fb4a3e87210c963c3c1a98aa48107028c51680a3048e028c0278083202616248924083809e404c05182550cae1c1c385801d0e060d5411396191fa60e8c2e9978e809f06d403280a3145a020c0278707003a195c12f8c21069221ba0dac08300ca2eda041c0a3145a0fb4a3e87210106) (q (ReplayFast.packedGroup 6 0x9941d581e703b610a2079c1b10092123c25b80b1012e5fcc186853b00721be407980eb03220332079c0210e0a2c2400bc015002e34f469982c11a71025e186853b0072005438386f70e2e1c1436f829d00421c8c1c191f504fa0b8c35d80193276025c00b8d3d01e634ca0d8c0490e3d069613782751275012625b80b1007200540d2829d00920c2c39040498dee1a2400a87070e2e1c143908383151247d407582e30d6e0034053993b002e012433d8d54834b02c418681a4816300e405841a58e3a18f42ff85b511ca5fa438280150072152438387090ab20a7402d8077301e178c04088b7285e31cca29847b08aa332a0cfc6f90a7216aa0cdc4af19f906663828b0882df1a1c79480270919056e38286490ba5055e38285d30c7a0992099c01501b6034466c80711ac904164be808c81e733fc3c48d388027005471c8e3b1bca004c70140d1802a036c0688d3c8163005414b40899bf634947358e831bae036c17881cb00de049c3a385310a521eac74c8e8b11be21ac714403d8266346401e8d0c80731bdc67b803900a2055c140868d0042112ca1787090e0e1c1445b80a708f625e2039c28119ed00e667b86f700e6591467b807302de1c143848281007201dc05381732ad604bc0818088807333dc382870705021c24058807302de00e411b80150e2a1bec38b934302b6101c0538e0d02e614ecab581a1025e040c08282bf091234146c58d93136a03ca058ccf700e600e411b86f70e0a02c468d82810d1a0664687416f8e0e1c140b7891c816302c473882370dee1c14140868d1c1606660ad814d8cfe029a058c2370e2a1c1c382870901624d0c0b78281123a056c05381732ad6068408282bf029a122409741739ade19fc6b0415b8e121c1c38288b7123a4a020a6c407002a1bec38b8705014e383429d89b501e638ec33f8e0281e71c1c38280db279e1d1c3d5831f0d262f1a058c1370e0a1c2403b8081029a05440588089025d02c66ac8265073a3172044c0770e2a1c1c37b86fb0e0a0a04ab581a10d1a0e5c0828489014e383429d830f08060332039c03901e633dc00a87070e0a1c2425b8d251c8e39dc06d8033279e1d043a3874d0f5601cc6bb82812ad606840978e1302060afc0c382ef1b3a0c5c04484071a9e0eac00f83771032375a039c7070e0a121c48e403981e633dc2da84c90a6e05c40398d19311e005468887150e0e1bec38b87050e120a04ab581a1025e343c0818105057e061c1778d050912054c68481ad19fe0b9c01c8fd91206101c1cb83aa80e705c424780150e0e055405882812ad6068408182bf1b1636141778072816305c40ae815b02aa35b46ab8d59050203d42ab8d6102e61c1c37d87170e0a121c0bf942f014e159433e8c731afa11540588175877e2f1a0b9c487130505c63838705090e231a039c1710f4e1d0c03993cf02aa364a0b8c0db0df61c1418b8319080e1b8c1d58077072e02040aa815d1b422e4c6bf416f8dee5912079c05501f205bc29b8055094e129469285a300aa33dc38a87070e2e1c1438489eb0ba61924079956b034204bc03e8105091215f20b7c0550e0e1c1468c84af1cee168c6c989eb0ba605443248dc882db1c1c21c850308dd058601693d082af1c1c25893148293019c07c4141894e39da099c033006237ba07cc0f90282346a07cc493093e346207bc4a709423482065c23b13e5005600a80cb06720c9c1b940f381e6129c07c40f3913e34640ab8d6c81df1c5438387170e0a1c240978222819700549e1813306ce005433c86f701ee032c1a080ef01d203cc24394d5050a09fc72b8d151a82379c72980371e6903ce099801506ce032c1a080ef01ee03cc02a93431cae12b468a40cb8dee032a07bc3670dee03dc53c96ed068104ce07980150e2a1c1c38b87050e1205240b081dd03c6079c0f58265090e0eac36b8dc31b1e193c12997c502963c2409941619bbe28aa0a4c321065e1e3a079c0f3002a1bec13c81a481e7005437b80f30197032c4d740f381e6005413c86c916f103ce00a86f7029203cc13c80cd09161a320a4c077002a09e4c0787150dee1c1404081490ba6058449b864f0b3e1a320b0c055002a1c1c37b870508ce0d1c7288dc905221a3468c85a3104612b40a88d9882931c540a4864d119a194a0a4c055002a1c1c37b87170e0a1b5c2aa82670522375c346865f051a208c4fc8f1e828f03cc10a41398e2a607c3ed4133825e04f200ac01506221c5438386fb0e2e1c143848021014e04cc39688b7064e0cb448e993b028e0d7c3d988010f3e0b24167829f010a04e43498b3508960b5422091f117a504e601081390265051e00a87090e0e1c1445b802102660cb4c9d823b02730ce438387050542337a099c0150e2a1c1c38281cd0e0a008405380150e0e1c2445b942f0e0a04e43498cd50266307209cc7050e0e332c60881338172020200ac015052233da00ac7050042029c099833b067a020400a82370532161c9a1401586621bec00a9343051634346f0867f0cfa37cc6ff854516f2051c6c0839702a207746dc40158e2a1c1c38b8709053234547038ab90cfe51c47298015312e04f2099c28506760a1c17f87150e0e1c5c38287091a2a04cc13e8019004604c409e855d0272363c0a6813f8042020209cc7150e2e05247928c510192252a099c33d0b0d) (ReplayFast.packedGroup 6 0xbcc33c803d007201242478e57013e397c40987c70d0e1f5c3a48e531e2a001c40b404b8cf200f401c8049091e1c1413982790e121b7400a97ab0e0e012c0288089053a027c40487c70f4e1d2418c8f1521360afc0178064813f123c33c80968113123c00a97ab0e0a022404bc6a911261a9a044c8090f4e0c7420383aa80a337dc1408e56809700c4bb497b30e8e08ec49340498e0e015407b849f095a39fc73a93150d0e119cc1c80511d2613bc6a580491bed00f601c87071a421b9c01e805501ee125c68c8d1b08ce60e498a868709de33fc0288d291a1a012617992a8807b19e401e80211a4a123c01c8d210dce005438387170e0a1c243548ce110261f5c68a82811a1a0734b4e84b305d6346c4ff97c71a3d00f655b80398092027c02584c9090e00e400a809f0092012c01e8d251a22073414b848f0e0e1c140108ce10dc634a41868097103e05fa01ec049013e012c00a87070e0a00f472394c1185205fa01ec039002a0a5c04f804b00921324243809f091e00e4025803d0e0e1c1438488b70042022437182f319c25ecc11d8cf08113008438287070112012404f804b099200e437c80b101e60c148fa83a702fd03ce382870719c2005437b87170e120b8c585969d002e37bc6ff82d5239e141c35d40b180721c1406580b119e1032e34988ba816300e400a87050e0e0a74044809f091e012c01e80db00de1cfc9608049099214dc37d871728be02c418291f500ee0e0c1c38bc702fe05c41e0857302aa057461a8d7e8163027c24787070df61c5c3828e2d012e008438e81748113027c2478039009600f406d806f0e8e1ffc3d580491bf639dc33580891d1602c407981050dc63a6443580ca820b1c1c3828ce105da01dc8fa8e2881e7123c33c978b0d4e1b8c74c4089807201246fd804b1cee19ac04f848f007a036c03787410f0e132429b80152a5610cc6a7845701d613bc2bf8089052e0c14065c7891c51022609c80cc8097027c24780490072005425880b102b2012c6fd8d251c8e3a0c01897690e7e1f5c0798e8b086a49ec065945d0cf2239474c871d011103ce00a8e471bf61c1c38b843913fe140c4fb81412a0a0bac6a780a981520662065c09f091e01240258d25002a391c01c8dfb00625da439f87d709623a0c058843524f6517433c80971d31012e04f84b1002a03cc02580cb02c2041406c81331b7d058601c809f0962012438380cb2626012c07980db02da00c40b098910e125c420b6c0db09621c246f98161005e5c446ae4161891e4f42082c039013e123c00a81048197012c0798039013e12c4247801509de143c06880cb020b38ec9aa8de4819703440658df302c234ca065c0312ed21cfc3a087d30e9a02340dd8d46809703cc04f848f0072005402584ef0a06143c6fa8e3f020a3522025c0f30072027c25880b102b2123c02480150e0e032c07589fb13fe012c0c38e7d1bea38fc23780312ed210bc39f87450fae1e14a2e8e8d0a7615fc066862311d207147db8dd081971c1c98980f30072027c25880b102b2123c00a87170e0a1c24175816d312602a40c889f7033e379469e8d65147e01fc0658bca833f00e405480150e2e0bac3828709151e00e4054809f091e0124c4e81998e0e1c143848789058e2f2cc9d95251ac5064600a871705d61c143848df51c7e35246b882c7179505b60688015030e05046fa8e3f1a924aec968931682831c543838717087205b4a82819081e700e404f84b10162056438a87070e2e03cc68f843913fe140c0b6950502820646b10895f0385056637b830d0d120692079c0f3002a344404f80490962067c38a815901d627ec997857f019a061c15f862311d2342432681ff03d6345a0acc0f3013e12c468d80391a1a0054688848f19fe05040c3874f262d050668680151a2233fc163871705d61c1c98987050e12624c0548bcb1a0103ce04f84b11a3610d429480391a1a005468884ef0a1e0bd467f409f8e0e1c143968039002a0a5c1398279053a01540248709268603cc2bc84671e4614dc343857d033202a40ac812f013d03ce01c80150e0a1c1c14b872d04f201544f580490df203cc34380f915f64e22079c7070e0a1cb402a80490072005437b87170d120644c0a80f30b7e0bac69298390281064637b85c9001a349435a8503028103ce02a8049007200543838705302a109c2df8dfb1a4a391c16381410a1e353a024c039002a012402a829701e6064407c4199802a1c1c37b870501d64cd45de86b7002e003421341918e0e1c140cc872c81e700e400a87050e0e012414b872d04f20a740ad805b0e0e01240ad8039002a1c1414e82970e5a09e4079819083331a1c2414191802a1c5c38384670a1e0bac28187050e5a09dc13c87150dee1c242e9815731ce4d0c2ad856d126e1a1c62489410d6a0564947800d07e20662079c055002a1c1c2d180f900b62bec96140498072005438b84b7016201240d8853b061a03cc0c882ea83a319ac6dc41cd9a1a19ac68c40f3891e12dc05880490362025c186853b007212f400a87150e0e1c5c382870901e61cbca9281cd0a36074497f8279053a099402d92d90c5605640548a8f1aba35946ac82c7145d074605880f31dee123c02481b1012e0c3401c80150c92230c154829d04f24d0a0e6c4b7032303ac06686f92d9a005438b8705053a)))) (q (q (ReplayFast.packedGroup 6 0x1cd418482b703b22a04369872c8057005438b82eb0e0e1c146ae8d651ada34ac33582c7160500460008601000207b403380150e0e1bdc38284c309761bd421d891d02c6231a007ccf70002005437d871d2ffa016a004c4bf24c2106a003c709025d00160008707309100060078005000e000400a86f5304a14e400486ee801f000400280150dea15d4953400d802a1bba004c30f0e6d00160028055095e33aa002c0051a4a003402a80f9000a1c1c2338d25001a346c02e80151a22001c00086e10dea1bbc281856f1a3e23442948d170012056c6844005800e00543838005035e00347238e7708ce60e421b85a909de353c81c95b91b3a35dc0158dfa801b167c0034005800e1c140068e83000a18f42e9400d893e0152003c007001e01540cd800f0e0e00343828005000200b4233400d801e01540038001000a00342538705002200b62b585d280231c142e98011005a14cc2958e7b1ce611c435f958c805b056c6e480110b46364c0a885630aee005471c805500ae1b8438a87070e0a1be40168e7b0012398c18780cd03c617a404086a3143d00b600a86bd0ddd00460a48054801b003c02a8007000a000438387050022367c0168e970b46174c0068e84805b003c02a84af000d004600a8e4b00aa1c1c257849f094e3a5c7428e7902b660e421b84671bb6354cadc84ef02a20042007c007000a000437080150aea00b425b84bd0dde003c7258e7901b64f3c3a387ab04ca005472593291cda0bc441b831d1bb6101cae4400f802a1bbc25e84b70b6a159c2b88575091e1b8413281372652003c71c8e3b1c6a00cc218852f03ae11d43ec87e10ee21d2403780d901a236fcbbb8cd9030e06746b280ff1b55003e007852f005e398c9b892fb279d00be29780db03ae0bc40bb400f81b6015c7388e65279e075c178874325ca003c086402d8df216b40008015000a1bbc2ba806280570b1c30740118a2a37f2006c4950ad6119c73c40078df2001c2d68007000a000400a87070e0a099429b84b700aa00442b584671a320d1c03b86ef02de191cc46800c802312dc38285d2800f349c00a8d11000a000438280071a4a168c68d805d0a5e00442e9848f0aea158425e86ef1a324dc499487e11a2e0bc40eb810f01be3424ae481db12ce4244540830d001a0534687401180021c1c2b8856b00aa119c07c4007802a344400087170e0a1c240388d0102065964a388cff05d6343416389bd0c8215c402a40058002005437a40018072000401e86e719f5000600a80070536000438287090dba005401c8ceb2f56012401e80070e0e1c5c00282ef0022101c1ce8429063a0e7c1ef87a70e864aec037802f00660d743d687b906fa4b8c6dc8d591b9255dc09781a10f2a6252008c03d0072001c0248ceb00020014177870526860ddc008802d005601dc60e402d8e2a1c1c38b87091b7201dcc0b8d592aee068415f807d25ca62546e4402b80aa00843828715010207e4b4d8cd4800b0054bd58e0f1b76001403787470e921eac3f888370f26382470a871d1c2e0bcc2938c971f7a07c409340058e0e1c24015802f006600b40188d611c1634dc6f08131025e04ac0d08f092625000600a803919d65eac024803d000e1c1c382870900ca0144203839d08320e7c00082bf000a3824178831d0f4e1d0c84d806f005e01ca002c7070e120bbc18e87a70e864afc95d909b00de001401780891aba35ac55c8379264a355a000c0152f56015c18f87a70f461d0c95f909b00de0014017807305de00040448d731ad60de40b58d571af616a40b940898e1204bc99181ad1a5a572c6a140738e1234dc00f8d6080a30054003829700ca001c383805100e60afc9a181a100ee605c6b0407380ca001c0288039002a33acbd580490e124d0c03b98171ac204bc0c381ad1a6e00b49c0909a80a3019400a803919d65eac024803d05de01cc18c87a70e864afc028826880e701943848707057e2ae4010956b302e33b2032c015000e0a6a028c3772685012e568975c809333ac01c84ad19f500f600a8cf4800f001c01c80150e0e1c14384804b1c8622dc010806500a200f411d82c119c2389418a91f5073a304201ec015007200f4bd580070e0e1c14025872d091e019402892bb0e8e1eac1408e430e2e1c2402482eb05c647d491885e31cd235cc3d2812f035a374a032c0391cae012e0038073009633c400a80210e0a1c1c38488b7047633843738cf4809733dc0398015000e1c5c032839d23ea012a032ccf700e6005401e80070e0e1c5c382870900ca47d49188387004201242f188c705d602343738089183a35746f58409320206b46dc408d802a35946c59901035a05446df4089806212b437397b305e233e2032c073002a001c38b804b85c601263838705004264ea01ec03d0502345201ec00700421c1438380151a2200e469086e719c2266c38488b701c61c5c14e8d0d039a5a7411d82eb05c627fc8fa8d1f24620e1c2908d171a0a0bc40e9810a800f005467a8679007200f400386e30dce3a4c3438e57007239fc24f8055098e0054bd587070e2e0a04028803125764f543a08e890e9a150421c89ff1a960bac046931709de061ca8280a92bcd001e01e867900720124247804b05e601941408097002a5eac33c88130f8e1f5c3a4806f2576001c0288dff102e1a1c6f940658096) (q (ReplayFast.packedGroup 6 0x123c1948c89004a1da40af813702c6019c09784532016227c9909868800b002c551801d0b92293c00294ab1519002ea3d8007803a002c0038075001e041c5a7400f801e002c0038075020e00d454d8ca9143e17145d294b2801f000c003800b00ea00360838bf6800f001c0108cae800f002c00380c508b5001e0108cb7003a2d5c55180071911002e0058bb90016000c5c3801d001a002c588400d801a002c52f81f7009a00d42a886a517765dbc31a88030f5e0d6411b94b300250036096800b80060074005800d17ea106c656804d1952034c50e94b316e21ebc18a87c915de10341e698b307be2f3c5cd400d8016003400e800f11aa00745aa8003164200d40268551169e49cc52b85b501ce2b12007c00b001a000c01a804d016a02f44f381f7001e1ebc1ac82370027287ca008a20801f1f24401840d07be00d405a87230aa2534a006c45b001600340108cc2801b000c006802117fd003601a800f001a00843508cb6801f00743528b56801b0084006808f0f91003665781f714ae36c457c400b80160084551400b953e2a8401a804d1536594434d8a9c800753840278002800b046408e8a8c8007000c4248bba8007000c02794e1000a00ec65b4005803a5384027808116ae2a8c0028c67000600d405e81b5195d0016a70804f000a2be4a70804f191200d4a70804f154600745ab8003023e3cdca6e87e8800b5384027801d000608bc63380350a9a513c042808109aa1ecc3f58501089e3222001d4e10006001466181791969001e01a81a30149001602794e119821a045dd4003a9c2013c66194e1018a3302000c6f90e0a000400180070b6a001400684b916fa002a006c00500061bdcb178003002a1bcc00387070e0a05fc00287151579002e2d7807102d235f46b789830025001600680050006000438386f70e0a1cb4144868a800b015400380050936394a002c055000e00142528e50800f000c00a86ef000e000c00087070dee1c14005800f02d2396c6bb82890d162472007c001002e0a3c00740178006000425d8b7d0e2a1c1c38b8705123a05a409e400f8006000425d8b7d0982130c00a87070e0a247414481691c1a08046ae93091ad9002e001870500164b7c2e9400b8006000438386f70e0a003a003c00300021c1c37b87050016001c006800f8e5a1a2c1448e5a801b000c006400780060054377800b0df216bc003800b002e375c0ef800101da1c140338707096a150c25c80cd003624744638e5b02c60a3c3b694b5001d006e00186f72e99005e001800b1d32005472386e3091e367402c82f30002072400b84b5097239dc747852702ce13dc0c48d4e802f000c74c87051d062df433d80118042029a005c011002e172c00540138cf6029a005c01100062df40008007002a1bbc00d80170982002c0f687050002019c3838709123a50bc45b88c7003e058a005c48f00062df400a86ef00021c5438387170e0a1c2448e800b002639d46b68e391b26372473886e50a4604bc1798059039206240df400b8006000400a8e4d1d26368472f8ddd1d0e038c29181c90512002c70b4013800200540118e3105120a3c00940238e0a1c1c463891d05e61b8c01580df0046365433d818303de333a015c0011ba637346e18523086219ec14781d11291008e02c86e305e6000438a87170e12037c0e481831cfe35bc293818910ee04ba00bc00316fa00543778016803703c431e939c8023167c003c00300021bdc00380110c16130c0ab82890d160382008c003002a1bbc00380010e2a1c1c38b87051cb6363c261957b02b6094c09e814b1b85001e003860b0006000438a86f70e0a0044132801b0d16122c2e9864f04f209dc14488e901dd006e00180150de6005e38387050e59004600180150002123c26084bb1ce238ec7438d951d0a39fc00d86e305e601640ea80e3022e13dc0c48d46800f11cc1324003800233dc14780070002004400a84c30dea000c383870519ee1bdc26084bb08762472008c02119ee000400b802305120042011c0710005005e00180070042000425c84b500e2003e00a86f50e0e1c1472380171bf5000e003802119ee000400a87070e0a000c144800f1c8e37ec00884b9096a1bd400bce8f1cee1b9c3358ce08023384c37b87051d061a340a6400f8dee008467b80030002001c26184c1097610ec00b839b0e1205a438280810e0e50bc45b8265001e004400fc0250ed1005e0008cf70512001c01086f70e0a35dc26184bb098210ec0b980a68007007c015800700021c5438b870900f233dc14497bb0206008c09781bf2aee010400a82eb0b6a1bec3828459303e23440018397002e4d0c5c889bc8057005438b801f05d6001c0108cf700021c1c37b8705005626f4144933b29aa64ea00fc705004202042da87150e0e00b4017801f1aba19ac82a853c803f000401f85b50e1255dc00f97bb02d2008c0078458805f00043848d6d003e05a46e481531b2500b60008cf7051216d40038021002a1c5438386f70e0a1c2490a84b50dea1a340bf80a70ca6007c0b9402b802a35746b282c71a55001e0168055004233dc00080150e2a1c1c38b87050e120a3ca8d884b05d660fc0038a8f1aba35941638289005602ac213402d804233dc00080150e2a1c1c38b87050e1203b4147923f00f6546c00c804505d600ac31f983f002e) (ReplayFast.packedGroup 6 0xac82480450fba031c05f8000809702b4558400180ea1c4400e93c30006000414b8ab927a6012a000c48d08e2110c0004033830247dc088803280d300ac619904901e223fcb09871e80af06f4282964880a7418c83285290e51013e78184931e0901264d686970275006e00d8002807327b44184033a4d20052016c01d28e2015c09880c9052d006e029870f278601a400d802d003a60cc024842c805b0074027882c8037014c00d93c314ea1c4200dc0330be600b401c8053323a007458093390ace1c4436780fd0036441c1ee82850c3226cc336402d814200cc02985f326d6007401682bc814302f405040c9803224ea05ec70f00a50286ac7802b007264749e180c72c2a04d457180eb01425c8443d40498092546201cc0690b0a00e2034d87500a70114b3980d080874f0c8fa97710cca24ea01dd3c30bb24992015d47b0ea6011200bc245002e0fec15a8044802f0f4c00b803b0005005e02983d3066a044c203813f0ba6155405e8187005a005c0698467008600ac0db81ab2a36433a021c335230e010c06a8055080e0afc81a8f9d051e0a04790914f00d228e205ec053008604fc06a85550ba601541e98335022602f409780170192402c2338513029e10dc2869035051e164a064c00b01a5014e022805301c60a9c0a180c9049a0cd407280e70212107c5d0939123ea632c14b84b9098616c2073d8cb01ce62f4072903501c6011412683d3002e0cd42888757073a51fa073c045049a014c07182a70286032420f91f501ca40d41e98017066a632c2888f8681cb011408d8b7a81c7014c1e98335267200f446c4053866a6062010c02100a50036010800c8147008405140e18042063203fc02100fd037e010858281bb008413040db8042292206cc0212549034e010834681a300845dd40c5804233a2061c021219902f6010983e8177008487c40b980422e3205ac021183902c60108b3e815f00845f240ab804231fa054c0211515029e0108aac814b0084560409f8042292a04dc021165102660108b1a812f0084576409580422c2a047c02115f902360108ad68113008466a408580422e8a040c02115a501f60108bd280f7008453b40798042299a03bc021159501ce0108a5880e300846534045804201cc60d807717a20374010807318362f441f6966100e2044cc59804480ef008403b4071804201dc010805300e202b201fc3fb0e460fe43df834b079a547c0d9801f1dfe039401f818080e700840398cd300ef030c660407380e2101c311809a80e300845e880212cdd01be30b800280d7138c001406782f60f0a017c3cd31720ab40174065b1e6000a01ec03d0005018e2f3800280bb17d4001405b85ce26ac0dc4057809a5eea029c081003a2da402b8ab50232014c60881f3000e5772029cbc700a602045e38c75003a2da41f683c9010610a4188832d1606016c0288ab480b752cc04387b325061e7c0b282cb053e0fb4c2f40599146000a02bc051178d014e1e4803300050146b0f8002800300040d3404f800221ba026c0011781012600098fe808b00045cf404180022c9201fc001141100f6000883c80770004872403980020bea01ac00121d500ce000927680630004bcc402f80021792016c001241100ae00093aa804b0004b6540238002542a00fc00127c1006e000938c802f000438d401580021c0a006d94b0259002e2f98002800f030c001c00d0006002c4f3819300aa00545fa85c5000e065c00e8b21023a50042ca9384801b002c0018bfa800f000c005800d000d002ea708006800700740c980550016001c00b8b4f00ea2d5400d80032d2e106c2a884a903f2171431a880b0fa236c45628abb1621006e00b800b003a2d3c46a86570ce20074005801b11aa005c5a7800106960d3c1a687010cae19cc53d825132bd006e000801d0016235400b8b4f0cae001c3818193000650b44128b10802f041c00340138d360152007c5c500a9002e0008007020e004c001800f00162bc41b480d7017232a2005c00f0026001c005840700065a5c05796c315de02e4572400f800e0afc0018765001d004e0038003002e26ec0838a1f00ea02d45108013046e4e14035829f0496578c0e04017880e001c0018107143e133cb6180ae801f00d400784bf143a16fc0c2400f806a123c00384070176000c00b8a1f00ea02d418a85510e22092c28488250cae15e40074017806a101c43880b91076035c3d78359046e50040574015a8f6001a005d3d3000f001c0298002800f001c0018cc1012a2eea003c035002e00745ab800b196e2be411d83590f661fac00a8caf000e319c228854b0d2e13e4053885d1981005e0058cb70076330a00acbbb000600048b2400b8016000c5dd8edd1981002e5dd800b000e000c01a848f002a0fb404180170036187c284401b800617e4ba28098802f15e4be28098802b330457c800b19862ffc18a800718ce00d42a6848f0006048c32b8caf0af258a4007c9151c89002e00080031776031419940078002000ca858bba8007000c010800701021734001802124e60202002c45300a9000e01a800b003a000c0108b568007001453180030896001400e89250016123c19490b71911000e002800b000e000c0108bff191207cc01287c9001e32dc1018cc31b622be49298cc0801f0014005800300422ffc0f9801d124a))) (q (ReplayFast.packedGroup 6 0x5eea009c0210e02167c009803b002f00842cf908b002d00c601084852116166c2cf8c9d0062004c01d8017887e11c400b98a280271c8c00883b9025200aa001c013124600bc0018032805300d4014404395a200a201fc289005100f6148802880730a3c0144017afe6167cbf64011802e00a2006c011001900de00883c6800701d400140358022071a011c0110046000a019c011135900be0088766805700449a040298e22000a010d2730005007e008819680371c3c0014019806e0b1c3c692bf0e621e9c11f8a0b2545003e54b800f0032006c06b80110006065c00384bf24e61c3c2da80490c6e0c544dc96c3142d006e00780d7001e00640038011000612fc0cb81f30dc20074939870f0b6a012431b805f28120c541ef88030f5e52cc5618b0f04a2487cab386ff008d00660088003032e006400d94b30f5e51ec93984bf0b6a20ea00dc003143201d4509401980061d8403a801d1695003e00784bf000600442e6802b3235005e1d08002801f000c007870f1415003e00e80110006065c0008b4b0e1e3e4450c835b001e2e9200ac02700290046a708002801b065c09288968007007c001800d0172001c096801d0132000403e80110102005c0fc813e801b00f4000800300fa0214003812d0a9e00440408045003a003449f86332b6e028c6fc400d8006004403c803f008a01b40038d31001a04fa00bc0451b621f243d78359046e08eca0080208007000c008c0452d860084008800100fa0314bfb80ca802300840038001003a014400c83cd04b20ab403080cb006a030c05a88d9328a073c40682ad2e4a1cac048806b123d000e0288001000600a406c8071012a029402680b506b61ed43be8007011202cc055800b002d000e00d8029009a001c008809f01b6023c04681f724da059400140118022007e037806500890046014804d000e006c00f80a70152153c370806f0006011401797ed00221a4c0108957008615e4060401f800e005e070811f06ae3b24013806f0006018c02281650072264c0438016803700a402686e10036002c00f80448037001c00d809f01b6023c1ad81f70f5e1f2420683df0065006e370806f00160114391801b07be57540104029803a00a4026c06f28f900a604d806f005100ce0378722803f02bc00e801b0042007c046823b00ba02ecad98196803f02d400d802101720964065401b80aa00ac00e805d00661b7420d801f009a18cc03b807f00360c5469f404d803a0132019c05d003a00ac019804f0c66195c0c5805300ae1c8c1ef805b062a023cc40809680b702dc9ae405780ba00ac856404f814e02a4052809f0a9e0c54037871f0e461af41ef84f08067195c019985509c262e4035875c8067017401586570e3201e4096803303ee009c037871f0e4600ec1ef86b12156013a02ac01d0cae01740c5807b017602bc05c8a570c6661b404640538156029406c986d012900cec4480330e4631bc00a404fb1560ba4171832f27b1007e20d801f0db9010e02180e115b100fe0408087010900d61888331065a0372014c007009a01cc20d81f70132014c014804e805b009c0314029880e01dc00588d5000200fc01c86dd005e00d403183150dfa00b435d86b506120acc1ba84210052024c28c404f80e6106c0fb804d00ee02c40ca877d0f9e000402740538836101c026807702ca235400086dd062a00fc058807f0a9e006c722893f1a7d00fe0058039007d013e6d886dc809b006404c4003804e01bc001404b89420152024c55100a9010e2db8054800717a4001403f8bd6000a01dc5ef000500e626e8002806b05ec00140338bb6000a017c17d000500b62c58002805717c400140278b0a000a011d47b1071006600086dd14aa0064001401f8a9e02c200dc00106ce0074039807f013607dc61b81472ca63dba00cc3cd055a00640e798cd01d2006c317837507fa186c066401b87fe019a00cc019317200bc27185c680330ab437f8663248a05f41214017816202bc06f835b00021ebcb3280aa8003000400d93d3100a0112000c0170002563a00bc00127f61bd400b82910031005e00081210dea23cc00b800127f649cc02240198e22011200bc00127f6011400093fb0056005c28493c300321c3c02a99330071006600086f5067a0484b47848500321c8c1ff93988033167c242401780021bd4b4793fb1daa51f419f811480034f0c0158001002e006404e83fb06962014ac9989f0a120fe49fb80328033005c00093c3005647d402185092d1e24ec00c802706a2063c00f83ff0202627a00fd3c3127606a4090803b00560514619904912ce03c402a816f08d601245824017802e022c1e68001278620140d4803f0dd647d410c82e2802f022c00f8001278600ac00e8023036617d445f812103524a540a290490c4a259c07882812f624a143888035026204fc2e986cc80034a54b47802b003a41246198069100a000415f81b3003e015c3ee96d5019e03d407580f109ea005c02293c3005649cc38887230b3e00b402580830bae00ca016d2730e46167c02a86e11e922c1478b85a1005a223402782f912de014a016c1cb0455005e00f802b2daa03ac27a9861079a118c07880f503664f0c1fd801728ae0edc38880fb0106012c02d804d0059020e02a818708ce237402692e880d30fb4041953907960caa000c0691866) (q (ReplayFast.packedGroup 3 0x1bc013803b002e16ca001c0070006650c2bc801100de002c02c8723005600b41d880408007007400380210b6a01bc39183df0062546c0118013002a06e40068003083600246ba804b216d000e00e8007004216d4037872307be00c4a8d8023002600540dc800d007e00e401e800f1aea2aac01b805f000a45348c28f9b226208740018a0105de0062002c0050cee00ca007c021000e00c4a8d8023002601bc00a81b9003a01240178f9100963f42006c01f097e0034007804900bd005600e97bb004a3274a394013802600840088f25002a1bf464e806f0b65004e01087010dfe004c0378723005216ca012c01d004a) (ReplayFast.packedGroup 0 0x400d80110006004c02c925d0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35718 : (runProg 6 (evenMask 217) (s35718,get4 s35718 0) p35718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [30] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 54] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h61 h64 h69 h76 h84 h106 h107 h116 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s35718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,Z7138,(R u1 Z3 1)⟩,⟨Z787,(R Z4847 u76 76),Z787,Z787⟩,⟨(R u127 Z1597 127),Z5632,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2426 u43 43) u63 63),(R u61 Z6399 61),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4074,Z7269,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),Z4999,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1794,(R (R Z5761 u45 45) u106 106),Z1794,Z1794⟩,⟨Z2632,(R u61 Z6635 61),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z398 1),(R Z4411 u29 29),(R Z7450 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R Z5299 u53 53),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5958,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6825,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z647 u69 69),Z4683,Z7701,(R Z647 u69 69)⟩,⟨Z1370,(R Z5504 u53 53),Z1370,Z1370⟩,⟨Z2081,Z6178,Z2081,Z2081⟩,⟨Z3470,Z6975,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,Z7181,(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4879 u45 45) u53 53) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1646,(R Z5655 u45 45),Z1646,Z1646⟩,⟨(R u127 (R u107 Z2446 107) 127),(R u61 Z6459 61),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨Z293,Z4211,Z7302,Z293⟩,⟨(R Z1044 u29 29),(R Z5033 u45 45),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u52 Z1830 52),(R Z5781 u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2678 52),(R Z6721 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z460,(R Z4483 u45 45),Z7508,Z460⟩,⟨(R u84 Z1209 84),(R Z5344 u45 45),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1981 7),Z6010,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z6859,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z682,(R (R Z4737 u29 29) u76 76),(R Z7748 u28 28),Z682⟩,⟨(R u84 Z1429 84),(R Z5539 u29 29),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2222 107),Z6230,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3533,Z7017,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3974 u76 76),Z7209,(R u65 Z63 65)⟩,⟨(R Z888 u20 20),(R (R Z4899 u53 53) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1700 65),Z5688,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,(R u61 Z6511 61),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z327 71),Z4271,Z7346,(R u71 Z327 71)⟩,⟨Z1077,Z5054,Z1077,Z1077⟩,⟨Z1859,(R (R Z5833 u45 45) u53 53),Z1859,Z1859⟩,⟨(R u127 Z2853 127),Z6751,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4566 u106 106),Z7563,(R Z519 u43 43)⟩,⟨Z1232,(R (R Z5374 u45 45) u106 106),Z1232,Z1232⟩,⟨(R u71 Z2019 71),(R Z6062 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3352,Z6903,Z3352,Z3352⟩⟩,⟨⟨Z703,(R Z4782 u76 76),Z7793,Z703⟩,⟨(R Z1496 u125 125),(R Z5572 u29 29),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2258,(R u61 Z6307 61),Z2258,Z2258⟩,⟨Z3606,Z7060,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4022 u76 76),Z7240,(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R Z4973 u29 29),Z915,Z915⟩,⟨Z1751,(R Z5715 u106 106),Z1751,Z1751⟩,⟨(R u121 Z2548 121),(R u61 (R Z6567 u28 28) 61),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4330 u106 106),(R Z7401 u28 28),(R u7 Z343 7)⟩,⟨Z1119,Z5256,Z1119,Z1119⟩,⟨Z1911,Z5860,Z1911,Z1911⟩,⟨Z2878,Z6786,Z2878,Z2878⟩⟩,⟨⟨(R Z571 u28 28),(R Z4643 u45 45),(R Z7643 u28 28),(R Z571 u28 28)⟩,⟨Z1315,Z5401,Z1315,Z1315⟩,⟨Z2062,Z6118,Z2062,Z2062⟩,⟨Z3424,Z6927,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4823 u29 29) u76 76),Z7827,(R u71 Z742 71)⟩,⟨(R Z1574 u29 29),Z5602,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2334,Z6350,Z2334,Z2334⟩,⟨Z3651,(R Z7097 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7147,(R u1 Z12 1)⟩,⟨Z799,(R (R Z4855 u53 53) u76 76),Z799,Z799⟩,⟨Z1614,Z5636,Z1614,Z1614⟩,⟨Z2431,Z6414,Z2431,Z2431⟩⟩,⟨⟨Z268,Z4095,Z7275,Z268⟩,⟨(R u84 Z1004 84),Z5009,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u107 Z1805 107),(R (R Z5766 u45 45) u106 106),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2660 u116 116) u123 123),Z6654,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4430 u106 106),Z7465,(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),(R Z5308 u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1955,Z5970,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z653,(R Z4695 u53 53),Z7712,Z653⟩,⟨Z1379,(R Z5515 u29 29),Z1379,Z1379⟩,⟨(R u121 (R u107 Z2125 107) 121),(R u61 Z6187 61),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3495,Z6985,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3858,Z7190,(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z847 65),(R Z4884 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1656 u128 128),(R Z5666 u106 106),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2463,Z6478,Z2463,Z2463⟩⟩,⟨⟨(R Z297 u69 69),Z4227,Z7314,(R Z297 u69 69)⟩,⟨Z1054,(R Z5038 u53 53),Z1054,Z1054⟩,⟨(R u52 Z1835 52),(R Z5817 u45 45),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6732,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z483,(R Z4498 u53 53),(R Z7524 u28 28),Z483⟩,⟨(R u84 Z1215 84),Z5350,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1990 7),Z6026,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3318,Z6864,Z3318,Z3318⟩⟩,⟨⟨Z686,(R (R Z4743 u45 45) u76 76),(R Z7753 u28 28),Z686⟩,⟨(R u84 Z1438 84),(R (R Z5545 u29 29) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2233 107),(R u61 Z6247 61),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3548,Z7027,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3986 u76 76),(R Z7217 u28 28),(R u65 Z67 65)⟩,⟨Z897,Z4934,Z897,Z897⟩,⟨Z1706,(R Z5694 u53 53),Z1706,Z1706⟩,⟨Z2498,(R u61 Z6519 61),Z2498,Z2498⟩⟩,⟨⟨(R u71 Z331 71),(R Z4283 u45 45),(R Z7357 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5205,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1868 u116 116),Z5840,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2857,Z6757,Z2857,Z2857⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4574 u53 53) u106 106),(R Z7588 u28 28),(R Z540 u76 76)⟩,⟨(R u121 Z1271 121),(R (R Z5378 u53 53) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,Z6078,Z2030,Z2030⟩,⟨Z3359,(R Z6907 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R Z4794 u76 76),Z7800,(R u7 Z710 7)⟩,⟨(R u126 Z1530 126),(R (R Z5577 u29 29) u53 53),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2262,Z6318,Z2262,Z2262⟩,⟨Z3615,Z7064,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z156,(R Z4030 u76 76),Z7244,Z156⟩,⟨(R Z938 u20 20),Z4979,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1760 u106 106),Z5733,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,Z6582,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z363 71),Z4358,Z7416,(R u71 Z363 71)⟩,⟨(R Z1127 u118 118),(R (R Z5273 u53 53) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1921 u69 69),(R Z5869 u53 53),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6796 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),Z4655,Z7656,(R Z621 u45 45)⟩,⟨Z1325,Z5406,Z1325,Z1325⟩,⟨Z2069,(R u61 (R Z6131 u28 28) 61),Z2069,Z2069⟩,⟨Z3433,Z6938,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z749 71),(R Z4832 u76 76),Z7834,(R u71 Z749 71)⟩,⟨Z1581,(R Z5610 u106 106),Z1581,Z1581⟩,⟨(R Z2344 u125 125),(R u61 (R Z6363 u28 28) 61),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3674,(R Z7108 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,Z7154,(R u1 Z17 1)⟩,⟨(R Z806 u76 76),(R (R Z4861 u76 76) u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1633,Z5641,Z1633,Z1633⟩,⟨(R u127 Z2435 127),(R u61 Z6431 61),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z285,(R Z4107 u53 53),Z7280,Z285⟩,⟨(R u84 Z1013 84),(R Z5015 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1819,(R Z5771 u106 106),Z1819,Z1819⟩,⟨(R Z2665 u123 123),(R u61 Z6675 61),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z430 65),Z4443,Z7471,(R u65 Z430 65)⟩,⟨Z1182,(R (R Z5332 u29 29) u45 45),Z1182,Z1182⟩,⟨Z1965,Z5986,Z1965,Z1965⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z6843 u28 28),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R Z673 u30 30),Z4702,Z7719,(R Z673 u30 30)⟩,⟨(R Z1390 u123 123),(R (R Z5522 u29 29) u106 106),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6198,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3503,(R Z6996 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,Z7195,(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z4889 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5670 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6494 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4243,Z7332,(R u7 Z308 7)⟩,⟨Z1064,(R Z5043 u53 53),Z1064,Z1064⟩,⟨Z1845,(R Z5823 u45 45),Z1845,Z1845⟩,⟨Z2761,Z6739,Z2761,Z2761⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4531,Z7541,(R (R Z490 u76 76) u106 106)⟩,⟨(R u84 Z1221 84),Z5357,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1996 7),(R u61 Z6043 61),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,Z6874,Z3323,Z3323⟩⟩,⟨⟨Z692,(R (R Z4747 u53 53) u76 76),(R Z7765 u28 28),Z692⟩,⟨Z1476,(R (R Z5559 u29 29) u45 45),Z1476,Z1476⟩,⟨(R (R u107 Z2240 107) u123 123),Z6266,(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3566,Z7041,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u76 76),Z7226,(R u65 Z71 65)⟩,⟨(R u84 Z903 84),Z4946,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1724,Z5699,Z1724,Z1724⟩,⟨(R Z2505 u128 128),(R Z6538 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4294,Z7377,(R u7 Z335 7)⟩,⟨Z1103,(R Z5229 u29 29),Z1103,Z1103⟩,⟨(R Z1893 u45 45),Z5845,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u127 Z2862 127),Z6767,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z551,(R Z4622 u45 45),Z7613,Z551⟩,⟨(R u121 Z1279 121),(R Z5392 u45 45),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2047,(R u61 Z6087 61),Z2047,Z2047⟩,⟨Z3382,Z6912,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4813 u29 29) u76 76),Z7814,(R u7 Z719 7)⟩,⟨(R u126 Z1539 126),(R (R Z5582 u29 29) u53 53),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2285,Z6326,Z2285,Z2285⟩,⟨Z3619,Z7074,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4042 u76 76),(R Z7252 u28 28),(R Z165 u20 20)⟩,⟨(R u84 Z945 84),Z4986,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1764 u106 106),(R Z5739 u53 53),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6602,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4371 u29 29),Z7427,(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R Z5286 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,(R u61 Z5899 61),Z1925,Z1925⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z6808 u28 28),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z631,Z4667,Z7668,Z631⟩,⟨Z1338,(R Z5412 u53 53),Z1338,Z1338⟩,⟨Z2073,Z6146,Z2073,Z2073⟩,⟨Z3443,Z6942,Z3443,Z3443⟩⟩,⟨⟨Z768,(R Z4836 u76 76),Z768,Z768⟩,⟨Z1585,(R Z5614 u106 106),Z1585,Z1585⟩,⟨(R u126 Z2377 126),(R u61 Z6371 61),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3696,Z7121,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,Z7159,(R u65 Z22 65)⟩,⟨(R Z810 u76 76),(R (R Z4865 u76 76) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1638,(R Z5647 u53 53),Z1638,Z1638⟩,⟨(R u107 Z2440 107),(R u61 Z6447 61),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z289,Z4191,(R Z7297 u28 28),Z289⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5019 u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1825,(R Z5776 u106 106),Z1825,Z1825⟩,⟨(R u52 Z2671 52),Z6698,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z452,Z4462,Z7485,Z452⟩,⟨(R Z1205 u20 20),(R Z5337 u29 29),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z1974 u118 118),Z5998,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3209 126),Z6849,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4715 u53 53),(R Z7734 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨Z1421,(R (R Z5528 u29 29) u53 53),Z1421,Z1421⟩,⟨(R (R Z2162 u46 46) u58 58),Z6214,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3519,Z7009,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,Z7203,(R u1 Z42 1)⟩,⟨Z873,(R (R Z4894 u53 53) u76 76),Z873,Z873⟩,⟨(R u65 Z1692 65),(R (R Z5683 u45 45) u53 53),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,Z6502,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z319 71),(R Z4259 u29 29),Z7337,(R u71 Z319 71)⟩,⟨(R Z1073 u69 69),Z5048,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1851,(R (R Z5828 u45 45) u53 53),Z1851,Z1851⟩,⟨(R (R Z2769 u118 118) u125 125),Z6743,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z496,Z4547,Z7549,Z496⟩,⟨(R u84 Z1225 84),Z5361,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2012 71),Z6054,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3335,Z6895,Z3335,Z3335⟩⟩,⟨⟨Z699,(R (R Z4774 u76 76) u106 106),Z7778,Z699⟩,⟨Z1485,(R (R Z5563 u29 29) u45 45),Z1485,Z1485⟩,⟨Z2254,Z6294,Z2254,Z2254⟩,⟨Z3572,Z7048,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4010 u76 76) u106 106),Z7231,(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z4950,Z907,Z907⟩,⟨Z1739,Z5705,Z1739,Z1739⟩,⟨(R u121 Z2541 121),(R u61 (R Z6551 u28 28) 61),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4306,Z7385,(R u7 Z339 7)⟩,⟨Z1108,(R Z5248 u106 106),Z1108,Z1108⟩,⟨Z1902,Z5854,Z1902,Z1902⟩,⟨(R u127 Z2866 127),Z6780,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z559,(R Z4631 u45 45),Z7629,Z559⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5397,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2057,Z6110,Z2057,Z2057⟩,⟨Z3388,(R Z6922 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4819 u29 29) u76 76),Z7822,(R u71 Z733 71)⟩,⟨(R u126 Z1545 126),Z5593,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2326,(R u61 Z6335 61),Z2326,Z2326⟩,⟨Z3644,Z7079,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4059,Z7265,(R u84 Z186 84)⟩,⟨(R u84 Z952 84),(R Z4992 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1789 u43 43),Z5744,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,Z6618,Z2613,Z2613⟩⟩,⟨⟨Z386,(R (R Z4391 u29 29) u45 45),(R Z7445 u28 28),Z386⟩,⟨(R u7 Z1146 7),(R Z5290 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R u61 Z5919 61),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6814,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z638,(R Z4678 u53 53),Z7678,Z638⟩,⟨Z1358,Z5431,Z1358,Z1358⟩,⟨Z2077,(R u61 Z6155 61),Z2077,Z2077⟩,⟨Z3454,Z6964,Z3454,Z3454⟩⟩,⟨⟨Z777,(R Z4843 u76 76),Z777,Z777⟩,⟨Z1591,(R Z5627 u45 45),Z1591,Z1591⟩,⟨(R u126 Z2390 126),(R u61 Z6383 61),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3713,(R Z7131 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7141,(R u1 Z5 1)⟩,⟨Z788,(R (R Z4849 u76 76) u106 106),Z788,Z788⟩,⟨(R u127 Z1598 127),Z5633,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2427 u43 43) u45 45) u63 63),Z6406,(R (R (R Z2427 u43 43) u45 45) u63 63),(R (R (R Z2427 u43 43) u45 45) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4082 u106 106),Z7272,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),Z5000,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 Z1796 107),(R (R Z5762 u45 45) u106 106),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2651,Z6638,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z415 65),(R Z4414 u29 29),Z7461,(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z5301,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1951,(R u61 Z5959 61),Z1951,Z1951⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6831,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z649 u69 69),Z4686,Z7705,(R Z649 u69 69)⟩,⟨Z1372,Z5506,Z1372,Z1372⟩,⟨Z2082,(R u61 Z6179 61),Z2082,Z2082⟩,⟨Z3471,Z6976,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7182,(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R (R Z4880 u45 45) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1649,Z5658,Z1649,Z1649⟩,⟨Z2454,Z6466,Z2454,Z2454⟩⟩,⟨⟨(R Z294 u69 69),(R Z4214 u106 106),Z7303,(R Z294 u69 69)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5034 u45 45),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1831,(R (R Z5783 u53 53) u106 106),Z1831,Z1831⟩,⟨(R u52 Z2680 52),Z6724,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z461,Z4486,Z7518,Z461⟩,⟨Z1210,Z5346,Z1210,Z1210⟩,⟨(R u7 Z1984 7),(R u61 Z6011 61),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z6860,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z683,(R Z4738 u76 76),(R Z7749 u28 28),Z683⟩,⟨(R u84 Z1431 84),(R Z5540 u29 29),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2224 107),(R u61 Z6231 61),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3545,Z7018,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3975 u76 76),Z7210,(R u65 Z64 65)⟩,⟨(R u84 Z891 84),(R Z4901 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),(R Z5689 u53 53),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2491,Z6514,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z328 71),(R Z4274 u106 106),Z7347,(R u71 Z328 71)⟩,⟨Z1079,(R Z5198 u106 106),Z1079,Z1079⟩,⟨Z1862,(R Z5835 u45 45),Z1862,Z1862⟩,⟨Z2854,Z6753,Z2854,Z2854⟩⟩,⟨⟨(R u107 Z532 107),(R Z4567 u106 106),Z7571,(R u107 Z532 107)⟩,⟨(R u121 Z1265 121),(R Z5375 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2021 71),Z6066,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3353,Z6904,Z3353,Z3353⟩⟩,⟨⟨Z704,(R Z4787 u76 76),Z7797,Z704⟩,⟨(R Z1497 u125 125),(R (R Z5573 u29 29) u53 53),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2259,(R Z6310 u28 28),Z2259,Z2259⟩,⟨Z3609,Z7061,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4023 u76 76),Z7241,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z4974 u29 29),Z917,Z917⟩,⟨Z1754,(R (R Z5728 u45 45) u53 53),Z1754,Z1754⟩,⟨(R u121 Z2550 121),Z6570,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4342,Z7407,(R u7 Z344 7)⟩,⟨(R Z1124 u118 118),(R Z5264 u53 53),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1914,(R Z5863 u53 53),Z1914,Z1914⟩,⟨(R u52 Z2885 52),Z6788,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z572 u28 28),Z4650,(R Z7645 u28 28),(R Z572 u28 28)⟩,⟨Z1316,Z5403,Z1316,Z1316⟩,⟨Z2064,Z6122,Z2064,Z2064⟩,⟨Z3425,Z6928,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4824 u29 29) u76 76),Z7829,(R u71 Z745 71)⟩,⟨(R (R Z1577 u29 29) u63 63),Z5605,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2336,Z6354,Z2336,Z2336⟩,⟨Z3661,Z7100,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3764,Z7148,(R u1 Z13 1)⟩,⟨Z800,(R Z4856 u76 76),Z800,Z800⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5638,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z6418,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z269,Z4099,Z7277,Z269⟩,⟨(R u84 Z1007 84),Z5010,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 Z1808 107),(R Z5768 u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6658,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4431 u106 106),Z7468,(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5310,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1957,(R u61 Z5971 61),Z1957,Z1957⟩,⟨Z3071,(R Z6840 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z654,Z4697,Z7713,Z654⟩,⟨Z1381,(R (R Z5517 u29 29) u53 53),Z1381,Z1381⟩,⟨(R u121 Z2126 121),Z6190,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3498,Z6988,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z7191,Z35⟩,⟨(R u65 Z849 65),(R (R Z4885 u53 53) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1657 u128 128),(R Z5667 u106 106),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2472,(R u61 Z6479 61),Z2472,Z2472⟩⟩,⟨⟨(R Z298 u69 69),Z4231,Z7320,(R Z298 u69 69)⟩,⟨Z1056,Z5039,Z1056,Z1056⟩,⟨Z1836,(R (R Z5819 u45 45) u53 53),Z1836,Z1836⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6733,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R Z487 u76 76),Z4502,(R Z7527 u28 28),(R Z487 u76 76)⟩,⟨Z1217,(R Z5353 u106 106),Z1217,Z1217⟩,⟨(R u7 Z1992 7),(R u61 Z6031 61),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,Z6865,Z3319,Z3319⟩⟩,⟨⟨Z687,(R Z4744 u76 76),(R Z7755 u28 28),Z687⟩,⟨(R Z1443 u76 76),(R (R Z5546 u29 29) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R u107 Z2236 107) u123 123),Z6250,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3550,Z7033,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u76 76),Z7220,(R u65 Z68 65)⟩,⟨Z899,Z4935,Z899,Z899⟩,⟨Z1712,Z5695,Z1712,Z1712⟩,⟨(R Z2501 u128 128),Z6522,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4286,Z7364,(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5206,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1869 u116 116),Z5841,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2858,Z6759,Z2858,Z2858⟩⟩,⟨⟨Z547,(R Z4578 u106 106),(R Z7590 u28 28),Z547⟩,⟨(R u121 Z1274 121),(R Z5379 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2041,Z6082,Z2041,Z2041⟩,⟨Z3372,Z6909,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4795 u53 53) u76 76),Z7802,(R u7 Z713 7)⟩,⟨(R u126 Z1533 126),(R Z5578 u29 29),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u107 Z2273 107),(R u61 Z6319 61),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3616,Z7068,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4034 u53 53) u76 76),(R Z7249 u28 28),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),(R Z4981 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1761,Z5735,Z1761,Z1761⟩,⟨(R u52 Z2576 52),Z6586,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z364 71),Z4359,Z7418,(R u71 Z364 71)⟩,⟨(R Z1128 u118 118),(R Z5274 u106 106),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1922 u69 69),(R u61 Z5875 61),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2914,Z6799,Z2914,Z2914⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4659 u53 53),Z7660,(R (R Z625 u29 29) u45 45)⟩,⟨Z1328,(R Z5408 u53 53),Z1328,Z1328⟩,⟨Z2070,Z6134,Z2070,Z2070⟩,⟨Z3437,Z6939,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z751 71),(R Z4833 u76 76),Z7837,(R u71 Z751 71)⟩,⟨Z1582,(R Z5611 u106 106),Z1582,Z1582⟩,⟨(R Z2345 u125 125),Z6366,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3675,Z7111,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,Z7155,(R u1 Z18 1)⟩,⟨(R Z807 u76 76),(R (R Z4862 u76 76) u106 106),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1634,(R Z5643 u53 53),Z1634,Z1634⟩,⟨(R u127 Z2437 127),Z6434,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z286,Z4114,Z7283,Z286⟩,⟨(R u84 Z1017 84),(R Z5016 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u52 Z1821 52),(R Z5772 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2667 52),Z6686,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4447,Z7473,(R u65 Z431 65)⟩,⟨Z1184,(R Z5333 u29 29),Z1184,Z1184⟩,⟨Z1968,(R u61 Z5987 61),Z1968,Z1968⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z6844 u28 28),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4703,Z7723,(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1391 u123 123),(R (R Z5524 u29 29) u45 45),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6202,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3505,(R Z6997 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,Z7197,(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R (R Z4890 u53 53) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R Z5680 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2479 u64 64),(R u61 (R Z6495 u28 28) 61),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4246,(R Z7333 u28 28),(R u7 Z315 7)⟩,⟨Z1067,Z5044,Z1067,Z1067⟩,⟨Z1846,(R (R Z5824 u45 45) u53 53),Z1846,Z1846⟩,⟨Z2764,Z6740,Z2764,Z2764⟩⟩,⟨⟨(R Z491 u106 106),Z4535,Z7546,(R Z491 u106 106)⟩,⟨Z1222,Z5358,Z1222,Z1222⟩,⟨(R u7 Z1997 7),Z6046,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,Z6880,Z3326,Z3326⟩⟩,⟨⟨Z693,(R Z4748 u76 76),Z7769,Z693⟩,⟨Z1478,(R (R Z5560 u29 29) u45 45),Z1478,Z1478⟩,⟨(R (R u107 Z2241 107) u123 123),Z6270,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3568,Z7042,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z87,(R Z3999 u76 76),Z7227,Z87⟩,⟨(R u84 Z904 84),Z4947,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,Z5700,Z1726,Z1726⟩,⟨(R Z2506 u128 128),(R Z6542 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4295,Z7378,(R u7 Z336 7)⟩,⟨Z1104,(R Z5233 u29 29),Z1104,Z1104⟩,⟨Z1898,(R Z5848 u53 53),Z1898,Z1898⟩,⟨Z2863,(R Z6769 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z553,(R Z4623 u45 45),Z7614,Z553⟩,⟨(R u121 Z1280 121),(R (R Z5393 u45 45) u53 53),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2053,Z6090,Z2053,Z2053⟩,⟨Z3384,Z6913,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4814 u29 29) u76 76),Z7818,(R u7 Z722 7)⟩,⟨(R u126 Z1541 126),(R Z5584 u29 29),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6330,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3620,Z7075,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4054,(R Z7253 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z947 84),(R Z4987 u53 53),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,Z5740,Z1765,Z1765⟩,⟨(R (R Z2608 u116 116) u118 118),Z6606,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4374 u29 29),Z7430,(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R Z5287 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,(R u61 Z5907 61),Z1928,Z1928⟩,⟨(R (R Z2928 u118 118) u128 128),Z6810,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z632,Z4674,Z7669,Z632⟩,⟨Z1339,(R Z5413 u53 53),Z1339,Z1339⟩,⟨Z2074,Z6150,Z2074,Z2074⟩,⟨Z3445,Z6951,Z3445,Z3445⟩⟩,⟨⟨Z770,(R (R Z4839 u76 76) u106 106),Z770,Z770⟩,⟨(R u127 Z1586 127),(R Z5615 u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2382 126),Z6374,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3708,Z7124,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z7163,(R u65 Z23 65)⟩,⟨Z811,(R (R Z4866 u76 76) u106 106),Z811,Z811⟩,⟨Z1640,(R Z5648 u53 53),Z1640,Z1640⟩,⟨(R u127 Z2441 127),Z6450,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z290,(R Z4199 u29 29),Z7299,Z290⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5030 u45 45),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u52 Z1826 52),(R Z5777 u106 106),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2672 52),Z6713,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z453,Z4463,(R Z7491 u28 28),Z453⟩,⟨Z1206,(R Z5338 u29 29),Z1206,Z1206⟩,⟨(R Z1975 u118 118),Z6002,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6852,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z679,Z4721,(R Z7741 u28 28),Z679⟩,⟨(R u84 Z1422 84),(R Z5529 u29 29),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2217 107),(R u61 Z6215 61),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3528,Z7011,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,Z7204,(R u1 Z44 1)⟩,⟨Z882,(R Z4895 u76 76),Z882,Z882⟩,⟨(R u65 Z1694 65),(R Z5684 u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,Z6506,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z320 71),Z4262,Z7338,(R u71 Z320 71)⟩,⟨(R Z1074 u69 69),Z5049,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1853,(R Z5829 u45 45),Z1853,Z1853⟩,⟨(R (R Z2770 u118 118) u125 125),Z6744,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z499,(R (R Z4558 u45 45) u106 106),Z7551,Z499⟩,⟨(R u84 Z1226 84),(R Z5369 u53 53),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2013 71),(R u61 Z6055 61),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3337,Z6896,Z3337,Z3337⟩⟩,⟨⟨Z700,(R (R Z4776 u45 45) u76 76),Z7781,Z700⟩,⟨Z1487,(R (R Z5564 u29 29) u45 45),Z1487,Z1487⟩,⟨Z2255,Z6298,Z2255,Z2255⟩,⟨Z3574,Z7049,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4011 u76 76) u106 106),Z7232,(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,Z4963,Z908,Z908⟩,⟨Z1741,(R Z5712 u106 106),Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R Z6554 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4307,Z7388,(R u7 Z340 7)⟩,⟨Z1110,(R Z5250 u45 45),Z1110,Z1110⟩,⟨Z1903,Z5855,Z1903,Z1903⟩,⟨(R u127 Z2868 127),(R Z6783 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z561,(R (R Z4635 u45 45) u53 53),(R Z7633 u28 28),Z561⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z5398,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2058,(R u61 Z6111 61),Z2058,Z2058⟩,⟨Z3390,Z6924,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4820 u29 29) u76 76),Z7823,(R u71 Z736 71)⟩,⟨(R u126 Z1546 126),(R Z5594 u53 53),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2328,Z6338,Z2328,Z2328⟩,⟨Z3645,Z7083,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4062,Z7266,(R Z189 u76 76)⟩,⟨Z958,Z4996,Z958,Z958⟩,⟨(R Z1790 u43 43),Z5745,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 Z2619 52),Z6626,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z387,(R Z4399 u29 29),(R Z7446 u28 28),Z387⟩,⟨(R u7 Z1148 7),(R Z5294 u53 53),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1946 u46 46),(R u61 Z5935 61),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2953 121),Z6818,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z641,(R Z4679 u53 53),Z7684,Z641⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5450 u53 53),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2078,Z6158,Z2078,Z2078⟩,⟨Z3455,Z6965,Z3455,Z3455⟩⟩,⟨⟨Z779,(R Z4844 u76 76),Z779,Z779⟩,⟨(R u127 Z1592 127),(R (R Z5628 u45 45) u53 53),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2394 126),Z6386,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3715,(R Z7132 u28 28),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,Z7145,(R u1 Z6 1)⟩,⟨Z794,(R Z4853 u76 76),Z794,Z794⟩,⟨Z1600,(R Z5634 u53 53),Z1600,Z1600⟩,⟨(R u107 Z2428 107),(R u61 Z6407 61),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z247,(R Z4083 u106 106),Z7273,Z247⟩,⟨(R u84 Z1001 84),Z5007,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1797,(R (R (R Z5764 u45 45) u53 53) u106 106),Z1797,Z1797⟩,⟨Z2655,Z6642,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z418 65),(R Z4415 u29 29),Z7463,(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5304,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1952,Z5962,Z1952,Z1952⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6832,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z651 u69 69),Z4687,Z7707,(R Z651 u69 69)⟩,⟨Z1373,(R Z5509 u29 29),Z1373,Z1373⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6182,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3472,Z6978,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,Z7183,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R (R Z4881 u45 45) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1654 u128 128),Z5661,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2459,Z6474,Z2459,Z2459⟩⟩,⟨⟨(R Z295 u69 69),(R Z4215 u106 106),(R Z7310 u28 28),(R Z295 u69 69)⟩,⟨Z1051,Z5036,Z1051,Z1051⟩,⟨(R u52 Z1832 52),(R (R Z5784 u53 53) u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2683 52),Z6727,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z462,Z4490,(R Z7522 u28 28),Z462⟩,⟨Z1212,Z5347,Z1212,Z1212⟩,⟨(R u7 Z1986 7),Z6014,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6862,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z684,(R Z4739 u76 76),(R Z7750 u28 28),Z684⟩,⟨Z1433,(R (R (R Z5543 u29 29) u45 45) u106 106),Z1433,Z1433⟩,⟨(R u107 Z2226 107),(R u61 Z6239 61),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3546,Z7021,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3982 u76 76),Z7211,(R u65 Z65 65)⟩,⟨(R u84 Z892 84),Z4931,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),Z5691,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,(R u61 Z6515 61),Z2493,Z2493⟩⟩,⟨⟨(R u71 Z329 71),(R Z4275 u106 106),(R Z7355 u28 28),(R u71 Z329 71)⟩,⟨Z1082,(R Z5200 u45 45),Z1082,Z1082⟩,⟨(R Z1865 u116 116),Z5838,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2855,(R Z6754 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u107 Z535 107),(R Z4570 u106 106),Z7580,(R u107 Z535 107)⟩,⟨(R u121 Z1268 121),(R Z5376 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2022 71),Z6070,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3355,Z6905,Z3355,Z3355⟩⟩,⟨⟨Z705,(R (R Z4791 u45 45) u76 76),Z7798,Z705⟩,⟨(R Z1498 u125 125),(R Z5574 u29 29),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2260,(R u61 (R Z6311 u28 28) 61),Z2260,Z2260⟩,⟨Z3611,Z7062,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4026 u76 76),Z7242,(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,(R Z4976 u29 29),Z928,Z928⟩,⟨Z1757,(R Z5729 u45 45),Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z6574,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4346,(R Z7413 u28 28),(R u71 Z361 71)⟩,⟨(R Z1125 u118 118),(R (R Z5269 u45 45) u106 106),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1919 u69 69),(R Z5864 u53 53),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2888,Z6789,Z2888,Z2888⟩⟩,⟨⟨Z599,Z4651,(R Z7648 u28 28),Z599⟩,⟨Z1317,(R Z5404 u53 53),Z1317,Z1317⟩,⟨Z2067,Z6126,Z2067,Z2067⟩,⟨Z3427,Z6931,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4828 u76 76) u106 106),Z7831,(R u71 Z746 71)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5606,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2339,Z6358,Z2339,Z2339⟩,⟨Z3663,Z7103,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z7152,(R u1 Z14 1)⟩,⟨Z804,(R Z4857 u76 76),Z804,Z804⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5639 u53 53),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6422,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨Z270,Z4102,Z7278,Z270⟩,⟨(R u84 Z1008 84),(R (R Z5013 u45 45) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1814,(R Z5769 u106 106),Z1814,Z1814⟩,⟨(R (R Z2663 u116 116) u123 123),Z6670,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4438 u45 45),Z7469,(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z5328 u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1961,Z5974,Z1961,Z1961⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z6841 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z657,Z4698,Z7714,Z657⟩,⟨Z1384,(R Z5519 u29 29),Z1384,Z1384⟩,⟨(R u121 Z2128 121),(R u61 Z6191 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3500,(R Z6994 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R Z7192 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z4886 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1658 u128 128),(R (R Z5668 u53 53) u106 106),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6490,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4235,Z7325,(R u7 Z302 7)⟩,⟨Z1058,Z5040,Z1058,Z1058⟩,⟨(R u52 Z1837 52),(R Z5820 u45 45),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2757,Z6735,Z2757,Z2757⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4506,Z7532,(R (R Z488 u76 76) u106 106)⟩,⟨(R u84 Z1219 84),(R Z5355 u45 45),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1993 7),Z6034,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3321,Z6866,Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4745 u76 76),(R Z7759 u28 28),Z689⟩,⟨Z1474,(R (R Z5548 u29 29) u106 106),Z1474,Z1474⟩,⟨(R (R u107 Z2238 107) u123 123),(R u61 Z6251 61),(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3563,Z7038,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3994 u29 29) u76 76),Z7222,(R u65 Z69 65)⟩,⟨(R u84 Z901 84),Z4939,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1720,Z5696,Z1720,Z1720⟩,⟨(R Z2503 u128 128),Z6530,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4290,Z7370,(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5216,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1870 u116 116),(R Z5843 u53 53),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u127 Z2859 127),Z6760,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z548,(R Z4582 u106 106),Z7607,Z548⟩,⟨(R u121 Z1276 121),(R Z5380 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2042,(R u61 Z6083 61),Z2042,Z2042⟩,⟨Z3373,Z6910,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R Z4796 u76 76),Z7808,(R u7 Z714 7)⟩,⟨(R u126 Z1535 126),(R Z5579 u29 29),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2274 107),Z6322,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3617,Z7069,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4035 u53 53) u76 76),(R Z7250 u28 28),Z163⟩,⟨(R Z942 u20 20),(R Z4983 u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1762 u106 106),Z5736,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6590,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),Z4362,Z7419,(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R Z5275 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1923 u69 69),(R u61 Z5883 61),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6802,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z628,Z4663,Z7663,Z628⟩,⟨Z1336,Z5409,Z1336,Z1336⟩,⟨Z2071,Z6138,Z2071,Z2071⟩,⟨Z3439,Z6940,Z3439,Z3439⟩⟩,⟨⟨Z758,(R (R Z4834 u53 53) u76 76),Z7839,Z758⟩,⟨(R u127 Z1583 127),(R Z5612 u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2346 u125 125),(R u61 Z6367 61),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3689,Z7114,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,Z7157,(R u65 Z19 65)⟩,⟨Z808,(R (R Z4863 u76 76) u106 106),Z808,Z808⟩,⟨Z1635,Z5644,Z1635,Z1635⟩,⟨(R u107 Z2438 107),Z6438,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z287,Z4115,Z7286,Z287⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5017 u53 53) u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1822,(R Z5774 u106 106),Z1822,Z1822⟩,⟨(R u52 Z2668 52),(R u61 Z6687 61),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z436,Z4450,Z7475,Z436⟩,⟨Z1197,(R Z5334 u29 29),Z1197,Z1197⟩,⟨(R Z1971 u118 118),(R Z5990 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3205 126),(R Z6845 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4711 u53 53),Z7729,(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1392 u123 123),(R Z5525 u29 29),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R Z2160 u41 41) u58 58),Z6206,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3506,Z7002,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7198,(R u1 Z40 1)⟩,⟨Z859,(R Z4891 u76 76),Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z5681 u45 45),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6498,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4247,Z7335,(R u7 Z316 7)⟩,⟨(R Z1070 u69 69),Z5045,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1848,(R Z5825 u45 45),Z1848,Z1848⟩,⟨(R (R Z2766 u118 118) u125 125),Z6741,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4539 u53 53),Z7547,(R (R Z492 u76 76) u106 106)⟩,⟨Z1223,(R Z5359 u53 53),Z1223,Z1223⟩,⟨(R u71 Z2007 71),(R u61 Z6047 61),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3328,Z6893,Z3328,Z3328⟩⟩,⟨⟨Z695,(R Z4749 u76 76),Z7776,Z695⟩,⟨Z1481,(R (R Z5561 u29 29) u45 45),Z1481,Z1481⟩,⟨Z2242,(R u61 Z6271 61),Z2242,Z2242⟩,⟨Z3569,(R Z7043 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,(R Z4002 u76 76),(R Z7228 u28 28),Z88⟩,⟨(R u84 Z905 84),(R Z4948 u53 53),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,(R Z5702 u53 53),Z1729,Z1729⟩,⟨(R u121 Z2535 121),(R u61 (R Z6547 u28 28) 61),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4298 u53 53),Z7382,(R u7 Z337 7)⟩,⟨Z1105,Z5244,Z1105,Z1105⟩,⟨Z1899,Z5850,Z1899,Z1899⟩,⟨Z2864,Z6772,Z2864,Z2864⟩⟩,⟨⟨Z555,(R Z4627 u45 45),Z7617,Z555⟩,⟨Z1282,(R Z5394 u45 45),Z1282,Z1282⟩,⟨Z2054,Z6098,Z2054,Z2054⟩,⟨Z3385,Z6919,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4816 u29 29) u76 76) u106 106),Z7819,(R u7 Z723 7)⟩,⟨(R u126 Z1542 126),(R Z5588 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2323,(R u61 Z6331 61),Z2323,Z2323⟩,⟨Z3633,Z7077,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4055,Z7258,(R u84 Z179 84)⟩,⟨(R u84 Z948 84),Z4988,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1787 u43 43),Z5741,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2611 u118 118),Z6610,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4379 u29 29),Z7437,(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),(R (R Z5288 u45 45) u53 53),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,(R u61 Z5911 61),Z1931,Z1931⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6811,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z635,Z4675,Z7672,Z635⟩,⟨Z1340,Z5415,Z1340,Z1340⟩,⟨Z2075,(R u61 Z6151 61),Z2075,Z2075⟩,⟨Z3447,Z6955,Z3447,Z3447⟩⟩,⟨⟨Z771,(R (R Z4841 u45 45) u76 76),Z771,Z771⟩,⟨(R u127 Z1588 127),(R Z5625 u45 45),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2384 126),Z6378,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3710,(R Z7129 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,Z7169,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z4876 u45 45) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1643,Z5650,Z1643,Z1643⟩,⟨(R u127 Z2443 127),(R u61 Z6451 61),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z291,Z4203,Z7300,Z291⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5031 u45 45),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1827,(R (R Z5779 u53 53) u106 106),Z1827,Z1827⟩,⟨(R u52 Z2674 52),Z6715,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z456,(R Z4474 u106 106),(R Z7502 u28 28),Z456⟩,⟨(R Z1207 u20 20),Z5340,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z1976 u118 118),(R u61 Z6003 61),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u127 Z3257 127),Z6856,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z680,Z4722,(R Z7743 u28 28),Z680⟩,⟨(R u84 Z1425 84),(R Z5530 u29 29),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2219 107),Z6218,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3530,Z7012,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3895 u76 76),(R Z7205 u28 28),(R u1 Z45 1)⟩,⟨Z884,(R Z4896 u76 76),Z884,Z884⟩,⟨(R u65 Z1695 65),(R Z5685 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2485,(R u61 Z6507 61),Z2485,Z2485⟩⟩,⟨⟨(R u71 Z321 71),Z4263,Z7339,(R u71 Z321 71)⟩,⟨(R Z1075 u69 69),(R Z5051 u53 53),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1855,(R Z5830 u45 45),Z1855,Z1855⟩,⟨Z2825,Z6745,Z2825,Z2825⟩⟩,⟨⟨Z514,(R (R Z4559 u45 45) u106 106),Z7553,Z514⟩,⟨(R u84 Z1227 84),Z5370,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2016 71),Z6058,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3339,Z6897,Z3339,Z3339⟩⟩,⟨⟨Z701,(R Z4777 u76 76),Z7783,Z701⟩,⟨Z1490,(R Z5566 u29 29),Z1490,Z1490⟩,⟨Z2256,(R u61 Z6299 61),Z2256,Z2256⟩,⟨Z3575,Z7050,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4018 u45 45) u76 76),Z7233,(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R Z4967 u29 29),Z909,Z909⟩,⟨Z1744,(R (R Z5713 u53 53) u106 106),Z1744,Z1744⟩,⟨(R u121 Z2544 121),(R u61 (R Z6555 u28 28) 61),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4318,Z7394,(R u7 Z341 7)⟩,⟨Z1114,Z5251,Z1114,Z1114⟩,⟨Z1905,(R Z5857 u53 53),Z1905,Z1905⟩,⟨(R u127 Z2869 127),Z6784,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z564,(R Z4638 u45 45),Z7636,Z564⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z5399 u53 53),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨Z2059,Z6114,Z2059,Z2059⟩,⟨Z3413,Z6925,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4821 u29 29) u76 76),Z7824,(R u71 Z739 71)⟩,⟨Z1547,Z5595,Z1547,Z1547⟩,⟨Z2330,Z6346,Z2330,Z2330⟩,⟨Z3647,Z7084,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4067 u29 29),Z7267,(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z4997,Z969,Z969⟩,⟨(R Z1791 u43 43),(R Z5748 u53 53),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2620 52),Z6630,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4402 u29 29),(R Z7448 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5296,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 Z5939 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z6819 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z644,Z4681,(R Z7690 u28 28),Z644⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5490 u53 53),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2079,Z6166,Z2079,Z2079⟩,⟨Z3456,Z6970,Z3456,Z3456⟩⟩,⟨⟨Z780,(R (R Z4845 u53 53) u76 76),Z780,Z780⟩,⟨(R u127 Z1594 127),(R Z5629 u45 45),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2396 u106 106),Z6390,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3750,(R Z7133 u28 28),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7146,(R u1 Z7 1)⟩,⟨Z798,(R Z4854 u76 76),Z798,Z798⟩,⟨Z1606,Z5635,Z1606,Z1606⟩,⟨(R u127 Z2430 127),(R u61 (R Z6411 u28 28) 61),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z267,(R Z4091 u45 45),Z7274,Z267⟩,⟨(R u84 Z1002 84),(R Z5008 u53 53),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u107 Z1799 107),(R (R Z5765 u45 45) u106 106),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2658,Z6650,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z421 65),Z4422,Z7464,(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z5305,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1954,(R u61 Z5963 61),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6835,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z652,(R Z4694 u53 53),Z7708,Z652⟩,⟨Z1375,(R (R Z5513 u29 29) u45 45),Z1375,Z1375⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6186,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3489,(R Z6982 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,Z7189,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z4883 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u128 128),(R Z5665 u106 106),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2461,(R u61 Z6475 61),Z2461,Z2461⟩⟩,⟨⟨(R Z296 u69 69),(R Z4223 u45 45),Z7313,(R Z296 u69 69)⟩,⟨Z1053,Z5037,Z1053,Z1053⟩,⟨(R u52 Z1834 52),(R Z5786 u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6731,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z472,Z4494,(R Z7523 u28 28),Z472⟩,⟨(R u84 Z1213 84),(R Z5348 u53 53),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1987 7),Z6018,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6863,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z685,(R (R Z4741 u76 76) u106 106),(R Z7751 u28 28),Z685⟩,⟨(R u84 Z1435 84),(R (R Z5544 u29 29) u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2230 107),Z6246,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3547,Z7023,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3983 u76 76),Z7216,(R u65 Z66 65)⟩,⟨(R u84 Z894 84),(R Z4933 u53 53),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),Z5693,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,Z6518,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z330 71),(R Z4282 u45 45),(R Z7356 u28 28),(R u71 Z330 71)⟩,⟨Z1088,(R Z5204 u53 53),Z1088,Z1088⟩,⟨(R Z1867 u116 116),(R Z5839 u53 53),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u127 Z2856 127),Z6756,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4571 u106 106),Z7581,(R u107 Z538 107)⟩,⟨(R u121 Z1270 121),(R Z5377 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),Z6074,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3357,Z6906,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R Z4793 u76 76),Z7799,(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),(R Z5575 u29 29),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2261,Z6314,Z2261,Z2261⟩,⟨Z3613,Z7063,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,(R Z4027 u76 76),Z7243,Z141⟩,⟨Z935,(R Z4977 u29 29),Z935,Z935⟩,⟨(R Z1759 u106 106),(R Z5730 u45 45),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2556,(R u61 Z6579 61),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z362 71),Z4350,Z7415,(R u71 Z362 71)⟩,⟨(R Z1126 u118 118),(R Z5270 u106 106),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1920 u69 69),Z5866,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u52 Z2897 52),Z6790,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R Z620 u29 29),Z4654,Z7653,(R Z620 u29 29)⟩,⟨Z1322,Z5405,Z1322,Z1322⟩,⟨Z2068,(R Z6130 u28 28),Z2068,Z2068⟩,⟨Z3428,(R Z6936 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4830 u45 45) u76 76),Z7833,(R u71 Z748 71)⟩,⟨Z1580,(R (R Z5609 u45 45) u106 106),Z1580,Z1580⟩,⟨(R Z2342 u125 125),(R Z6362 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3672,Z7107,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,Z7153,(R u1 Z15 1)⟩,⟨(R Z805 u76 76),(R (R (R Z4860 u45 45) u76 76) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5640,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),Z6430,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z272,Z4103,Z7279,Z272⟩,⟨(R u84 Z1010 84),(R Z5014 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1818,(R (R Z5770 u53 53) u106 106),Z1818,Z1818⟩,⟨(R (R Z2664 u116 116) u123 123),Z6674,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4439 u45 45),Z7470,(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),(R (R Z5330 u29 29) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1963,Z5978,Z1963,Z1963⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z6842 u28 28),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z663,Z4699,Z7717,Z663⟩,⟨(R Z1389 u123 123),(R Z5521 u29 29),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2151,(R Z6194 u28 28),Z2151,Z2151⟩,⟨Z3501,(R Z6995 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,Z7194,(R u1 Z37 1)⟩,⟨(R u65 Z853 65),(R Z4887 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R Z5669 u106 106),Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),(R u61 Z6491 61),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4239 u53 53),Z7326,(R u7 Z306 7)⟩,⟨Z1060,Z5042,Z1060,Z1060⟩,⟨(R u52 Z1838 52),(R Z5821 u45 45),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2758,(R Z6738 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4523 u45 45),Z7535,(R (R Z489 u76 76) u106 106)⟩,⟨(R u84 Z1220 84),Z5356,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1995 7),Z6038,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3322,Z6870,Z3322,Z3322⟩⟩,⟨⟨Z691,(R Z4746 u76 76),(R Z7763 u28 28),Z691⟩,⟨Z1475,(R (R Z5549 u29 29) u106 106),Z1475,Z1475⟩,⟨(R (R u107 Z2239 107) u123 123),(R u61 (R Z6255 u28 28) 61),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3564,Z7039,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3995 u29 29) u76 76),Z7223,(R u65 Z70 65)⟩,⟨(R u84 Z902 84),(R Z4944 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1723,(R Z5698 u53 53),Z1723,Z1723⟩,⟨(R Z2504 u128 128),(R u61 Z6531 61),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z334,Z4291,Z7373,Z334⟩,⟨(R (R Z1102 u30 30) u54 54),Z5220,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,Z5844,Z1871,Z1871⟩,⟨(R u127 Z2860 127),Z6764,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z550,(R Z4583 u106 106),Z7608,Z550⟩,⟨(R u121 Z1277 121),(R Z5391 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2044,Z6086,Z2044,Z2044⟩,⟨Z3375,Z6911,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R Z4797 u76 76),Z7809,(R u7 Z716 7)⟩,⟨(R u126 Z1536 126),(R (R Z5581 u29 29) u53 53),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 Z2276 107),(R u61 Z6323 61),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3618,(R Z7072 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4038 u76 76),(R Z7251 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z944 84),Z4985,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1763 u106 106),Z5738,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2596,(R u61 Z6599 61),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z366 71),Z4363,(R Z7424 u28 28),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z5285 u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,(R u61 Z5891 61),Z1924,Z1924⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6807,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z629,Z4666,Z7667,Z629⟩,⟨Z1337,Z5410,Z1337,Z1337⟩,⟨Z2072,Z6142,Z2072,Z2072⟩,⟨Z3441,Z6941,Z3441,Z3441⟩⟩,⟨⟨Z765,(R Z4835 u76 76),Z7845,Z765⟩,⟨Z1584,(R (R Z5613 u53 53) u106 106),Z1584,Z1584⟩,⟨(R Z2347 u125 125),Z6370,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3691,(R Z7118 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7158,(R u65 Z21 65)⟩,⟨(R Z809 u76 76),(R (R (R Z4864 u53 53) u76 76) u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1637,Z5645,Z1637,Z1637⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6446,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨Z288,Z4190,Z7295,Z288⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5018 u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u52 Z1824 52),(R (R Z5775 u53 53) u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2669 52),Z6690,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z440,Z4451,Z7479,Z440⟩,⟨(R Z1203 u20 20),(R (R Z5336 u29 29) u53 53),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1973 u118 118),Z5994,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3206 126),Z6848,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4714 u53 53),(R Z7733 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1393 u123 123),(R Z5526 u29 29),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6210,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3517,Z7005,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7199,(R u1 Z41 1)⟩,⟨Z864,(R Z4892 u76 76),Z864,Z864⟩,⟨(R u65 Z1689 65),(R Z5682 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,(R u61 Z6499 61),Z2481,Z2481⟩⟩,⟨⟨(R u7 Z317 7),Z4254,Z7336,(R u7 Z317 7)⟩,⟨(R Z1072 u69 69),(R Z5047 u53 53),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1849,(R Z5826 u45 45),Z1849,Z1849⟩,⟨(R (R Z2767 u118 118) u125 125),Z6742,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z493,Z4546,Z7548,Z493⟩,⟨Z1224,Z5360,Z1224,Z1224⟩,⟨(R u71 Z2010 71),Z6050,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3333,Z6894,Z3333,Z3333⟩⟩,⟨⟨Z696,(R Z4772 u76 76),Z7777,Z696⟩,⟨Z1484,(R (R (R Z5562 u29 29) u45 45) u53 53),Z1484,Z1484⟩,⟨Z2253,(R u61 Z6291 61),Z2253,Z2253⟩,⟨Z3570,Z7046,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4006 u76 76),Z7230,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),Z4949,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1735,(R Z5703 u53 53),Z1735,Z1735⟩,⟨(R u121 Z2538 121),(R Z6550 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4303,Z7384,(R u7 Z338 7)⟩,⟨Z1107,Z5245,Z1107,Z1107⟩,⟨Z1900,(R Z5853 u53 53),Z1900,Z1900⟩,⟨(R u127 Z2865 127),Z6775,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z557,(R Z4630 u45 45),Z7623,Z557⟩,⟨Z1288,(R Z5395 u45 45),Z1288,Z1288⟩,⟨Z2055,Z6102,Z2055,Z2055⟩,⟨Z3386,Z6920,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4818 u29 29) u45 45) u76 76),Z7820,(R u7 Z725 7)⟩,⟨(R u126 Z1544 126),(R Z5590 u45 45),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2325,Z6334,Z2325,Z2325⟩,⟨Z3642,Z7078,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4058,Z7260,(R u84 Z183 84)⟩,⟨(R u84 Z950 84),Z4989,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1788,(R Z5743 u53 53),Z1788,Z1788⟩,⟨(R (R Z2612 u116 116) u118 118),Z6614,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4383 u29 29) u106 106),Z7440,(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R Z5289 u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,(R u61 (R Z5915 u28 28) 61),Z1937,Z1937⟩,⟨(R u121 Z2951 121),Z6813,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z637,(R Z4677 u53 53),Z7674,Z637⟩,⟨Z1341,(R Z5426 u29 29),Z1341,Z1341⟩,⟨Z2076,Z6154,Z2076,Z2076⟩,⟨Z3452,Z6959,Z3452,Z3452⟩⟩,⟨⟨Z774,(R Z4842 u76 76),Z774,Z774⟩,⟨(R u127 Z1589 127),(R Z5626 u45 45),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2388 126),Z6382,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3712,(R Z7130 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,Z7176,(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z4877 u45 45) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1644,(R Z5653 u106 106),Z1644,Z1644⟩,⟨(R u127 (R u107 Z2444 107) 127),(R u61 (R Z6455 u28 28) 61),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨Z292,Z4206,Z7301,Z292⟩,⟨Z1023,(R (R Z5032 u45 45) u53 53),Z1023,Z1023⟩,⟨(R u52 Z1828 52),(R Z5780 u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2677 52),Z6716,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z459,(R Z4482 u45 45),Z7505,Z459⟩,⟨(R Z1208 u20 20),(R Z5342 u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z6858,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z681,Z4723,(R Z7744 u28 28),Z681⟩,⟨Z1427,(R Z5536 u29 29),Z1427,Z1427⟩,⟨(R u107 Z2220 107),Z6222,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3531,Z7016,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3899,Z7208,(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R (R Z4898 u53 53) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),Z5687,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,Z6510,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z322 71),Z4266,Z7340,(R u71 Z322 71)⟩,⟨Z1076,(R Z5052 u53 53),Z1076,Z1076⟩,⟨Z1857,(R (R Z5832 u45 45) u53 53),Z1857,Z1857⟩,⟨Z2852,Z6749,Z2852,Z2852⟩⟩,⟨⟨(R Z515 u43 43),(R Z4562 u106 106),Z7557,(R Z515 u43 43)⟩,⟨Z1228,Z5371,Z1228,Z1228⟩,⟨(R u71 Z2018 71),(R u61 Z6059 61),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3351,Z6902,Z3351,Z3351⟩⟩,⟨⟨Z702,(R Z4778 u76 76),Z7787,Z702⟩,⟨(R Z1495 u125 125),(R Z5570 u29 29),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2257,Z6306,Z2257,Z2257⟩,⟨Z3579,Z7056,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4019 u45 45) u76 76),Z7234,(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R (R Z4971 u29 29) u45 45),Z910,Z910⟩,⟨Z1750,(R Z5714 u106 106),Z1750,Z1750⟩,⟨(R u121 Z2547 121),(R Z6566 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4322,Z7398,(R u7 Z342 7)⟩,⟨Z1116,(R Z5254 u53 53),Z1116,Z1116⟩,⟨Z1909,(R Z5858 u53 53),Z1909,Z1909⟩,⟨Z2874,Z6785,Z2874,Z2874⟩⟩,⟨⟨(R Z569 u28 28),(R Z4642 u45 45),Z7639,(R Z569 u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5400,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2061,(R u61 Z6115 61),Z2061,Z2061⟩,⟨Z3422,Z6926,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4822 u29 29) u53 53) u76 76),Z7826,(R u71 Z740 71)⟩,⟨Z1553,Z5596,Z1553,Z1553⟩,⟨Z2332,(R u61 Z6347 61),Z2332,Z2332⟩,⟨Z3649,(R Z7085 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4071,Z7268,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),(R Z4998 u53 53),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u107 Z1793 107),Z5750,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u52 Z2623 52),Z6634,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4403 u29 29),(R Z7449 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5298,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5954,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6822,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z646 u69 69),Z4682,(R Z7693 u28 28),(R Z646 u69 69)⟩,⟨Z1368,Z5496,Z1368,Z1368⟩,⟨Z2080,Z6174,Z2080,Z2080⟩,⟨Z3458,(R Z6972 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z782,(R Z4846 u76 76),Z782,Z782⟩,⟨(R u127 Z1595 127),(R Z5630 u45 45),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2401,Z6398,Z2401,Z2401⟩,⟨Z3754,(R Z7134 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35718 ok35718)
