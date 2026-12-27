import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s28049 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426187) (lf 57349) (lf 57349)) (node (lf 15369412773) (lf 136354475212896) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 119853881704506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17248936113) (lf 855785093397463048) (lf 17248936113) (lf 17248936113))) (node (node (lf 42334217805837) (lf 1144013269854748683) (lf 42334217805837) (lf 42334217805837)) (node (lf 846773498580123812) (lf 7527082324569524437036) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040845519) (lf 1035937872572366920) (lf 16040845519) (lf 16040845519)) (node (lf 2056411) (lf 101165002719252) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 1026940568519524363) (lf 14161240211) (lf 14161240211)) (node (lf 169328347742228) (lf 9150611975841031946284) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794139) (lf 1130507969201946632) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 999903583229689918) (lf 3162395) (lf 3162395))) (node (node (lf 103914386137229) (lf 116560447045686) (lf 103914386137229) (lf 103914386137229)) (node (lf 1144019871287656622) (lf 7527136373262611120182) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6913024067) (lf 1130500274499485732) (lf 6913024067) (lf 6913024067)) (lf 3342673))) (node (node (node (lf 1597579) (lf 16644137080) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 8412490002516081475612) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 7822320312737077985344) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007251) (lf 7453151215494289850380) (lf 2007251) (lf 2007251))) (node (node (lf 7526974222789667537028) (lf 117653516009483) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 8486322023603420708908) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 9150611993433217990732) (lf 14295916691) (lf 14295916691)) (node (lf 140203773386943) (lf 7010555466210603302938) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 954848892909928580) (lf 139646433312779) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 1144013269854797876) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853205) (lf 1130514566540247052) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 999903577860980798) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 16643981370) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744801) (lf 9371864823832450269238) (lf 141300197744801) (lf 141300197744801)) (node (lf 125909316706469) (lf 137999850012710) (lf 125909316706469) (lf 125909316706469)) (lf 3342687))) (node (node (node (lf 10000343173) (lf 1008892084880637963) (lf 10000343173) (lf 10000343173)) (node (lf 101166882275492) (lf 8043645193033766928412) (lf 101166882275492) (lf 101166882275492)) (node (lf 113813212455107) (lf 8486466149786613104704) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007221) (lf 828753600296828940) (lf 2007221) (lf 2007221))) (node (node (lf 1187857) (lf 981890281211904064) (lf 1187857) (lf 1187857)) (node (lf 1369129474381430800) (lf 8486367059599694495788) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832803989) (lf 1035945569153761366) (lf 14832803989) (lf 14832803989)) (node (lf 3195139) (lf 7231979448788838760480) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 8043699249423435006004) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701903) (lf 1130494776001740822) (lf 69825498701903) (lf 69825498701903)) (lf 3506485)) (node (node (lf 123158188531868) (lf 125357748158536) (lf 123158188531868) (lf 123158188531868)) (node (lf 1663171) (lf 9371981917422762115126) (lf 1663171) (lf 1663171)) (node (lf 57731273498697) (lf 1130507971886301232) (lf 57731273498697) (lf 57731273498697)) (lf 3342703))) (node (node (node (lf 1188989884648439812) (lf 1116987274916986924) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 94569476931722) (lf 9150548916650155622428) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713499443340) (lf 1144019866924957760) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114783975) (lf 5903651739295679725588) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879587985) (lf 1008918476045942860) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 9150503889449974857772) (lf 3959857203) (lf 3959857203)) (node (lf 15101255893) (lf 1144039658134257764) (lf 15101255893) (lf 15101255893)) (node (lf 3260685) (lf 101166210482214) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 12080070708) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479630) (lf 137999044706330) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3440961)) (node (node (lf 8338730055520019054755) (lf 126458065109076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 981894675969933370) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324327) (lf 138001460822078) (lf 69826438324327) (lf 69826438324327)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 14227767307) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 136354743648356) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503794371) (lf 123152416636986) (lf 15503794371) (lf 15503794371)) (node (lf 17181819056) (lf 855758702970912776) (lf 17181819056) (lf 17181819056))) (node (node (lf 81000834017453136398098442) (lf 864791193341919286) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 846773498580074636) (lf 8264952087519248678956) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396576851988690042896) (lf 8412679180088710447180) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105589) (lf 8191048005539336503318) (lf 2105589) (lf 2105589))) (node (node (lf 46732801187861) (lf 1144034161448697946) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 1144008871808679980) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224209946) (lf 1130525561388253192) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293467) (lf 107764488208452) (lf 3293467) (lf 3293467))) (node (node (lf 8117414157133615939732) (lf 126456051843126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926223028272) (lf 8265006136212335362102) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 1130514568150859812) (lf 15369789603) (lf 15369789603)) (lf 3490133))) (node (node (node (lf 873787397950750852) (lf 810733698323546123) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1035927981531652258) (lf 9150395794262824747036) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1477237857751474244) (lf 900825485704495168) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 253963) (lf 125351036928011) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 918828887084318764) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1117004865827848268) (lf 14698569923) (lf 14698569923)) (node (lf 9445881521099197104318) (lf 882790196339834906) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 954862087519248516) (lf 100066027552796) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 7896071253637961613364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305037) (lf 137998105378828) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 999906876395864132) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 116561118134336) (lf 53330676293661) (lf 53330676293661)) (node (lf 7121298999747529801888) (lf 9371900852629469298742) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 134155788124324) (lf 1130534359494672422) (lf 134155788124324) (lf 134155788124324)) (lf 3490145))) (node (node (node (lf 11074117765) (lf 85769020735499) (lf 11074117765) (lf 11074117765)) (node (lf 101166882259080) (lf 9371810766343270563868) (lf 101166882259080) (lf 101166882259080)) (node (lf 927853687049044106) (lf 9150566950839874437184) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121147479) (lf 792710507210866700) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 105560230330379) (lf 5435957261) (lf 5435957261)) (node (lf 1450159) (lf 7896107278036934131756) (lf 1450159) (lf 1450159)) (node (lf 52232641470487) (lf 9150593986731289870426) (lf 52232641470487) (lf 52232641470487)) (node (lf 3449251) (lf 999887085186564128) (lf 3449251) (lf 3449251))) (node (node (lf 85231410240267290920763402) (lf 109962706092076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 8412670159695316156468) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424664121374) (lf 1130507970141470742) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424567)) (node (node (lf 2617548835) (lf 139651399532616) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 900825483422728250) (lf 15235375299) (lf 15235375299)) (node (lf 7449960491) (lf 138001461477438) (lf 7449960491) (lf 7449960491)) (lf 3424627))) (node (node (node (lf 13490069641) (lf 864790088797028363) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131661) (lf 981870487788011548) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 8412670170690432434248) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 7010456383720266088468) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 1117004867103031372) (lf 1812111379) (lf 1812111379)) (node (lf 3959840803) (lf 954857686116761644) (lf 3959840803) (lf 3959840803)) (node (lf 16711950551) (lf 1130480481410842632) (lf 16711950551) (lf 16711950551)) (node (lf 3211535) (lf 7231979452087373643814) (lf 3211535) (lf 3211535))) (node (node (lf 1279038238836817932) (lf 116560312827956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356211759) (lf 9372062981116543303732) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332689952801) (lf 1130494776672829472) (lf 53332689952801) (lf 53332689952801)) (lf 3195205)) (node (node (lf 55528894275589) (lf 123159664394326) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747322053) (lf 981896874993221690) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826438324271) (lf 138002266128458) (lf 69826438324271) (lf 69826438324271)) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 15033171979) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 139653412798566) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503909059) (lf 1117018059967332410) (lf 15503909059) (lf 15503909059)) (node (lf 974899) (lf 909801898499457032) (lf 974899) (lf 974899))) (node (node (lf 95118293082253) (lf 100064887128118) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 9371756731943835041836) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 8412697194487219961932) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 8191210135125922136086) (lf 2007229) (lf 2007229))) (node (node (lf 99516339626131) (lf 1117015862219309152) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 819754095341912116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066907) (lf 1130534357481406472) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473693) (lf 12348883024) (lf 3473693) (lf 3473693))) (node (node (lf 2214846491) (lf 12885426234) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421881) (lf 9150449851752004452406) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 1130534359360454692) (lf 1876069) (lf 1876069)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 864776894657298443) (lf 4630585349) (lf 4630585349)) (node (lf 12416589991) (lf 819740901202378780) (lf 12416589991) (lf 12416589991)) (node (lf 1646729) (lf 8412634137495366893632) (lf 1646729) (lf 1646729)) (node (lf 2056371) (lf 8191048000041778364428) (lf 2056371) (lf 2056371))) (node (node (lf 81605370723245044590002182) (lf 136347495383051) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 94565114003500) (lf 16040452263) (lf 16040452263)) (node (lf 186922681647172) (lf 8412697198885266473044) (lf 186922681647172) (lf 186922681647172)) (node (lf 17249067201) (lf 828753601639006240) (lf 17249067201) (lf 17249067201))) (node (node (lf 10256632915856606773254) (lf 112160655638556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 8486367063997741006900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 138001058529300) (lf 14832738461) (lf 14832738461)) (lf 3326251)) (node (node (lf 87046201075363972919820304) (lf 125357211287616) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933327044768) (lf 9150566945342316298294) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13208400242012188368994) (lf 1130511270018580522) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3457383))) (node (node (node (lf 13221798021) (lf 810742500255236140) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 900805694495195164) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 9371954901322555981888) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800631) (lf 101164465651724) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288604689) (lf 1144019867797536832) (lf 3288604689) (lf 3288604689)) (node (lf 1450157) (lf 900814490588217388) (lf 1450157) (lf 1450157)) (node (lf 1540295950055694358) (lf 9372063002007264231514) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 3178761) (lf 101166076461092) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 119858310889516) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 8486466143189543338036) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 1130491477735243802) (lf 123710025162959) (lf 123710025162959)) (lf 3391803)) (node (node (lf 11476967587) (lf 125358016593996) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 981890277923356730) (lf 55531042054213) (lf 55531042054213)) (node (lf 876645) (lf 16443179112) (lf 876645) (lf 876645)) (lf 3408249))) (node (node (node (lf 221195) (lf 981883680853491723) (lf 221195) (lf 221195)) (node (lf 3020251149) (lf 8486529180390187106332) (lf 3020251149) (lf 3020251149)) (node (lf 6375989323) (lf 8412679177889687191624) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161192) (lf 7010483405318030360596) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10134659219) (lf 1026937269984591883) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 963864885371519020) (lf 12148170899) (lf 12148170899)) (node (lf 16711852233) (lf 1130491476527284232) (lf 16711852233) (lf 16711852233)) (node (lf 3326223) (lf 8191210146121038413866) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638235) (lf 125356405981236) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823216705567) (lf 954863182198292534) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101321377) (lf 1130514567882424352) (lf 15101321377) (lf 15101321377)) (lf 3162443)) (node (node (lf 15369281699) (lf 123159932829786) (lf 15369281699) (lf 15369281699)) (node (lf 125907571875973) (lf 981901273039798330) (lf 125907571875973) (lf 125907571875973)) (node (lf 13503516619794991923246) (lf 138004682096720) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 10470121500)))) (node (node (node (node (lf 1335429) (lf 15301959780) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 6715389547731715719196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126458200129730) (lf 136347495776314) (lf 126458200129730) (lf 126458200129730)) (node (lf 1666396739890462770) (lf 6272559594774731063308) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 112710479093893) (lf 105562444922938) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 7527091331768779194412) (lf 7449468971) (lf 7449468971)) (node (lf 5839151171) (lf 8412724216084984234060) (lf 5839151171) (lf 5839151171)) (node (lf 69826438225983) (lf 7010483408616565243930) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117108525670533) (lf 1117018061242564708) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 981883680853540916) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 1130496974353940492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 882809985938522174) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 15033172026) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 9371846809433940754486) (lf 106115691389089) (lf 106115691389089)) (node (lf 7047258149) (lf 138001058676774) (lf 7047258149) (lf 7047258149)) (lf 3539291))) (node (node (node (lf 2483200005) (lf 954848892238331932) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 981870486714007580) (lf 11879620745) (lf 11879620745)) (node (lf 58829979639883) (lf 8412670166292385923136) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 7010483400919983849484) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433739) (lf 954868679756480523) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 7822284272944942678060) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916741) (lf 9150566962934502342742) (lf 14295916741) (lf 14295916741)) (node (lf 2105569) (lf 792721502327144480) (lf 2105569) (lf 2105569))) (node (node (lf 12215050386) (lf 126454307012636) (lf 12215050386) (lf 12215050386)) (node (lf 12953526455) (lf 8412616116499787612212) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701915) (lf 137998642249748) (lf 69825498701915) (lf 69825498701915)) (lf 3309873)) (node (node (lf 123708011454621) (lf 139650862661696) (lf 123708011454621) (lf 123708011454621)) (node (lf 1614019) (lf 8486529194683838267446) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 134701583761450) (lf 16577847527) (lf 16577847527)) (lf 3457387))) (node (node (node (lf 1122313) (lf 981879282806915079) (lf 1122313) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 954848890023739420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388872717) (lf 9371972915721065496640) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114800375) (lf 855760901994168332) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715085) (lf 1117002668079775816) (lf 10805715085) (lf 10805715085)) (node (lf 1450129) (lf 8265060173910305767468) (lf 1450129) (lf 1450129)) (node (lf 2023639) (lf 1117015860944126048) (lf 2023639) (lf 2023639)) (node (lf 3326217) (lf 828759099599880230) (lf 3326217) (lf 3326217))) (node (node (lf 119857170497674) (lf 11543593004) (lf 119857170497674) (lf 119857170497674)) (node (lf 12685058221) (lf 9371927873127721943092) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612367) (lf 1130500273828397082) (lf 140202699612367) (lf 140202699612367)) (lf 3522875)) (node (node (lf 12013854883) (lf 117661971955796) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943859833552900) (lf 105560230330426) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827437) (lf 1130511271360757822) (lf 827437) (lf 827437)) (lf 3506553))) (node (node (node (lf 1269899) (lf 1026919677798285323) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 9372062967922403770396) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 9371909869724328706120) (lf 14966972619) (lf 14966972619)) (node (lf 16712130745) (lf 828753600833699860) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403111059) (lf 117654858416139) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 8486511174787770613804) (lf 1482805) (lf 1482805)) (node (lf 136354475983060) (lf 1130496974085505032) (lf 136354475983060) (lf 136354475983060)) (node (lf 3211543) (lf 8191210149419573297200) (lf 3211543) (lf 3211543))) (node (node (lf 88521223348365) (lf 139650057355316) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551833775) (lf 1035927976698921014) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 137999447556128) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 12148121765) (lf 139652607492186) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 1026938369496236090) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911023) (lf 7231817306008113594376) (lf 16040911023) (lf 16040911023)) (lf 12214951990))))) (node (node (node (node (node (lf 90117) (lf 12886040640) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 139653010145376) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 1117012562409111610) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2097390) (lf 7231979435594699227144) (lf 2097390) (lf 2097390))) (node (node (lf 80999653353768227677749252) (lf 100059450884107) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 7822230229749414133804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 1117002666804592712) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105595) (lf 882786897804951572) (lf 2105595) (lf 2105595))) (node (node (lf 7748434236364146507923) (lf 119853881704459) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 9371972904725949218860) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909840411) (lf 1130511267736879112) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 104465953521726) (lf 3195163) (lf 3195163))) (node (node (lf 121506572181645) (lf 117659958689846) (lf 121506572181645) (lf 121506572181645)) (node (lf 139650796011694) (lf 7822284278442500816950) (lf 139650796011694) (lf 139650796011694)) (node (lf 7181459523) (lf 134702523777060) (lf 7181459523) (lf 7181459523)) (lf 3375445))) (node (node (node (lf 1335443) (lf 17046683659) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 774704904928591900) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 7896107289032050409536) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007219) (lf 5682272791614206427148) (lf 2007219) (lf 2007219))) (node (node (lf 7527046280383705464964) (lf 119852807700491) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 819749697295401004) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 9371972922318135263308) (lf 14698602707) (lf 14698602707)) (node (lf 9445881521099734106334) (lf 101165405372442) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 954862087519248530) (lf 139647305891946) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642841239) (lf 7379562419573154644020) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853197) (lf 137998105182220) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 909834882237677636) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 17046683706) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 8412670160794827784246) (lf 106115288670369) (lf 106115288670369)) (node (lf 134155788370116) (lf 1130525563401519142) (lf 134155788370116) (lf 134155788370116)) (lf 3375457))) (node (node (node (lf 11074084997) (lf 1026906483658555403) (lf 11074084997) (lf 11074084997)) (node (lf 96768164659336) (lf 8412580074508629049372) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416455883) (lf 963875880487796800) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 7453232280287582666764) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 1008911876090232843) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 864785693569187884) (lf 11879702701) (lf 11879702701)) (node (lf 14295802005) (lf 9371981935014948159574) (lf 14295802005) (lf 14295802005)) (node (lf 3227907) (lf 8191210140623480274976) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 100067101294636) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 8412634130898297126964) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 1130496975025029142) (lf 69825364451415) (lf 69825364451415)) (lf 3522869)) (node (node (lf 1008911880453062800) (lf 126457259802696) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1728707) (lf 1116992771199942710) (lf 1728707) (lf 1728707)) (node (lf 66527500755017) (lf 1130514568956166192) (lf 66527500755017) (lf 66527500755017)) (lf 3482023))) (node (node (node (lf 1188989885118226438) (lf 1144008871808172043) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 95668988559498) (lf 8265123215508996046876) (lf 95668988559498) (lf 95668988559498)) (node (lf 120960038027404) (lf 9372062987713613070400) (lf 120960038027404) (lf 120960038027404)) (node (lf 17114783959) (lf 6125012668180596998164) (lf 17114783959) (lf 17114783959))) (node (node (lf 792721505079361672) (lf 1026932871938015243) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3557187619) (lf 9371864818334892130348) (lf 3557187619) (lf 3557187619)) (node (lf 14430150857) (lf 1144040757645885542) (lf 14430150857) (lf 14430150857)) (node (lf 3293453) (lf 999900283486847014) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 105565196386356) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 1035926877456089140) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621446862) (lf 1130525562596212762) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3506497)) (node (node (lf 1351717) (lf 14227947604) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 109958276907066) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076833871) (lf 1130534361105285182) (lf 61030076833871) (lf 61030076833871)) (lf 3359103)))) (node (node (node (node (lf 286731) (lf 14228217940) (lf 286731) (lf 286731)) (node (lf 125906229436549) (lf 139653278580836) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430101705) (lf 1144037459110920250) (lf 14430101705) (lf 14430101705)) (node (lf 2097328) (lf 7453367386077380771848) (lf 2097328) (lf 2097328))) (node (node (lf 81000834017453136196747268) (lf 918834388870463542) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 8412526040109193527340) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 8486466156383682871372) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105565) (lf 720658410730946582) (lf 2105565) (lf 2105565))) (node (node (lf 46732801122309) (lf 1026943867054456843) (lf 46732801122309) (lf 46732801122309)) (node (lf 103915996881045) (lf 7084369478396991160372) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558295504352788506) (lf 134699302060040) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326235) (lf 111063023091786) (lf 3326235) (lf 3326235))) (node (node (lf 8117414157133615939724) (lf 12214681654) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926223028256) (lf 8412580088802280210486) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 137999715794980) (lf 15504007363) (lf 15504007363)) (lf 3539285))) (node (node (node (lf 872488965) (lf 810733704162213916) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 7379517370382741323804) (lf 11879637157) (lf 11879637157)) (node (lf 1477237857281671176) (lf 9371846814931498893376) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 2023603) (lf 828747003226963980) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 125353654517818) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 981879282807029804) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1144026463994724428) (lf 14698569875) (lf 14698569875)) (node (lf 17249067257) (lf 84669375315994) (lf 17249067257) (lf 17249067257))) (node (node (lf 1237015) (lf 10469457948) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8043645206227906461748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1130485979774369812) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 111057654382666) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293649) (lf 117660629778496) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595545776) (lf 8412679167994082541622) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 1130500274902138922) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 85771235967004) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 7896107269240841109532) (lf 1400875) (lf 1400875)) (node (lf 981897982156300426) (lf 9371927879724791709760) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8121147447) (lf 855785093665898508) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 105562445267008) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 8043681230626878980140) (lf 12953460911) (lf 12953460911)) (node (lf 1540295950055694418) (lf 1026940568922259546) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3514795) (lf 828753601907441700) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 112161729380396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 954862084163272756) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195735) (lf 1130514567211335702) (lf 123710025195735) (lf 123710025195735)) (lf 3473719)) (node (node (lf 2885984291) (lf 116561923440716) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 918839882200645690) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 138002266783818) (lf 7181262891) (lf 7181262891)) (lf 3506547))) (node (node (node (lf 109960827576452) (lf 864790093830291508) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288703019) (lf 9150566931048665137180) (lf 3288703019) (lf 3288703019)) (node (lf 5436465227) (lf 8486457146985404858440) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 7453178241490100633620) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 1144026463994478603) (lf 5570207763) (lf 5570207763)) (node (lf 3959840787) (lf 9371900847131911159852) (lf 3959840787) (lf 3959840787)) (node (lf 16711868617) (lf 1130484879457419272) (lf 16711868617) (lf 16711868617)) (node (lf 3244303) (lf 792726999885283370) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305586188) (lf 117659824472116) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356211743) (lf 864791188308705334) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556818512) (lf 1130496975696117792) (lf 193520556818512) (lf 193520556818512)) (lf 3424585)) (node (node (lf 10773348923200854310916) (lf 125358687682646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840344261) (lf 1035940071326974010) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826438291535) (lf 138003608223824) (lf 69826438291535) (lf 69826438291535)) (lf 3506559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033524320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 16643981418) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503909071) (lf 1144039658134208570) (lf 15503909071) (lf 15503909071)) (node (lf 811091) (lf 999873890375827464) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 1144014369366392843) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 819749694074175532) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 981896876067078220) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 6125039693076896153626) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670547) (lf 1144037459110920203) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 9371765743541136310324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245001371) (lf 1130485979237498892) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 122058139566174) (lf 3490077) (lf 3490077))) (node (node (lf 2214846487) (lf 13422362682) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421873) (lf 7822320307239519846454) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806309) (lf 1130496976098770982) (lf 6778806309) (lf 6778806309)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 864776899690758172) (lf 1409392645) (lf 1409392645)) (node (lf 11879637129) (lf 9150404801462079504412) (lf 11879637129) (lf 11879637129)) (node (lf 13490495625) (lf 8486421113790339317824) (lf 13490495625) (lf 13490495625)) (node (lf 1859795) (lf 8781343810401557757964) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 136348770959418) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 1144008871808286764) (lf 16040583343) (lf 16040583343)) (node (lf 186922681647124) (lf 8486529211176512684116) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105593) (lf 747685504442744864) (lf 2105593) (lf 2105593))) (node (node (lf 10256777031044682629126) (lf 116558702215196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288719541) (lf 864790091615698996) (lf 106115288719541) (lf 106115288719541)) (node (lf 8265136760400524181660) (lf 1130507970007253012) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178801)) (node (node (lf 10625756967207516225552) (lf 126456722931776) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602263833815416992) (lf 9371927874227233570870) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 108203214782563847118798886) (lf 1130514568553513002) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3228009))) (node (node (node (lf 73735) (lf 94567328596012) (lf 73735) (lf 73735)) (node (lf 32438747488291) (lf 918820093004709916) (lf 32438747488291) (lf 32438747488291)) (node (lf 44535388921869) (lf 8486529200181396406336) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986798679) (lf 101164465848332) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 954873077803057159) (lf 5436088337) (lf 5436088337)) (node (lf 12953460909) (lf 9371846803936382615596) (lf 12953460909) (lf 12953460909)) (node (lf 1761491) (lf 8486529217773582450784) (lf 1761491) (lf 1761491)) (node (lf 3211529) (lf 7231979450987862016036) (lf 3211529) (lf 3211529))) (node (node (lf 85772310036618) (lf 123156845821996) (lf 85772310036618) (lf 85772310036618)) (node (lf 12953559221) (lf 9371909858729212428340) (lf 12953559221) (lf 12953559221)) (node (lf 140202833862871) (lf 1130493676758532122) (lf 140202833862871) (lf 140202833862871)) (lf 3440955)) (node (node (lf 12013838499) (lf 13691076684) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 1008911876090232890) (lf 55531042086981) (lf 55531042086981)) (node (lf 876621) (lf 16845832296) (lf 876621) (lf 876621)) (lf 3424633))) (node (node (node (lf 352267) (lf 981883684142137396) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1026906484061798428) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 8486466154184659615816) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 7453205263087864905748) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403094675) (lf 116555346771979) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 8412697176895033917484) (lf 12282388643) (lf 12282388643)) (node (lf 16711950537) (lf 1130493675550572552) (lf 16711950537) (lf 16711950537)) (node (lf 3178773) (lf 855777394668585002) (lf 3178773) (lf 3178773))) (node (node (lf 86322065875085) (lf 126455917625396) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 981884780365168694) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101304993) (lf 137999447359520) (lf 15101304993) (lf 15101304993)) (lf 3195211)) (node (node (lf 99517413499043) (lf 125358956118106) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 116555346772026) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503584176538449985582) (lf 138003608305758) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 11543085067)))) (node (node (node (node (lf 1597573) (lf 15435874315) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 7379472334386467536924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126458200178888) (lf 139646433312826) (lf 126458200178888) (lf 126458200178888)) (node (lf 2023669) (lf 828743704692031500) (lf 2023669) (lf 2023669))) (node (node (lf 112711552835717) (lf 112155286781963) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 7822239236948668891180) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1008918473831350348) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640414) (lf 7453205266386399789082) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117110136348821) (lf 1144039658134208523) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544503578662) (lf 1026919677798334516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224362949183415074970) (lf 1130500272888872972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 882809987549134910) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 15301640250) (lf 4228112411) (lf 4228112411)) (node (lf 141300197744825) (lf 8412634131997808754742) (lf 141300197744825) (lf 141300197744825)) (node (lf 57731139018789) (lf 1130507971215212582) (lf 57731139018789) (lf 57731139018789)) (lf 3162463))) (node (node (node (lf 4630683653) (lf 963856087935844363) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 85769020981276) (lf 12416491657) (lf 12416491657)) (node (lf 58829979607107) (lf 9371900858127027437632) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040053) (lf 7453205258689818394636) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 954868683447631936) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 7896071249239915102252) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916693) (lf 9150593984532266614870) (lf 14295916693) (lf 14295916693)) (node (lf 2105537) (lf 855785095008075808) (lf 2105537) (lf 2105537))) (node (node (lf 14362534034) (lf 10469851164) (lf 14362534034) (lf 14362534034)) (node (lf 136902151184567) (lf 8486403092794760036404) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034719) (lf 1130488178931875862) (lf 53332690034719) (lf 53332690034719)) (lf 3375413)) (node (node (lf 123708011454609) (lf 112163608428616) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 1026920777712959542) (lf 13624713411) (lf 13624713411)) (node (lf 16040911015) (lf 138000118644778) (lf 16040911015) (lf 16040911015)) (lf 3342701))) (node (node (node (lf 1188959098322862084) (lf 1035922481624170540) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 783720904639398026) (lf 8043744272225569259548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448781) (lf 1035933474525855808) (lf 5436448781) (lf 5436448781)) (node (lf 16712130791) (lf 8191264172823892541452) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 954875276826345483) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 8412634126500250615852) (lf 12953460881) (lf 12953460881)) (node (lf 1761431) (lf 1035953265735155812) (lf 1761431) (lf 1761431)) (node (lf 3178765) (lf 855785095410728998) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 136350985551916) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 8412724202890844700724) (lf 12685058205) (lf 12685058205)) (node (lf 140202699579599) (lf 138001058578458) (lf 140202699579599) (lf 140202699579599)) (lf 3350935)) (node (node (lf 15235080355) (lf 119860995244116) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115943860034904068) (lf 1116998268757737530) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 630829) (lf 1130514569895690302) (lf 630829) (lf 630829)) (lf 3539321))) (node (node (node (lf 1400971) (lf 98965375500340) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 6715425585324827770924) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 981894677043822664) (lf 16040714443) (lf 16040714443)) (node (lf 17249018041) (lf 882806691967041556) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013723795) (lf 1144031961552699403) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 1008900881645305900) (lf 169328347856932) (lf 169328347856932)) (node (lf 136353804878024) (lf 1130500272620437512) (lf 136353804878024) (lf 136353804878024)) (node (lf 3227927) (lf 882809992917844030) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638229) (lf 12214288438) (lf 103914654638229) (lf 103914654638229)) (node (lf 105565935550638) (lf 100062672142390) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913040483) (lf 1130534359092019232) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 11611185285) (lf 125359358771296) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167502018) (lf 117654858416186) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114718415) (lf 693629114774667272) (lf 17114718415) (lf 17114718415)) (lf 475143))))) (node (node (node (node (node (lf 286725) (lf 13422911560) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 126459138850916) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167501956) (lf 1144034160575987770) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 17181819056) (lf 855758701360300040) (lf 17181819056) (lf 17181819056))) (node (node (lf 81000833945388945089052676) (lf 100064886734902) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498580123788) (lf 7896017206044386557996) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750395977) (lf 8412670172889455689804) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056413) (lf 5903651740395191353366) (lf 2056413) (lf 2056413))) (node (node (lf 1220629) (lf 1117012563684425818) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 1035922479409578028) (lf 103915996995749) (lf 103915996995749)) (node (lf 1558297154224275530) (lf 1130514566271811592) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 1071961177267748926) (lf 3244315) (lf 3244315))) (node (node (lf 6936696433977169445004) (lf 123157516910646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 138001058660388) (lf 15504023779) (lf 15504023779)) (lf 3391829))) (node (node (node (lf 1597587) (lf 17046790270) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 8043591149838238384156) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259970569) (lf 8043681241621995257920) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056439) (lf 7453160222693544607756) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980775231620) (lf 119856096297018) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 9371765739143089799212) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 1035940071595622476) (lf 14430134467) (lf 14430134467)) (node (lf 9445881521099734106302) (lf 8191210137324945391642) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 954862087049461892) (lf 94568469331996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 7527136372163099492404) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 1130525561656688652) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 909834883848290372) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 109964048269376) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 8486457137089800208438) (lf 141300197695649) (lf 141300197695649)) (node (lf 134155788370084) (lf 134701315325990) (lf 134155788370084) (lf 134155788370084)) (lf 3408225))) (node (node (node (lf 13221568645) (lf 1026906486276390940) (lf 13221568645) (lf 13221568645)) (node (lf 101166211170440) (lf 864776897476165660) (lf 101166211170440) (lf 101166211170440)) (node (lf 120410282221763) (lf 8412697187890150195264) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523817079) (lf 7453250294686092181516) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731789) (lf 1026926274868150283) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 9371810775139363586092) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 8412724223781565628506) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 855771897110446112) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 11543199788) (lf 50031738740763) (lf 50031738740763)) (node (lf 1116998273120780468) (lf 918833287144243252) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825364418639) (lf 1130500273559961622) (lf 69825364418639) (lf 69825364418639)) (lf 3359031)) (node (node (lf 123158188531856) (lf 13422641224) (lf 123158188531856) (lf 123158188531856)) (node (lf 1859779) (lf 1144014369366818870) (lf 1859779) (lf 1859779)) (node (lf 66527500738633) (lf 138000521101360) (lf 66527500738633) (lf 66527500738633)) (lf 3359091))) (node (node (node (lf 9731907717) (lf 1144008872681259052) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 8412697168098940895260) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 9150503904843137646664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114783927) (lf 6272586620770541846548) (lf 17114783927) (lf 17114783927))) (node (node (lf 1204243) (lf 112159515033676) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 8043735273822407524396) (lf 3557187603) (lf 3557187603)) (node (lf 16711868629) (lf 9372063008604333998182) (lf 16711868629) (lf 16711868629)) (node (lf 3326221) (lf 101166210678822) (lf 3326221) (lf 3326221))) (node (node (lf 1279039888305635348) (lf 109963242962996) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244527) (lf 9371981916323250487348) (lf 35738356244527) (lf 35738356244527)) (node (lf 1144036915530088654) (lf 1130534358689366042) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3522881)) (node (node (lf 55528894275619) (lf 139652204838996) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840311491) (lf 1144024264971190330) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076833839) (lf 138002265931850) (lf 61030076833839) (lf 61030076833839)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 14630469643) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 15435907174) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503843529) (lf 1035953265466703930) (lf 15503843529) (lf 15503843529)) (node (lf 974947) (lf 8191237149027105013768) (lf 974947) (lf 974947))) (node (node (lf 95117487743109) (lf 981884783653765174) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719403) (lf 8486313016404165951532) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502259728) (lf 963882477557563468) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105533) (lf 828753600967917590) (lf 2105533) (lf 2105533))) (node (node (lf 10182836931262867980292) (lf 123152416636939) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759972) (lf 8412535051706494795828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765570287405265141786) (lf 137997836943368) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375389) (lf 999910180299456586) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 136351656640566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047604256) (lf 8486367065097252634678) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 134701181108260) (lf 15504007331) (lf 15504007331)) (lf 3359063))) (node (node (node (lf 1409359877) (lf 85765799510027) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 7527091322972686172188) (lf 12416508069) (lf 12416508069)) (node (lf 1646789) (lf 7896125303430559924288) (lf 1646789) (lf 1646789)) (node (lf 2056419) (lf 7010456379322219577356) (lf 2056419) (lf 2056419))) (node (node (lf 647179) (lf 7114014731) (lf 647179) (lf 647179)) (node (lf 16040452267) (lf 1026915279751823404) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 9372062994310682837068) (lf 1744981) (lf 1744981)) (node (lf 2105599) (lf 7010501426313609642016) (lf 2105599) (lf 2105599))) (node (node (lf 47832446984211) (lf 105563585773596) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 8265006135112823734324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 1130491477332590612) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 122052770775120) (lf 3195179) (lf 3195179))) (node (node (lf 10625612834976808796176) (lf 119859653066816) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602264933595545760) (lf 8486466144289054965814) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029942616103) (lf 138001058709546) (lf 61029942616103) (lf 61029942616103)) (lf 3539297))) (node (node (node (lf 11074183301) (lf 1116978477548142603) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 8412616103305648078876) (lf 32438747504683) (lf 32438747504683)) (node (lf 981897982089117834) (lf 8412724209487914467392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8523800679) (lf 882806691430170636) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 1116998268757737483) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 8412616112101741101100) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672278) (lf 9150612001129799385178) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3547567) (lf 765702103586127908) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897477251082) (lf 116559775957036) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629402) (lf 9371900851529957670964) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 1130525562327777302) (lf 123710025195727) (lf 123710025195727)) (lf 3522871)) (node (node (lf 2886000675) (lf 117661435084876) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 954868679756480570) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076604459) (lf 16443179088) (lf 61030076604459) (lf 61030076604459)) (lf 3252619))) (node (node (node (lf 1138699) (lf 918833285130780683) (lf 1138699) (lf 1138699)) (node (lf 24741897609229) (lf 9371927859933582409756) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 954873079279550536) (lf 6376005711) (lf 6376005711)) (node (lf 9372063017957162926262) (lf 6272613642368306118676) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1812127763) (lf 1144026464867303500) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 8412679162496524402732) (lf 12282405043) (lf 12282405043)) (node (lf 15101239497) (lf 1130485978969063432) (lf 15101239497) (lf 15101239497)) (node (lf 3260687) (lf 999900283755282474) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397525) (lf 119858847760436) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956087) (lf 900819985864540214) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818464) (lf 138001058627616) (lf 193520556818464) (lf 193520556818464)) (lf 3457353)) (node (node (lf 11611185315) (lf 14362165334) (lf 11611185315) (lf 11611185315)) (node (lf 125908377215173) (lf 112157300195386) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438291503) (lf 16442523728) (lf 69826438291503) (lf 69826438291503)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 15301640199) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 17046683754) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117661570236610) (lf 126450951569466) (lf 117661570236610) (lf 117661570236610)) (node (lf 811059) (lf 999873891047030792) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 1144014370239397942) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 7084369473998944649260) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 9150566957436944203852) (lf 6107603027) (lf 6107603027)) (node (lf 1153058959936684220) (lf 6272613645666841002010) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 117110136283283) (lf 125351439925259) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 864790088797077556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675210) (lf 1130488178260787212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522845) (lf 1071978769453793374) (lf 3522845) (lf 3522845))) (node (node (lf 4228128799) (lf 13690830906) (lf 4228128799) (lf 4228128799)) (node (lf 106115691421857) (lf 7896107283534492270646) (lf 106115691421857) (lf 106115691421857)) (node (lf 55531981545509) (lf 1130500274633703462) (lf 55531981545509) (lf 55531981545509)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 918820095219302428) (lf 2483134469) (lf 2483134469)) (node (lf 12416508041) (lf 9371765730346996776988) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 918839884214009920) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 6272613637970259607564) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 139646432919563) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 7379562415175108132908) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 1026937270387376212) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018081) (lf 747685506053357600) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517546408279781031942) (lf 119857237147676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 9371810779537410097204) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 137998642053140) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 106113677893777) (lf 12885770304) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 8412724203990356328502) (lf 1597507) (lf 1597507)) (node (lf 13208400238713586335782) (lf 138000118448170) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3391851))) (node (node (node (lf 188423) (lf 864785695783780396) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 8412670146501176623132) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 1026926275271098432) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 7231979437793722482700) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 954873077803057163) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 7822338316140471222316) (lf 11879686289) (lf 11879686289)) (node (lf 1827031) (lf 1026943867457142880) (lf 1827031) (lf 1827031)) (node (lf 3227913) (lf 855774096133701668) (lf 3227913) (lf 3227913))) (node (node (lf 119857237680266) (lf 125355869110316) (lf 119857237680266) (lf 119857237680266)) (node (lf 12953559213) (lf 8412697181293080428596) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862863) (lf 1130494776270176282) (lf 140202833862863) (lf 140202833862863)) (lf 3473723)) (node (node (lf 15235063971) (lf 136353133035596) (lf 15235063971) (lf 15235063971)) (node (lf 97926090784102505085681668) (lf 1026926274868150330) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876589) (lf 134706147819630) (lf 876589) (lf 876589)) (lf 3449251))) (node (node (node (lf 614411) (lf 1008905281906409524) (lf 614411) (lf 614411)) (node (lf 3288703013) (lf 1035913683316555804) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 963880278534307912) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 8191075026037589147668) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013707411) (lf 116557561544788) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 981879283881033772) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867253227720) (lf 1103473177297993736) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3195157) (lf 909820590197129258) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186381) (lf 12080463924) (lf 103914386186381) (lf 103914386186381)) (node (lf 140200686117047) (lf 1008906378532044854) (lf 140200686117047) (lf 140200686117047)) (node (lf 17248821409) (lf 1130525562998865952) (lf 17248821409) (lf 17248821409)) (lf 3342667)) (node (node (lf 125905692565667) (lf 14630600794) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 1144030862041055290) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718439) (lf 1130534363252768862) (lf 17114718439) (lf 17114718439)) (lf 11543863340)))) (node (node (node (node (lf 1204363) (lf 868363) (lf 1204363) (lf 1204363)) (node (lf 12282290339) (lf 7527046286976412385308) (lf 12282290339) (lf 12282290339)) (node (lf 126458200178882) (lf 1144050653250650170) (lf 126458200178882) (lf 126458200178882)) (node (lf 2056437) (lf 7010429357724455305228) (lf 2056437) (lf 2056437))) (node (node (lf 112711552966797) (lf 112159514787898) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 8043600165833586163756) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 8486529206778466173004) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 828753601236353050) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117110136283269) (lf 136347495776267) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 1035926877187293236) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 138001058463756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277089) (lf 999903577189777470) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 15435874362) (lf 6375596059) (lf 6375596059)) (node (lf 106115691323553) (lf 918834386655871030) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778560549) (lf 1130514568285077542) (lf 6778560549) (lf 6778560549)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 981870486713761799) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 1116978477548388380) (lf 12416589961) (lf 12416589961)) (node (lf 99739700883462732043010058) (lf 8043744292016778559552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 720652913172807692) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 963875879145439243) (lf 1695919) (lf 1695919)) (node (lf 1369121227842879504) (lf 8043645201829859950636) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117112149942421) (lf 8486529212276024311894) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 909828290536620064) (lf 17248821441) (lf 17248821441))) (node (node (lf 117659959222418) (lf 136349911810076) (lf 117659959222418) (lf 117659959222418)) (node (lf 16711622839) (lf 900818888634728500) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 1130491477466808342) (lf 69825498701911) (lf 69825498701911)) (lf 3391797)) (node (node (lf 105563922071696) (lf 116561655005256) (lf 105563922071696) (lf 105563922071696)) (node (lf 14161584323) (lf 9371972910223507357750) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 1130534359763107882) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3285391))) (node (node (node (lf 9740205138888510980100) (lf 94567328989228) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 8486466129995403804700) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 9371981922920320254016) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130775) (lf 8781559983183671934988) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715081) (lf 981896874993221643) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 8486421102795223040044) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 9371981942711529554020) (lf 14430134423) (lf 14430134423)) (node (lf 3195149) (lf 882806693175001126) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 139649520484396) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 8486529193584326639668) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708973774) (lf 1130507970409906202) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375425)) (node (node (lf 12013887651) (lf 123159530176596) (lf 12013887651) (lf 12013887651)) (node (lf 112713432342723) (lf 954873077803057210) (lf 112713432342723) (lf 112713432342723)) (node (lf 1639368545190641708) (lf 138001460625470) (lf 1639368545190641708) (lf 1639368545190641708)) (lf 3187075))) (node (node (node (lf 1663115) (lf 1116991671687872523) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 7084360466799689891884) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827023) (lf 9371927884122838220872) (lf 1827023) (lf 1827023)) (node (lf 1153058410315284664) (lf 101165002522644) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 1008926169741606923) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 8486529189186280128556) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354475983048) (lf 134702523547656) (lf 136354475983048) (lf 136354475983048)) (node (lf 3277079) (lf 909831590682116158) (lf 3277079) (lf 3277079))) (node (node (lf 103914654638221) (lf 105565330604086) (lf 103914654638221) (lf 103914654638221)) (node (lf 139650863194294) (lf 1116992771199549494) (lf 139650863194294) (lf 139650863194294)) (node (lf 7181475939) (lf 1103473179177041956) (lf 7181475939) (lf 7181475939)) (lf 3260753)) (node (node (lf 15369347237) (lf 126458870415456) (lf 15369347237) (lf 15369347237)) (node (lf 7822338331541218279556) (lf 1008926169741606970) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114718383) (lf 693629116385280008) (lf 17114718383) (lf 17114718383)) (lf 475147))))) (node (node (node (node (node (lf 548869) (lf 13691347020) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 15301689444) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052547) (lf 1026943867054456890) (lf 14430052547) (lf 14430052547)) (node (lf 1949872) (lf 8191210127429340741640) (lf 1949872) (lf 1949872))) (node (node (lf 81000834017446539126980612) (lf 864791188308672523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 8043591158634331406380) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553310987325458780586000) (lf 954875278302806092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056381) (lf 7010456384819777716246) (lf 2056381) (lf 2056381))) (node (node (lf 46732801122323) (lf 1144034160575987723) (lf 46732801122323) (lf 46732801122323)) (node (lf 103915996995733) (lf 1116987273641803820) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558297154224275482) (lf 137997836746760) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 909834889216999492) (lf 3277083) (lf 3277083))) (node (node (lf 8117288054694580748428) (lf 125356540198966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356162593) (lf 8043645207327418089526) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 1130507971080994852) (lf 15369789635) (lf 15369789635)) (lf 3424597))) (node (node (node (lf 1597603) (lf 774704907143184412) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 8412526031313100505116) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 8412616123096857378880) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651))) (node (node (lf 139275) (lf 123154631229498) (lf 139275) (lf 139275)) (node (lf 16040468655) (lf 864785690750566444) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 9371981929517390020684) (lf 14430134419) (lf 14430134419)) (node (lf 9445881521099733975230) (lf 882790194729222170) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7822230220957683957892) (lf 98966515908636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 7822284277342989189172) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305045) (lf 134699570495500) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 999906875724660804) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293663) (lf 112163071557696) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197630113) (lf 954863183674900534) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099004218327990436) (lf 137999850209318) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 85769020735495) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275464) (lf 9150449837458353291292) (lf 101166882275464) (lf 101166882275464)) (node (lf 8043708269824413548682) (lf 981890278997311552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 765688909446594572) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 105560230330375) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 7822320301741961707564) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 1008926170412744794) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 882793494874718240) (lf 3318163) (lf 3318163))) (node (node (lf 50031738707987) (lf 105564659515436) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576115755) (lf 9371864822732938641460) (lf 34638576115755) (lf 34638576115755)) (node (lf 105784551419033653416149022) (lf 138001058545686) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408183)) (node (node (lf 1335331) (lf 136352864600136) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 9372062982216054931510) (lf 14161633475) (lf 14161633475)) (node (lf 1621361843598295112) (lf 1130525564072607792) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3391859))) (node (node (node (lf 13490004101) (lf 98959939239947) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 8486484144393913319452) (lf 26941055131685) (lf 26941055131685)) (node (lf 120960037978252) (lf 9371864833728054919240) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577781975) (lf 828747003763834900) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 1117004865827602443) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 8412670155297269645356) (lf 3959873587) (lf 3959873587)) (node (lf 15101255881) (lf 1144050653250650218) (lf 15101255881) (lf 15101255881)) (node (lf 3162383) (lf 1071957877524906022) (lf 3162383) (lf 3162383))) (node (node (lf 1279039888305635340) (lf 112162266251316) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 69823350956091) (lf 1144013269855191092) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 1130493677161185312) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 55528894341157) (lf 119861129461846) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 954875276826345530) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324303) (lf 1130525565817438282) (lf 69826438324303) (lf 69826438324303)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 136354877866086) (lf 1368103) (lf 1368103)) (node (lf 15503909065) (lf 125351439925306) (lf 15503909065) (lf 15503909065)) (node (lf 974931) (lf 909801896888844296) (lf 974931) (lf 974931))) (node (node (lf 112709673787525) (lf 1026920779927552054) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719399) (lf 810742498040643628) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632368042000) (lf 9150548943038434689100) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007261) (lf 909828289865531414) (lf 2007261) (lf 2007261))) (node (node (lf 10182981046450943836164) (lf 1117015860944044043) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424759956) (lf 8486322028001467220020) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066955) (lf 1103512759717183496) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391773) (lf 111063023288394) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615890572) (lf 139650191573046) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175926222913568) (lf 864791191127326774) (lf 175926222913568) (lf 175926222913568)) (node (lf 1035953273856082082) (lf 1103512761596231716) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 85771235573788) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 8486322014807327686684) (lf 11208532105) (lf 11208532105)) (node (lf 13490495625) (lf 8043699256020504772672) (lf 13490495625) (lf 13490495625)) (node (lf 2056403) (lf 7453178237092054122508) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 9329000506) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 1035922479140782124) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 8486466160781729382484) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249067233) (lf 738678306798600224) (lf 17249067233) (lf 17249067233))) (node (node (lf 47832447049751) (lf 109961632350236) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 8412580087702768582708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 1130500273425743892) (lf 14832803997) (lf 14832803997)) (lf 3244331)) (node (node (lf 10625756950164884652048) (lf 123158187999296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9445602264933595480224) (lf 9371909859828724056118) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808365607) (lf 1130507971483648042) (lf 61029808365607) (lf 61029808365607)) (lf 3391845))) (node (node (node (lf 13221666949) (lf 1144000075715018763) (lf 13221666949) (lf 13221666949)) (node (lf 58827026571307) (lf 8486403079600620503068) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 1008911876761583680) (lf 1679437) (lf 1679437)) (node (lf 8523800663) (lf 909828289194442764) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957257) (lf 1144019866924613643) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 8486403088396713525292) (lf 11879686289) (lf 11879686289)) (node (lf 1540295949585891350) (lf 1117012562409242714) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3383707) (lf 792723701350400036) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 117659287601196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 8412679166894570913844) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140202833862875) (lf 1130534358420930582) (lf 140202833862875) (lf 140202833862875)) (lf 3359035)) (node (node (lf 11208532131) (lf 123158993305676) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 963875879145439290) (lf 55530505183301) (lf 55530505183301)) (node (lf 13355938164155175485482) (lf 138003608961118) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3375481))) (node (node (node (lf 106507) (lf 918833289358835764) (lf 106507) (lf 106507)) (node (lf 3020251173) (lf 1008892085552283676) (lf 3020251173) (lf 3020251173)) (node (lf 7449747535) (lf 9371900862525073948744) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 828750302298767380) (lf 2039929) (lf 2039929))) (node (node (lf 5570224147) (lf 963886874261880843) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 8486466138791496826924) (lf 12148170915) (lf 12148170915)) (node (lf 16711950549) (lf 1130488177992351752) (lf 16711950549) (lf 16711950549)) (node (lf 3293455) (lf 101166479114282) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397517) (lf 123157382692916) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216705591) (lf 918834384642457654) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556703776) (lf 1130507970812559392) (lf 193520556703776) (lf 193520556703776)) (lf 3490121)) (node (node (lf 12148056227) (lf 139652339056726) (lf 12148056227) (lf 12148056227)) (node (lf 117111478853765) (lf 1144026463994478650) (lf 117111478853765) (lf 117111478853765)) (node (lf 13503584176538450182222) (lf 134706147213392) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 10469212171)))) (node (node (node (node (lf 1204357) (lf 15301640203) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 139654620758136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457663258818) (lf 1117019159478976570) (lf 126457663258818) (lf 126457663258818)) (node (lf 679987) (lf 6051198665889813790732) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 105557411708939) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 7379517379178834346028) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 9371927886321861476428) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 828750302701420570) (lf 2089087) (lf 2089087))) (node (node (lf 99516339626117) (lf 1117018059967332363) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 900818886352912436) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1130493675819008012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 130854232637544) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 14362001466) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 900819988146356278) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047258181) (lf 134702523793446) (lf 7047258181) (lf 7047258181)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 954848888546885643) (lf 4630618117) (lf 4630618117)) (node (lf 12416589989) (lf 918820090991296540) (lf 12416589989) (lf 12416589989)) (node (lf 58829979623499) (lf 9371864829330008408128) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 828750301761896460) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 139647305891898) (lf 1695889) (lf 1695889)) (node (lf 35737416622125) (lf 7527136367765052981292) (lf 35737416622125) (lf 35737416622125)) (node (lf 186922681532436) (lf 1144030862041235540) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249018049) (lf 7010528447911373914144) (lf 17249018049) (lf 17249018049))) (node (node (lf 118209782145171) (lf 125354795368476) (lf 118209782145171) (lf 118209782145171)) (node (lf 136901614297269) (lf 7896107282434980642868) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690034775) (lf 134700107366420) (lf 53332690034775) (lf 53332690034775)) (lf 3244337)) (node (node (lf 123705863938193) (lf 136352327729216) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 9371954895824997842998) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 1130525563669954602) (lf 16040911075) (lf 16040911075)) (lf 3441003))) (node (node (node (lf 319495) (lf 918828891312324652) (lf 319495) (lf 319495)) (node (lf 90068884478223274941366282) (lf 8486457122796149047324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448837) (lf 9150611986836148224064) (lf 5436448837) (lf 5436448837)) (node (lf 7986667575) (lf 7453340366678639755276) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 963880277192015879) (lf 9731940489) (lf 9731940489)) (node (lf 1581233) (lf 8043699245025388494892) (lf 1581233) (lf 1581233)) (node (lf 14967038103) (lf 9150612004428334268512) (lf 14967038103) (lf 14967038103)) (node (lf 3260681) (lf 828755801064947750) (lf 3260681) (lf 3260681))) (node (node (lf 981870491076804746) (lf 126455380754476) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559197) (lf 9150566944242804670516) (lf 12953559197) (lf 12953559197)) (node (lf 140202699612375) (lf 1130496975293464602) (lf 140202699612375) (lf 140202699612375)) (lf 3506491)) (node (node (lf 11476983971) (lf 139651667968076) (lf 11476983971) (lf 11476983971)) (node (lf 97926681079912863791333380) (lf 1035933474257109050) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827469) (lf 138004682702958) (lf 827469) (lf 827469)) (lf 3473785))) (node (node (node (lf 1155211) (lf 1026919677798285319) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 1144000075715657756) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695947) (lf 9150548940839411433544) (lf 1695947) (lf 1695947)) (node (lf 25233924200) (lf 720657311219318804) (lf 25233924200) (lf 25233924200))) (node (node (lf 14161191059) (lf 1144030862041055243) (lf 14161191059) (lf 14161191059)) (node (lf 819754100241744018) (lf 9150566939844758159404) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123159665344712) (lf 1130494775062216712) (lf 123159665344712) (lf 123159665344712)) (node (lf 3162391) (lf 7453340386469849055280) (lf 3162391) (lf 3162391))) (node (node (lf 121506572230797) (lf 136351522422836) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200686117039) (lf 1026920777309962294) (lf 140200686117039) (lf 140200686117039)) (node (lf 1153045214564941984) (lf 134700912672800) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178833)) (node (node (lf 125906229436579) (lf 136354072559706) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 981902372551442490) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911055) (lf 134706147213416) (lf 16040911055) (lf 16040911055)) (lf 12080734260)))) (node (node (node (node (lf 1335435) (lf 1138794) (lf 1335435) (lf 1335435)) (node (lf 12282355879) (lf 8043555121041219354652) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 7527172407557188288576) (lf 1646665) (lf 1646665)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267))) (node (node (lf 6346382602072256233604) (lf 116553870163979) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 8412535047308448284716) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1026932872340865100) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 7453250302382673575962) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 810733704834072708) (lf 136348770959466) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091751) (lf 98963160514612) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305051) (lf 1130507969470382092) (lf 15101305051) (lf 15101305051)) (node (lf 3326241) (lf 104460584615998) (lf 3326241) (lf 3326241))) (node (node (lf 4228112407) (lf 868410) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 9150503894947532996662) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134550210374361710628) (lf 134701315129382) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 981870486713761803) (lf 9463472261) (lf 9463472261)) (node (lf 828759099600830600) (lf 1144000075715264540) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385788735498) (lf 8412679173491640680512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007253) (lf 738667311682322444) (lf 2007253) (lf 2007253))) (node (node (lf 113261375783050) (lf 981890277923356683) (lf 113261375783050) (lf 113261375783050)) (node (lf 11215908654132681342992) (lf 8412580083304722071596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832804037) (lf 9371972927815693402198) (lf 14832804037) (lf 14832804037)) (node (lf 3187075) (lf 101165808025632) (lf 3187075) (lf 3187075))) (node (node (lf 14362787991) (lf 139648446742556) (lf 14362787991) (lf 14362787991)) (node (lf 12953526453) (lf 9371846808334429126708) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 1130493676490096662) (lf 53332690001951) (lf 53332690001951)) (lf 3424565)) (node (node (lf 123156108116112) (lf 119860189937736) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235326147) (lf 1035927976967716918) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 138001058758704) (lf 66527500755045) (lf 66527500755045)) (lf 3309935))) (node (node (node (lf 9740205138888510980100) (lf 1116987273641295883) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95669055742090) (lf 963856089278496796) (lf 95669055742090) (lf 95669055742090)) (node (lf 120960038027460) (lf 1116998268758081600) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130743) (lf 5682272796012252938260) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456905) (lf 981896878281670732) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 918828889097732140) (lf 3691421747) (lf 3691421747)) (node (lf 14967038103) (lf 1117018059967381604) (lf 14967038103) (lf 14967038103)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 100067638165556) (lf 18143888236557) (lf 18143888236557)) (node (lf 864795044384964764) (lf 1026919678201331764) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1144037465621479638) (lf 1130514567479771162) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3408193)) (node (node (lf 15235113123) (lf 125358553464916) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853827) (lf 963880277192015930) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 1130525565012131902) (lf 1957999) (lf 1957999)) (lf 3219847))) (node (node (node (lf 1155085) (lf 1116991672963498036) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 7379508371979579588652) (lf 103915460010125) (lf 103915460010125)) (node (lf 1958095) (lf 1026930673317609544) (lf 1958095) (lf 1958095)) (node (lf 2089211) (lf 999900282278887444) (lf 2089211) (lf 2089211))) (node (node (lf 12013756563) (lf 1008926172627337306) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 1026915280154820652) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354475966664) (lf 138001058430984) (lf 136354475966664) (lf 136354475966664)) (node (lf 3293463) (lf 104465953325118) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682637) (lf 112162400469046) (lf 121506840682637) (lf 121506840682637)) (node (lf 139650863194286) (lf 1144014369366425654) (lf 139650863194286) (lf 139650863194286)) (node (lf 7181492323) (lf 1130496975964553252) (lf 7181492323) (lf 7181492323)) (lf 3293521)) (node (node (lf 12148056197) (lf 15033253984) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 1026940568519524410) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144045712428351662) (lf 828753600028393480) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1138746))))))
set_option maxRecDepth 524288 in
private def p28049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c84781e30cfe0d0c19f8ce716ce0bec3a187670fb63cda1a3cff5068e0d8431886250dfa0d9c82481e3212e08b41988b8f21160d0c5e182fb0c8a418a84bcff50d0e18c43128683212d41267fa86870c6218943419049212f0cac5c7908f85ae0eaa824c63120920cd47ba8b8ea0933fd437e861d0c5a41245888b8f06862f0c322908f212b079c2d28bbaa11f0bec831c7430ece1f6c33a50498c3a18b419c85a50bb2315237ec61d0c6218b4312867f178a0cac198822d0b4a176467046f5869a0d3c17582e705c20934379c6f50de6418c6778d5b0def08f411d8d5904ce354a379c2651aba34048478d1f1fea352406b904902de35bc0c990911a66015409886f70dfa1f743de86f30e5204347fb80391b3608bc6c3508f84da09a46c382391b811bd68478d5d212a35bc8148d1f01861bd284ac0cb0deb424c029805b0da21b4c3ee87df0e461bd47fb8d9b021a347c13682691b0e08ac6e0410d80f21a048488d33021a056c0aa509180f21a04848509380f21a04015802d1a3e34cc848c0f302e6055a847c67f211a418c1bf8d5b21170ce419f8b10a0c7423434386850d0219fc03c907b02aa41fc831837f211601fc0c7901b1b7d423615982a52059422e16b86870d0640b468d82b32052418c1d94fdb9fb60dfa844c2e706de0d323f1c7e50fc63f1a843c6f50fbe1b4a842cd570b9a357a7f7c0dd1fdd3d3e7a78ceea1070ad4840c6830c1541fe15a902d1fb63f7a190c67f06420e0a83ec0d7209141ee0798fe2a0c719fc8315079856a40b2833c2e120cd41de02b86ed0e5202c42f5821aa0df095c058901d0e59345e8378d171a3141d63408f771b6541ce3e68726a0e303340638ce8a0df09cc1348d7ea0db1c6c36ac7cd0da941ae3408f771a09415602b90548d7f0154058873902690b0635f8733058141a606a80b0a0cf0bec7d0834ca0cb1f943a7506386fe418619c8382a0bf1a047bb505d81a20334678505b9f8a19ca81fc033010640fc36e50598e5a40fe81f82bc9a2f099c68b505780823dba82ac02d00b5414e0689040a0a31f7c36e504f8092027a826c0572089137e23e84dea0971b9c3ee86daa09301dc01f809ea08f1bac0585045839a085a26fc6810cfe137a821c02304c5137e26f85649feb01e47fa504181621b9c35f8733057940fe3ef8734a07b1f3437d47398df61f3437546c78d8e1ce281dc199033a353281cc07100e6355a81bcd8504ce36b281ac7dd0ded40ce02a802f019640c602d902f81623fc67f886d08e0f1ef4383502d8d0618127f6c6870d0619fc06c8feca00f401c391502b855e0cb2814c16f2029409e3ee8722a04b1f7c3815023850a0a2403d82ab203d4086144901f83a2098a80ec7df0dd1406e33f82a5073a0dfa7f7c6870d0619fc7f750198cfe0dfc05f838508d2405e0d680b11fe21c5a80ac681202701e40aa50118d7e1b4402d500f8cfe0e641bf500d80ae04c4805c21520131bf43de8728a00f1f7436850058e32400e3ef86f4a0030b5c1d94ffb80f63fea7b2c07d1ec93ffe363872a8f6b1f843da4ffd8e5602c436386ee9feb1a047fa4ffb8556097a7fcc0791fe93fde0e682149feb03e40ac4ff3857602c43998ff18fba1b9a7f7c0b501be3fb61d9837e9fd73cf43384fe98d06180a7f3c62d0c4a088c2de4fe584023dd27f1c6811fc301e40ac4f418c8a3d027efc67f1fbb0acc1bf4fdb8d063f6616b860a8e9b1ab42fa86a48d9b1b343a64fa19f421d3a0ecc1d903b618e27ebc7890cea1b2e36587d89fab1b3c7d44fd38c8a3f1c367c6cf0fc53f4616b8fcf8d76182a7e6c34d0c2e141a7e5c09308cd3f2632385c30ce13f1e322869e9f333e643a74fc58fa21cf63f0873c9f871f4433a4fbb8c823eea364c7d30d921d841c446cf8d9e1f3c33a4fc1856a0e227dfc6bf0eee12227dec65309953eee176830e9f73041417e4fb78c761acc33e4fb58c2e0bf27d9c6450ce93ec67b480289f5f06a42b64fad8d9e1d727d5c78709653ea6328869e8e8b1f943a24fa78ad61e963c287e10f493e960d4838a8e7f1cfc1c586c90ec13e8e3f18fa18fca1cea7cfc2df05f91f263e486188f0f1f543c34f9d8cfe19643524f9b8f2e1eac3ab47918fca1e427ccc7e50f9d3e5e364874906391e363f2878c9f2b1f5439f42cb85b60b2c05f4f93804600942c74f9183be0ab412e4f478c5a187c7a34f8f86ae1a5212dc2ab04b53e36154825c9f1714b41f9845e9f1315ac3d3c7d30faa1e9a7c3c63d0b453e16355867c9f0719441b6831a9f03124c2584f7f802e00941fe4f7988fa3de27bec30901ea047a7bdc3c11ea13de626a855c9eef01f423b83c108993dd6320833f06a60c327b9c2bd0e461f743994f71882e199c20a4f6f81ba01aa7b6c7bd0df93dae05d80289ed3074c0ea86389ecf11dc20a4f6588f211327b1c6590cba157a7b0c6030c160a9c7afc481017d3d7629484629eb711ac2454f5981ba10cc035479b8fba1e6a7abc0f102413d5629484669ea719fc60d4f5180fa11dc2234f4f9a0a140c6844f4d8c8208042d44f4b841607dc0144f498a620d7434a4f4786ae3d1629886948f5f1f843d74f438a521a527a0c6731e7f1a7479ec7cf1e771f943f14f398c9219d279bc64b0ce93cd624f84a100513cce173836306953cc60eb82a904513cbe29b84970a09) (ReplayFast.packedGroup 6 0x14c33f8de5019e11b405886eb0f9a1c9c23f85ff0b5642dc8228d9c828f140c0ce8071028e439483a41479b6601ec1548263038e438a0a2c1450286051c1908fed1b9e0acc8768dde9b9f353433f90ed1bbe0e0c1bf8317070a413c6ba900f1b9d3fb686c8fed0566436a7f6cfed00fa1a0423d844b0d0a43a622683bb21d2119a7f6d0d90a060c840a381430cfe43746ed82b307060dfc18b8385209e35c48078dca864305147f690ed1bbe0acc1908dcea1db01c41a48db700f60aa415690e504c6368c6f381c7053637ac029867f019e11ac7fe90eb8b56439e23f85fe9fdb436486d82b30cfe0dfc19085030d0a1a04873807d08f6112c22680bf07760b6c7f68466a1d31a0c05f80db0c15439e6ed82b30642372a86cc503028a01c41a490d900f60aa41568263038e438c872c07b055a098c013868108f61132871c0530cfe37946ce847f019e11b414d90e18bfe437e2d58ffc9bc7353c6f180ed0692053a85ac69921691bc637880b0a1bb35342818d4aa1b71a046ef8f770a06376a86cd0750a0636da842c4c309fd359608690851ac910fe2e6843e94db1a0433f86990a0629b286bc6d50ef542de33f90b6a1ab099c6d750d38dce02c2868d0b9052236ba867d0391aae43360e68ffca1970d245fe50c9a1920a7414f8d9aa19336a414d8de2a18f3ddc6f350c38da2430a7fecffd042d43162f08b7aa187105c20f805e8f8f1f843e38618a1631a0433f90b106c60db460250c18d0219fc5c38c4b06de2f4285ec053217942fe065806380a6018a85ec02f00b536466de82771b2142ee039807520e940c60299030a1730a5c1468dc0a023014c80850b78b7617fa85ac5cd1bcd42ce2b4848ca1631a0433f8bb306ce2dca808d0110dcd42be6e083191a89407600980b1203a1b0280fc07b203d42b615385fe84ef074413b50ab83a20a12854c07704f2097a825d04b0161429e1538602a14b01ec15450a39fe20e3a13bc07b04ee0982850c14313e5427e02980c30106017484cc6d50dbd425e33f9095854a0dfa849c5f71fd142367f180f3031d422e1b38388a10f0a8413150558fce1d463f08750a09f014c0658193035a04c481e871aa0931e043ad86e4a06701dc06d827d209d3fc63e987608553075c15482629fb725d47d6c9e3021224ea7bac79f0d8935fe0588ff100b9354e00b803f031e055a365c6cb0f1134ce322867297871f9c3c9c7e10f251f4e3ea87d2971f1bbc0584b119aba3fd46a447859a8e1d767fa8d5a8e9f1f843c2473585c20bf2086c10d210105566e086870d021a0c1c283af02b20554814802301e6056c68f8d3300de031c01980830dba1f7c39a82bb05160a341318dae8de719fc5588b0906ce2b0a086c2d7021a1bcc37ad08d0cfe0dfa379c2d10dea3574379867f16120d9c16b8ac28deb1bcc31886250cfe3fd437a823106621d3c3ae82cd16120dbc551475d8cfe1d741b1836f18c11d7633f8bc506ce2e3a3a7c62d0c3a1bd411b85a51fea18c431282310662361c6f0875d0e9e16645dd474f8de60ad4173874f06991d7616b82d115851d3e1c486f79f5a1d3a37acff50de618c4312867f06561bd41668b090dee2a8a37ac6310c4a0cac379867f0dea2e3c63086f786de372237ac6310c4a0cac379867f1b920d9c1b18bc48de70b4455844739f8a0bea086c99f0cfe04348468fda858f19fc16b837e849b193c29e869e821b043416386f50e9e1f943ae824d1b8211cc11b8d8707124282239c2c71b91093608682c71aba3fd46a48265124636bc12686f50e9e1f9439d826704d2347c8488d3301ce1bcc1a3c2e105f5043616386f50e9e1f9439d8265062e0b9c37b8347124636bc126810d1b36372411682311b0e099c6e0410d862e0d1c13289231b5e01cc6e4810d04ce09b46e08d1f047a340406d8ff51a9201e43408159205200946b78193206611a405f844d054e376c2398de2924701e4588410d9b9201e41328d8705f608ec11b8d011b82043468f82691b5e0744130410d819a424c7fa8d49212234cc0739055210e04321a3c67f068d1bde18b82c70cfe35741a3d08d07050b1e132867f068e0b1c18b82e706de0d8c4918c610dee355c130802303ae355418c81391a751bde33f892306c209943188bc31eea2d9c37b8b1184c21bf60118fe28def1874316867f212e35fa163c34706c21bd43a787e50e76099434386310c4a1a0c58886fd06ce354c37b80791fea0cac5c783ab058e097c6d646fd868e0d8437e8ff50ded354e30e862d1aa60ce419a8b3305f6078c2d2909e9aa718743168b8f21160bec0f1909496230d1c1b086310c4a2c4237ac6310c4a1bd41b0834706a20b9c588c2e10dee3fd437e83671aa62c44116908b06622e3a588cff500f21a1c30e86810c6218941958b11061e03cc0ac4d538c6218946a9908b1eea0cac5884d538d0e18743188b33171e0cd418646f784ca1a0c6ab807b04be0a841568608868f09341a3904921320d9c6a98d5b0dee08b411b8cef1aaa356402980cd05833fdc16087229aa7354c6ad90a18c3a18b42d2909f171e2eec0f3908aa13f0ce419a8b3303ce315284cc61d0c5a19fc5e2909f1aa6428419a9098a1431a1c30e86310c5a19fc1869098a13f356c84ec683213708dc305509996ce425e0f385a519c10d1e1a3904986de19fc50a4bc38d0e)) (q (ReplayFast.packedGroup 6 0xdfc1c183970eba0cb26a7c3870359017e02f8d4e9acb355c2e5810c800b00148404d55a17243446d548ed8d0e1a1434088ec992f001c6b243719a86413c6b54005800a3fa202fc5cd1a85001600386870d0a1a041538371054e001c34386850d0211fc64b847f000a001c68a8d8b1aaa36f402f4d558cfe0a9c23f85ff0b5600146b9800700a618c43128dbd21c60b2c0668bf706623fd46aa829b219d3456342868100f201dc03e8d1508c61dcc6af4d8b85b242a26bdc29b1b25001615380070d0e1a14340800506e3357403c901502b203cc23f8370800b0a9c00386870d0a1a0423f8005192f3584476c079202a056407983719af602fa002c47f0e5a19fc1538d7308fe17fc2d58c97052e092c003810d00a61a143408f77000a01e403b8d551abe118c2358437113a23b41b890ce800b1a046b9847f1eee19fc15385ff0b56325c14b8073000e014c6de80bf019a017c07080b10dce1f743bb8d8b1b3a37a421380049b1735cc003810d086e3d6c24484271be615a46bc4d73800e032c06180cf1ae6348c8148d60992f001c34386850d02325c8528d5700f240540ac80f308fe42a46bdc0db01c2063a135c07904d5325e64b82a7000e19fc23f85ff0b56438c83a8db51b2636ec03a846b0536109c6de80cd0009325e06180cf208931f600386811abe36cc135d04302b103360cf81a31a9a3fd46b140af81623efc3734007800e03340678dc5015e001c065826a815f02bc00380cd0186033c63e8c969a4b0b2405f4c978d0237146ee8df1208a0d2460085cd1eee379263ec007019e030c06680c11b8a348c153807717fb11fc05f4bf7a1624302536c387218124261a4831916e5001e8408fe921961cb4003477388a6237a381c6810cfe30145fe853d17ed15260cd819d1bbd001e00382c7854a0b1a135c67f054a0dfc1cb901b1ad9051614a8ff6800f001c6ee80070d0219fc0a2846904d61a047bb8deb08e237920a2cdbd033601c400385490e0602bc340867f1eee37c40a28349180242d460241458d023ddc0cd80711bd61dcc83a82a102891dce05786810cfe1a644848773017e0a846da477382821a1c34280db01c241146b9818b02be29b2381c2a721c636846da829b039a373a2a4c19b000e02bc03880530d0219fc23f90c901621b9c3ee86d11bd637c434c8c05069236d413b90bd1b1505363ef8772800f001c340867f029a09aa225c07b054202fa21fc07d0895053e1a488a4829b11f4003c0712196017c0038ddf1b3606747f4867f054e17fc87185ab1bc236bc21382950009017e340846d08d6431a003c19b219602bc03880530d0219fc02f90c901621bb43de879d000e368c6d48699180a24242a483490ad2364c6b482a10023038405f40078d023ddc038819b00a602c437487df0ee602bc33f8007002205341a48c05087e066c03880af0dd21f7c3818349029e03946f1825989b604ea0a6c6ed0f7a1e7437487df0ee6066c057807104b23642008c41f00e2066c02983b50022437c20b40078d023ddc37487df0ee61c0c0cd80af00e219fc0038c7d069230140a6815b1a4a10fe21f8c969a4b35ec6948dd698fb1a047bb86e90fbe1dcc05780710cfe3644692869918fa2f8483a843d085a11446d84d2981c237d25f0c2a121c5017e0cd80af00e2014c340867f054e17fc7bb85ab21c636dc02f8da31b4e364c2138297069202c46028be10dce103c3ee8bf70eee14f4246405f833602bc03880530d020a6c05886e90fbe1dcc00284271bd236ec21e8453069234a445280db017d001602980b10dce1f74368805f000a3ff26dbc19b00e2014c0078db71b46369c2138d9321b20a5c05850e380f6097c870c2d5017d436605780710dce1ba43ee87df0eee1c0c24690b30296159c6b4815b01c206fa6dbc011033601c4029829b1ff9325e34c8de684b31a14340867f1a4a1a642a48485087a325c83a825908c534966f38db7087a09642298d24a19711fc7f440078dce1f7436880069beb0e8c0de4d7b8d061a142bb80af0d0237d46bd8d910ad2432a866c4d706591ce605887390265430e340844d80fa113285bc4811fd142a615180bea08b348c12c8db4a077108c2434dcf80a619fc870400780a6001c02f40af815e36f6340867f08fa09aa6c8c6eb0f9a1c9c6de807b055236a41b090c900a6364415081c904c608540118317063204e46a7472d856242da160c29105363652135c4d50ac9096615090a8815f02bc7f441478056021a0a2c05300f60aa41318d9d004e071c0e8829d1b1202c401786e71ffa1f742d590c2815f1a047bb81451bce01c40298deb019e11ac057828b054e0acc1568dc71bbe36dc0cd826b208102be0a28deb019e014c33f847f028e36dc12c80af033640ec0c88ddf1aea0e0c1bf901b062e0c941c28dc70582368a12cc67f0bfe16ac0a28de708d6033c0388053216e368c14a90cc828f1a0c03d825f017e0b543054145828e0ac4153828b0a0606740a280710d02373c7bb80531bca370c6ce80cf08da073405886e70dd21f743ef87330e5a0af42ea82589b9f051c156850320e9051e342868108fe051c03e8dce828f19fc23f8145028e140c34286831bb637941bf908120360b2c2bb8d711fdb15a445343218596182a0a3c6850d02051c14b832100fa11ec6e7d0e908950c86281819d00e2) (ReplayFast.packedGroup 6 0x22c81490151a42056c03780c704e600d4041408b819a071c00380051a0a08d46ce823b1b1207246ed82c11fea352c02a8319042a1c8c3ee87330c6218941988dc3028204343438683075e35c4068838716d60aec1288265124636ca003c141021a3fd403c86870c3a1a04318862500ea02c411a823b06620c941cb902901ba40540ac828902b605b400b8923062601ac003843b0116345c26f83850372055403a86810cfe067c36e8ff308d211c421c85611b460c6454e46dd81aa031c69144df838a13cc1a2408b800e1a1c14483250c62189419880750d0236546978d1b1b0236ac857803904da072410a8a9d0e5610dc3cf86e3011510ee6a28d131a56345c063903e872f05040728b111b3635bc6e08d87032601d47f4847f0dce3772072c6830d0e0ebc7fa86310c4a0cc403a8141021a2fdc21c843b1fea0c9416082a900f21a040ac80e501e60e5c6b48d671a5a0c640e48039042a004c7ba872a872f1a0403c815901e640540ad819f05823fd4192839701a20e1c80b4397864a36546978d81215e0724805839685533fd469e8d451a7e065406883871fe6099413389231a8502c603a8141021a3fd403c80050d0e18c431286831a0233ec6768403052201540cf83af20ba33c4058838712460aa413283311fe610e4536440380ea40540b6815b20523fd40028cfb19da41c46748ceb052201540cf80330806020c36e87df0dd2137c6834403800a0994134892319f1017e85288c70e5a017a058cff5000a33ec82e8ced19e2067c1c3840319d6039c0028ff519da015403a86810cfe40540ad81ad0e361c743e687bd0df61bb409980b1098e11a423885651a11100e0028cf919f61a1c8488ce9050a09a42e586f2872f039c09841c7800a071c118823319fd093e0128402838f03347fa80050c62189419881c7049e01e434081590046421c0709029028204347fa839705ae214c34284630ddd0e5e1d1823d072d214e03c82a717f91c9e3938bf68dd71bac6a34773800a33fa1cbcbf7000a1a1467b8d0519da0c6421b8463072d071e002824f019a071c1688922875b1dcc5fb41c7819a071c11e83ac8f0b01043c246ef8dde372a3c2c0790d0e1a143408d528ddf2fdc02f8437072e0c646c985cd1b510eb63438683075a03347fa86310c4a0cc40038dcb17ee3fd41928141021a1a1403a8439086e36b46a3819f0dd60e5c23190911b323fdc395879f0dde1bfc058813101ce34b40698d348ee710dc6a386eb072d1c9e21b83968dd70c646cc4397872e2e02192c05500ae35020e3c141021a3fd403c800519ee34146788ced0536065418c81c71a22173467c82a10dfa098a0e3c07500ae00141538d07064a11ac05886eb0f9a1c9c3b9821b038e07341318cf88ee70a9c33f90ea819b42040668233000a08c467f472d88fe1cb2373c1c901aa11ac14780570cfe137c7fe86e70b561f742ff8733055a435415e475d855a17fa1cbc67f072e0d9c5d0421780ae085a381c07b0d0e408412f45498dda02c2066c0cd2101137e2359068872f1a045bd8b73086e2dba1b8c005049d03367f480cd08fe2f820a7d04b010d03360a783711aba067c06684df1a750dc60cd81990a92137c6a4414f829e3fa2127c3971a01053e0a78d651abd053e0a7824f08fe36f415386310c4a0cc4342868106e2037c05f807708c61c0c6ed90db1bba1dcc68f47038d020d2444288a5115e227486e8437063236721cbc23d1b910dc63188625066200143408cf719da34047a78908849f0a9c318862506620014342868119f236bc6d98d931a86037c18c847f017e01dc448888d08c610dc445414f9fd2093c002867f054e0dc4070847f0bfe02fc26f8015072e053c677439781c20e5c207806a829f00143408f4f029e34021cbc6310c4a04fc11e832886e30a9c00286850d060dc40868d5f19de35846a880df08fe02fc26f80771a2a15dc6b18463086e15a44704371854e093c00390390cfe11fc2ff84df0b560dc46d18de71aea37ac02b81cd08d6034c7fe43718d061a1426f8577054e00141b88f4f21b6140c06f83491bca35c47f680be86e31a0c34284df0aee0a9c002868106e20d246808ddd1ade037c2b488ff017d0dc626d8702864b001467880d31a0d093e0028cf9047a36b2003c007052e0a546cd40079af636ba002c00520fe0e5c002824f205a1d7403c82af202a19fc1bf86830d0e0e0c18f83b3036a02fc2408325000e35140d08dc6849f1d7400283970cfe0abc1c1831706fe0e1480d88ed216e1a0403c815901ca40540ad8ff5000e093c82781a11ae9093e69e81971a99001e82f8d73000a0e5c33f82af07060c94852878521021a04429807902b2039480a815b000a19fc1c1831706fe0e14003810d20360dc412a824f05a62512429c0050cfe0dfc003810d192e355c1468255049e356423f82cb05a6214a3c2c005072e19fc1578383063e0dfc02986870d021a0c3ae8079202a05640728d5b076606d405f84690f0a02c4039807518f91e16002867f055e0e0c18b80530dd61f3437d8131000a19fc1578383063e001c3c24d5b8d0201e40ac80e5202a056c002907b0cfe0abc1c18325062e0dfc1c290a500a6406c4768371016e11a40399019016234b401690108ebb00141cb867f055e0e0c18f80071ab50e5e8408005000e18c4312867f054a))) (q (q (ReplayFast.packedGroup 6 0x365624e84c49b270d9c1a74d91840e0c4a6c5c3f309893626335832a9b0f14f42b64d8586a6080418a4d8185be0db418e4d7b8c6616947c38051077a0ff26bac2ed062135ce1f985a69ae31d4c7ca87349adf14d428b4d6d8d721a523d3c7a70ce935ae2c480289ad31a343014d678d76180a6b2c5390a111e5603880751a6212547d587949ac7185c1a84d618d7640026aec2ab06fd356e08c84c49ab316242c380289aaf12c41e584669aab127428a4d538c7a1a526a8c2c521c135362fe85fb036e15da6a5c5fd017d35267f8838a836f06dc05f4d4782360c4a6a2c10902d1350e832870c9a830b841a84d3f83a2097269ec2cd0755059e038806f0352059a69dc7531a6b1f4c33a4d31892a142a697c07701b202fa696c69308bd34ae291851a9a470ee421684149a3f012c0504d1d887e11341dd8f548337066c0cc8d1c8337066c74381a11d49066e0cf819b03463a2268ec19d03363a4268dc52b031d345e01f80a09a2b03e409c4d1381fe054a688c6391ed200a42c3820c9a1b032401b8459010d04060a99013020214520bec17d0d29342601280f501ee1074683c5b70b7218e2682c58f0c71340e29786949a030f141e1863899ff0d6c1864cfb8a52117a066c0cd1df933e6092852f031515562aa86af19ef17ec3514cf3839242f4803821499e3189c30e4cef85da0c32676c43100d533ae23e841c99d311b43b84c978cc61abc2a9867c98fb00ac211845900ba2fde84c808497c31b64391848c970314b434a472186ba0a1a0f5c1cb04ae1c840f54b6f824204a407a830c963f01441fe4b11835e02148288718953b1eec2004a6d85663d7a484d06d035d23fe170834a91db116404248e185f61cf43af838887370e6c34a48c787720ff244ec02707fd2246346860a911b008c10645f38e3a17ca3e6c7cd06f5222e7b4820c828b401c0a248538daa01723f2c3b9082d1f86320863b06891f7e362873a8fbb1a841bf47d586fa0dec33187cd85661a8a3e5c77102a91f2633186a28f8b05f404f47c3856602fa3e0c2b306f5020e04187bd0dbd1efe36a80628f7b1b5402d47bb877e0ef431c47b9833a1dc23d9c46f09111ec61bd837d05661eae35786630aa61a8a3d4c7450e751cbe14682670396416412b47218e421cba3d0c76f0ad50cbe24a83cd09610c9e193862b065d1e7e02b8ffc8f3b0a7483b4797819e40ea3c7c46d21651e26037909e828f01bc0a34005800a3d3a030c05300c10176029805c842b015c10a408780de021a12bc07304ad052e038814a810701bc041421980ae086210dc057043504d602a813482670154099413180aa04c221ec075087902160378084811301bc04447858faa1f223c0c7d50f1d1dae3ea876a8e931f543a4470f8fc21c3a361c7cd0d851dd63e687b28e431f3439047718fba434a3b3c7dd0ee11d963b387648eb31d9c3ac47438ece1d0a38ac7670e291dbe3d587a88edb1eac3cb47698f561e223adc7ab0edd1c4e3d587128e9b1f0c3dc47338f861ec2396c7c30ed91b163f286c48bbb1d6c2ee472b8eb61f02393c75b0f411c8e3ad87808e3b1e7c3df47018f7a1e7237dc7bd0e391b063ef86c08de71f7c3b446198f961862362c7c50c3117763dd85dc80271b1400946c38d86004a360c6c100251bbe1558262828b015c0a2414983220522376c67f0e991bae03d8f908dd301ec7c6425b80f6096a373c63b1f091b762b88f788d5301347be444780fa111a052c0770149028e03b80a28b4b18f42d243118c820c42189c6410625112603e844884c701ec131425d80f6097212fc07b04bd098603d82608d4f19fc35446a58cfe1a92351c67f0d4519f633f86a68a2f1a0428b45198d02146228dc6810a3514563408514814301dc050409f80ee027a2d4c63d0b51169e31e85a6898b18fc262430f8c820c3a18ac64106290c36320830c8c3b18ec33e415380f2054a0abc07902ad1476340851c811710d404545a3800a41aa26fc3c11ecd10ee0228f58887300146834403800a34121d8c0051a050eb60028cfa8753001467c4397800a33da192c00519e50b1e0028cf08583001467642bf800a33ba15dc0051a010aa60028d0c829301c4074815d0291071e35c860a830f3eb458f4185830e1a4c0c2415982b2057c0ae8e2082b338ec0b08e7282ab1ddc245405b80a6016a0a7c291057d04362b085630946146a072c3b10d1a0ea2066cedf06323a3a058c75b0ee9022e163800680bf1f743804007800e372c02f80071b91017e02f80cd202a05b48148075028218c43128ff5000e0cac0868683038e1a1c1d5840317ee10e421b808b214a35546a38055033e02c41178d171b0a34c468e8039018e053a058c1c7000e36fa045c0cd028218c43128ff5000e0cac0868683038e1a1c1d5805f20521a1437584630e4d017e0038dc9019a071c003877300ea050431886251fea0cac08686830d0e0eac5fb8439011642941178d5500be35546df8d6d033e01540688387206e3fca02fc0751fea34f46a282a9070e017a045c0cd0c6218947fa800706561a0c0e3868707561dcc0728ff5028204341d6878500f21a1c342861d0d0218c4316901502b2008c079818f061e035c04e820d0b460fac0354007838e03347fa8005000e34146ed8dc31a9608d411d82c100aa36746c4831903920854395879f0dc6) (ReplayFast.packedGroup 6 0x44960fe85a8a247407c144512183fa169288fc1090f154476504911b8ba2284a3c5c78b096d05960d48164a197192433a849305be432a88cc5d118e9445e32c867c859f0b3c144511586de422482ad0550d3912ce7da84b2a2271744597502d8a5640b26f9c4d91be536fe3288dbe962303145884d0988fe3422536c07714d9434e01a90d29d2b18fc74a48ed819223b2888c2a50021143624b850c98fb032463e510f81a61e3a3c4c02b0f1110f6235843c84f3036c13c50df8066437a858c531216137ae1588deaa21b0db47d44d85867e36120a3c0c3028d357e038868100ea3ddc6af4fbf86b23efa808c6ad20213e763558f9ca21708f4303510980e201cc6a0510788fa135469146cb8d963ce2882c1050601440e30e85bd08fa1354691822d0b4d1f1632d83428f6303643e2439987321ec2880c4810d42158287fc5571b5d3396357867c98d3194c324864f19c9293659c8c6902122932866c66b2199020e015808294db035c5364d1781ae345a87ec0411ead43ee24e8516a1f318e43dd8feb8b1a00a2374c6451fd61a6a21ec3b708a210f20ebc1d70dd1020e0618082a1ef14ac1ae8d6ca1eb073c114427984f243ce025809ea1e314b4262416f82de0282877c495096143b624a8d9a8d9f1b3c34d4b1180662c42875c6c90ced43a60d7900f8e3e1c8c2454fff9ffe085a78ac51302ad3c360c980d10e713bb624a900e8b9b3c5478685cd1dd9438e0d08130a1ab13f429790d4a1c308dc2d250df82c603140424b1182c62c4286ecf8721b718cc262475b8ce21d6c21550d98a5a435624d84c4a1a709cc04350bd8d7215da10ac1c9042941361288f328f171e2c3a18300a01f1b2c258479fa01e001a0e6c1cd0f3d1f8e14a904c88071f8c699408b8116100a831d0630e69242648490bca1a31f4439e8f9ea19f19c4865c6c50f9d43262c285a49e8b19047a2475b8eb61f62863c73d060143061f984fea1731b2c7c050b78d5a1a5285ac6ad1aa5362e24d852d1b1542ce322869aa1630274233505f8392417a857c3671f8d0d961b2834a9f1b1cf417d46b79f1a19da1ebc03100ba0f5c37986d28677197c19d86b691c30b7c470509f86c20cc284cc6f307a9421e10d9009026942061a08124a0ff196c7db50778d3e1e863d087eaa0eb0db47d49071871241ae3b287ec9b7b0d746de4f4586b63d12834c5250d291b9e32c86e6a0bf0a3c3cf505d83920a7410b485390a61dea01fc03f01ae01aa82ccf6b082d413e23f841699ef1ab467b504b8776111a822c6650d49410e0cc80ed026940fe252903b879218e281cc5131ef540de6a48676a05b0d740c58d1b01e63f82814c47b07921122810c1b7200d406e4b88937203304244ef50178276007405f50118bea1984351500b8c8e19c274ac49b0c2319ac31c460f8c1e184474a50078a5615da800c4a31b5614521a1c3430d6d3ff62c28f869b4f16947c380511b4d3fde178811506253fd61ae809d05093fce1f083f10051093e00b824e9fdb0db41c54fe9809602927eaced71dbe17347734fbf80ee01ec10382868ddb19843764f79820a12ca413cf79104d3eae32d861c8d6f1adc30e47698a5238d230cc6190ed212c27cbc53108c523962ed88e49ccf08042d24e1b9cde399c0af8e1a9c33147c70c4f8d8fa21cf439a48579f1a215a7c8d06305f93e362e9885c9c4722547ac83491c453e160fe82829dab094440f4e599cb209b476a4e2380ee01e47118f589cdb1f4439e83469c6b01f403b84629c3301f403c854f0a31225603d88951c32057c0b08e6c9c33225403b807b1c32057471a4f7d817201f433f8383000d23962ea88e49ecf12542594e5f80fa01e42908e5e9ebf1fc43fb810910153a562598e9385fa3a163a1878a99f301dc00e801500f233e40c24e6580ee01ec1424e5f893a146a713c07700f60a1a711ce270632397c74281631c45398e1ac8f5e9c4f01dc03c8e931cc6058c7134e2986aa3d9a44ac07700f601e47148e9502c63992444cf7d112a0d9c4444f7d86c60dbc4684f798baa212a7b3c07700f63d9a7bac07d00f2128c2ab851c90a321442ea887a9ecf0b341424f5f83f20a1a7acc07700f23a467488e1d9c3a39c40b08e389d333e5c3f44e919d223a627a7c07d00f2128c28d4efd8056017484c81469d4b1e143f44db586aa36d2748ce6902c638b270ec15d02be3872747c04b01453a263068613099507760ee81df0c713a1e224844d0a4636ba71dc47f083538861ce837a9beb010c03547e38fc61f3a3d8c7b103892f0e6a48f368a0f2f0c2834df389aa0f1435185b7082d1cc6015845301091cae39587309be301340924deb8b7608a26f4c6b50d29379e38386e10109379686b84889bc701ec15580be9bc31b04369473980aa1ce26efc0510051377635786a29bb7162c6ebc6690c71373e26a8dcb88fa106a6d5c4771b55371e176835b061d3716155837a9b87036c0514dc18ae2145a6dfc36f1fa936f6298809d031d36de2498db69b771dbc3f54db7849a12cc3c3c7870fd136d616683b29b6707e41864db18a4e1a526d7c4a30a2d04a60798152824704a400b81229b5b0fac7c34da98c7636a26d5c3c1082d101604e828887f70fec00d84049b531acc34a4da787760ff26d1c6270b49368629c856c9b3b1f447d9450d8a8614326cdc74f0961)) (q (ReplayFast.packedGroup 6 0x327e29a8c9e9a9b1abc2958d4d0d4549862eb8b40a4bf1aec16583b2a4bb199c31c8feb8b163faa84fc3e908bd13363c68f3b092e150c266869f0256427a92dc3e3098949663a791d6a11f1aec8475257849a34d669a87e8a4ab17444fa47df83ce0b7c3ef525383de07fc01451cb8ba2472a928c2df0ca21e12252c4a50b16478a927c4a51bb549362ea8c54a4972c042ea8cdea493412424352458d5a4912583c5d90ba22c1a7e1c64b1f85491e2ec85d115e949162fa86028e030b6430345498a921c042a347df8cae1f7c8d1524380fa02fa8e3d1c719c1490608d830ea47f44347d191a293cf14e429e89e6987b14e461e523d87a243ba91dc105096d48e61a086e6a46f426c2d25235816e158a79fcf3f0ce9440e2c29102a46703f409e51d78fce475a918c479087d48be10085a6967b129431c4a7f94fe175459e522d822e082c189522b8c3a197427b4fa7879a12147d390eea45310cc12251d78c9e14f48eb522786c2458a912c04b0319488e2928da8a4433fcc7c3521f8c9a31ca90ec5311b51486e8a5921988f2112290bc4a323f5321e2fd8602968b14d433e4ae995d2176c2e98aa295d32e7454cc5d515312b5656a85db0ba62ba256acc870baa2b52540ca81168948560c4818d01b2028a8fec019004e0ff2876c04504852bee8768afa9baf18f42c28dd695f747f42e985d515ad2b6656c8afaa25b080c2d440998a6202648964af795ee333a909c2df0c960c6a908c6450c96191c5e0520f887e11e423d8b4aa01734cc805520d8166071467c520b816e1572904c07900ee0632903c64b0c922e12902c1c50315480e0c4818d01b20712900c2a104b9467e05e855ca00b043c80281ae99530fcc584c3bb08912b8e58485d30baa2b8a584cb090bb632aa1d7d19f195106d60da83aea3ff19a411185850b7947f657a85db19253ee624886171f7130f629e8c3ca167150c8594ad98baa174c56c51fb8b7a47e623f8414a0e3455c1b69070a3ef0fb47fe4fb99f7213128fac3bb1ea12d2e3558b4a9f8b3f1418051f3940e47c62ec895895f7326c2ed8afaa3df176456151ed8b123e1a8f5c36d049947a602380db013d32ee2a18539197515ae242856aa3cf16240f885a4a26f19d40f19136a3cb15fc8e051e38cce18e28f0c1bd2179477e23d8606a3bb06a47f646c98d9219ca8edd14b1ea147662ef82b50c113e267c48d3291c30db447051b3856a46ca7e5c5311f95475e8d6869aa3ab175c64951d385a2071a8e8c5e10c9a1a6a7e1c2df0f8e3f0a57bc5d515ed473e2e98b40a39b174c648513d835244f28e5c5d91611472667085d71955471e2ea8b02a2f3429c8bc51c58bbe181a749ce93096d470e29e869aa383170c33a87d70e6616c28dac5d1236946fe16f86550d8946f616c860aa15b15fc6b5c5e10b6132d62d485a507ee35aa573cae7215a176465a50ad8baa2b9e57385d115d1429e853860a94a342b43054a1b9436175452851bba34609d41c451b78cd20cb25b3ca910baa2d9a599ca7d0baa2cca510ca210ba246da510ca2114e546e60f39173a2e63cda8dbc5d9144546d62ea8abe96bf1744510c5d514412a3e35991ae82d701fc0b54a8b95162a3c2ec8b5ea36706941c74d2585b234928d8c1a912dd46be32f833d0c392a2e2e885d515152d2e32c86a295072a0c2ea8b4aa35b177c30151ab8bbe18228d4c0490149469e15a8606943b174c50e51a583ce468e16f82faa0770f1c81d51a18d16180a8cfc5d30baa2b828cec6b30c05466e1158606950317542e98a80993f069485e4adf856a182a56dcadb193e17642eb8ade993f2bfc2ed8c9ea333176c5294ca9960e176c6544adb8ba617442ea8ada968b2a3c2ed8b44a32f0124050518985be4622642c5d31909465623a9040990b17446425193856a0a028c8c1092283183c8a0517785a245da89ec36d227932662e985d1193146068c08cdea31f174c2e88ca0961b17445864c318ba61744618518d8792163a8c5c1090c1e45aa8c4c1e305f5461e68b8288a30b452c2244fb59686174c5af44b59f6a12d28c1c2d10c1546062eb8ca8a2ff174c618517ba2f62d7c2eb8b44a2fb0f0423b8448a2f7174c2e88b42a2f311ec2ff517783fa0a028bad0330b51335e2e88cd6a2e70b7c2395171856618226a1cd451a8644223cac1090f2945be33f86630c7145b60d489faa25f0d54897516ba26e19d28b4c11300513f167e28676a2cf06a449d4d5b8a5a0fd46ad4d358c8a34d28b2c3631785458e3559116a2c30db45e14f9b9f360d428afc023004a098c05e844ca2bb05046a04d57813a355c33b500ba0162d928adc2df05fd37a631d8de8a147428c33a515985a20a228abc65106da1a728aac105028206328a9c3c90899355e29887d10e9e355a867c57f0c8e433a8a8c3671a663e6447f514f9f3634c28a6c7351f8a34ca8a3c47b055a451a8a5c3c907763e1a8a4c1df03a216928a3c263004e11328a2cfa30d39450e1f58ffca28319d4259c7d10e7a1d3c259513f88e619da89ec73f1f3d44ee81f844ca273042449f5137a18e1f4289ac4a70c7124b6084892c815f03540574c398ba230e2626c5d118993e866a08fa1068d44ce2bf85e10b9d44c61e88f80a25f0b3414450d1a1a23cda896c3f708cd34ee3228d3aa25707f42d351298ea23cca893c36720cd) (ReplayFast.packedGroup 6 0x425a6d7c5a91f0e08ac11b92ce9647080c15082c905ae05ec1f383f925aa3d3c9068daf02264a645918028a5ab0fe41f382c905ae02ec94c837f16460f9c1fc80bb25323dac27e866b026e3624947c231066147b631a8627065536be1fc82d905ae14bc6254b238b1207c410e81e084070b240bd852f0c7a2c8c10181f1047208dc3b98daf1ada47b47c386330b0e1314089921b9ed63d3a8f6cb230b4205ec1f38239046e1dcc31e8daf1ada0b6410181f103c60b5c15a84c301461dcc270908d0cda069425c85710c7235a459382dd0bbe2b8c1d790259f661b3c3e887db0e7a1d9417d838f165136be59181f104060b2416b817b0a5e36bc7c386330b0e13140898f6b204a00a26d7cb2303c60b5c10182d9056a36bc0bd5025a41a3d3e2ff8d689b5f130c05181c52119312e05181c5031d2c8e16482d905ae05ec2d485a507f21624114834500d609120bdc17b038e2c8a554c36715132a245544b23989644b47fe817b0aa216a47e7860b0d161a3496a8df1016a4a5a2a8d2c101450cbe196832b043e0dfa0bdcc4b1f0e189c31a85a905ae0b241158237251e312c7c3862d0c7a35ec8f6912d1ffa16a40f18587056a0b5c5918d6d0a560b6405182c9065e05ec27d8d69217a15442ff432f8a5642340b8832e956b4094369432f834a13ec6d7832f15c60ebc7d987db0eca0e3c9628ab496472c8c6738b271b4e3dac2b14da78a4a3d3a625c4ff0d72182c27f82d705b23a3c6d382c90a563dfc6bd8cbb18964b5c0b8851b2436145a96bc18500f24b62625c3cb25b50cbe96b832f0ebe0e3c6254da78d7214ac31e86950c5a369c84b52b58cce13ea846c18502824ad496e89a3142a25748468978a5bb3ecc3e887db16161d941c4926b12f70d9c4bd52dba5ae2b8a96cc52b017e153485e52d7875e3ecc57dc7d115f62b5296ac1c51be12f968648203118d2c8e57183af1f662c8c54387d115121cf41a38a8097b70fe45ed45cd8b9a2f92969c58903ea1692968d0a5259a16f2967c6350c4e4a3a966c5f904c54b2e05a81c49be3063c0c580f31be14a5e93f92969977013c0924cb9997632e46644f4f9e9e4b26673802898c712042ff4bc7978e318a661c27717a3098c1568606979316242d2408381063802591cb231f661f4439e834717a62f4429c8bc8967b19ac59e4c6998d2330a961c28705120b141314c838416320a8a2c35b031e062c08892c29da30d9c8a283469b5f152c6d74ac39da2394c1368eee956f2b0c2e98ab6a107420c1d64ab595722ad41e68ab69f8f099c1c44ab187ce127c2624a898bb617545f64a879f661f3c79d87d10e7a2aa41b383471f8e2a2429c8a8695532ac42e98aa8a58f099c47f52c58bb6175461a52bf8fa21cf495f52c380f200a2960d29d0c0d48160599204980701f46014b6b8d022daa844c36d06ce2a4a5b5d2990c212c2e3a8873d162a42241a38b0a962b2c548b98b6aa57f2a9c1a38a7ca42f18a490b52bda4ee137a93dc15124f50a86150825e8c23128c30852bba4ee1052086c10d0a314ae694e8604a56f01447c348ed806e23b295ac9a1142625dc4ad908d84a23e82602d08d0315300e1dd802897cb300c1b78bb096b3039c099432f8e7a1d3c197834716b22d3459f83cd168d0cbe5fa8c0517ca0cbc5f752b3a186001a958c3c7088d2df609d832c8b9b2df465d85cd18bd1cfe39f82fa99070d6c64152af856617fa6c0c6511b012f1e60e8363178d3f261b3838a98973f2462552ada09e181a673c525095605445938cd1a432146a593c525187a145c22481511ed51ea68d187a91b01141e33a87cf1e7633445b98b270a0d33461328ae299073d2c94f92ac98cb320c2e98c64995b19a494c863897232df45c840cd978e339c6568cd1086e0332956c111061d2d665a690ef16b14aae24e8c3ca5530cb407ec0fd0c714a9e05a837ea26b19ac89a52a58b4a18d418652a38b4a18d42c3858906264a860888028a53f0bbc178802897b70d6c1f38bdaa5330bcc94c529d816a02dc2ff529b894630f294cc2f500514a5e2ff8606a52b1814949cfdf000d3cfe3228f3e8d9f19143674bdb82364a2a5c8cbdb06de2e42948c4850add32e629e8cb8a51f0dfc1945097a12e001a679c0cf19e54a3661b85d318c14a2e7fb831305de00a260bcc190bc2305a944c2ad2293452413144a78cd6129c17a8638a50f125c2a18fbc964f1a7434d836f164d2dce34e8b730d3535b62958d6c96e7455c1b38b750a722dca7e4cc2b186e0f3461d4eed813a3e5a625cc6318ba30ac61d8c4b1dda3f22942c367069527c61b189a293cf279c4f8854313d14a0e4fc8b878a6e27ba5bec36d06ce2df25c2c7490fd1141e5c28507170d37a62958de8a50303d407b8638a4ff02dc0e24c3d8a4a14525e5c2e105be2dd25e4cbc917a22f2c7d38bcc965b07140c24b27987a2f4a592ce6d1a652c8e5968b2316562c9459385391f4d49f61bf8326a05b06dc05f8091205949ee255851696532cac2a18b289987191c66152798ba6272a220cf5d1a3a11047b25267803a499a93bc6670b7949d61dc8418a48711ec9215273848e37d412044cd8c9e1332938d2110ce1358619f8d60a4df069429a9006a4db494c186526b86da0e22934c5532021499e00a8125241149963f491568a0f193c2a184970a0e1a6a931c0b70ac9)))) (q (q (q (ReplayFast.packedGroup 6 0x387e03b807b1f0922ae05c8fd106f5223e03b8079030a223c4228e231155385e70b859b1c3d4cee05c80bb0bfd4ce60af81aea66f130c200533585a20a0a69ec3551a794cce3469182a6631a4c34683eb08ce16a4997d0330c154cb6013802505ed4cae11182d1048600fc4488288a65314bc1ab90b4a1b714b41f990db1ae534ae01284a902a634aa993c287264b036c05041f58b1207d46b9532386b207e414047c98aae1f22990c0dd1be924a64af8981021224a298fc63b0c7e13ea98ec6890c1504ce07381a102653e363d78f8d0c2a167a98dc5130ab942a685485bca0b7192c82d91a2a633167c30a82fa842f0a3c10b5025819e40922adc55b19ed20d62e98834a62f041434786910c7e19049048f5ea50717f430249e793ce4a0c50153158cd20cc2989c4e3209d423e19f908ea25344a43af519386c63ccc1c4824b23254c4604882889a0718fc1ae8d02a61f135426f43c7878e143c226530d820a1ada44ec01911394c2e02380a4a0cf050c833530993f64c1e2e889fea60b081c864508d8d5642345a548a5914a00a2596c48116594c0e1a2824096c72a3458e825116c506c62b481b0a40b18fc3409204a00b039c0c990049c6f1a4c1424bd7a5660eec003434b86de0b9c1a5491997ae246471b530184e6031c7b952ff8e6e0af207bc0f301ee145a97ec52f0989317619a8cee97af058c71b4b8d98ba2f5c1b78b8ca5f7030c02e52f9855a098a97bc3390446090274bd06b1fd938de71b815d1c5524660b08e9690ff246443081e710fd4bd601083fea5e74a0408f52f181da052a977c35703154bb60ee825ca5d711e4289904aa5cf005c97352e98b424b52973c02507fd4b9606f860aa5c725bc4b5853d12f103e607c813aa5c311dc1e0841ca32b0a348ca493f9372280c0d4893ea5bf0eec90c52dd86aa0b3414046c3807e08fa24cd03d0d8612645ac52db8a3e153c28b52d98a4243fa96bc2b121e91b2e3658f80891311ac24452d580a20832678c34104024b54186868d19e2169296ac6350b494b3e2e6837aa5931ae430152c58cbe0cdc7db52bf8236371a95ec6470bc21a6a95dc6330a2e146c1e492189d4b3a9434f52238d02488a955c35325550cce1998fbaa5570ccc677529b80a2300a913c5572535460629a9227071542e685c8fb28f5319443d44e998ca23a647d4417fa31e46020bec17f02f935fe06a8488956b014c6bf43a1805a03a40ae80cb02962ad402e439587420e5434a50fb8a4243ea94bc361168915b629a856ca51b1ab433e528986c60d3293ec66f09f149ee0848f9e869b0b841a6506d8926132a0d6c0cb035a41b402e524387da3e1a916c6bb05a6182a90dc109096d485617086c4a40b148434a4de19bc20172822c6ad2089476e1738363063545c60ee82629ac30d4c6b0509f8a5a427a89ac35b245942d633f90b4a22f1acc30550d3818e434a7a7c6ab1e9d440e292927aa12f03c409d490981962422846c65b220542160c98b58a04b108c018805c9ed70b440fc824896531abc28f8b288b17162c20a4f4f8cb21a8c15991169e0301040354db386b236ca747c2e116f5399e7c391e71fe5375e1ac86949b5f06ec1bb4d499a9219ca6a5c6af0cfe1a52688c5fb1a9532e61529170989717f43534bfd8d5e19fc6d84b2d854e00421bbc377017d2ca62a7857694a329443014b278b0a399a591c5391f51033631e80cd06b63d3410085a50c5a18d46b6908506252c5603c807724092c2e1ae809d03fa4562066c0cd16161da435c860b05b2429c5fe860296170334283853123ce13fc1f982031f0e18cc26281130052119603b807d08c92aa603c807d0a352a1e6d5845e91a304dc196432b865608b419848a5a53244d2321c07900ee02cc59646018692140c45245cd859217e4303455187e63e1a283c3f722590336066835d05a245dc9448606854319a411191fa8407161c1f38f8682f716a42d2858707f9033606681c702f6080c7fe83e703e2479c1508e5f25910a8610182a10bee46142fc85df1ffa05ec26184b9019a3f3c86481e303e222442c2852f0c7a48540a0837f000e3f8407f86391bae190c33383af0a0e2b8c33a8a87257d0a8606686068407033410186b91f9e18142ef83af15c63cfc5548ab6840703348f388910c7a05ec29780cd1f9e4834305868303e23cd410185a91f0e131431a862702263442101c0cd02f614bc7e781f1098615440c79297016a312a0f8c3f9225903361508203219208dc11581f103c60b647fe8e8f02f60fe41f3858505920b5c15a84b90986173427091fb0c56190c334837d211a06940b88571027e040c6b48b271ed6177c9218601019a428c46881b68c0306943008821036d180685186cf204a2c541708b288b9b13f416b82031ffa05ec26190c9046e08ac0f182d91d1e0b2415a84db038a49f484642a18406432411c82370ee608ac0f881e305b23ff4747817b07f20f9c2c282a105ae0ad4297863d1ada1a5430092770b7a4aec95e847d0c8619a47b592ab022648540c7814101f20694585837d019a32e42e68f00961719d485187d116164a32101c2a104062c8c2c481f1043a0bcc0f04b2385ae0b241018daf164605ec1fc83e70a5e3d3c90d801d0d720b6416b8f61217a069415a8ae3075e3ecc3ed8765071e2ade9628ab69e9f18f46b6868123b6) (ReplayFast.packedGroup 6 0x3eea8d3cd010831456650a852d0ba6275a7ecc68b1fb13d2e25584a91e95379e33186ad0d4900de01b80c502be379c0a54f438d723d0a8a2c6b91b6144e62eb85d1192544b60fd9158a1eb126c24f82a0a1e31ab416492829ccf399c8f38d591fe644b27d1d1a31f46455a844c3f521e1421e1ae8188a1030d640fc8c5c9d9b119c23183bb089939261288eee9c8f009400d811e9c7f01f423c80be852b3b347248e3f04ce391a0e6c295039936461ac82f102223642839c6810a46375e3208dd69a8f0d6c6a350598ba23022823c25106953e667d9836d0fb63cfc3b28f7d8bbe3dd68d383889ebf0f2c85c4f59a286033277ec3e909f93bae31a8627065127c60fe90c890f721ec4f8836d06de2642767c04119d93b367668eeb04da3b3a766c27304d23b32674c0d319d10cce1a983329dab15c47384e9b883e137a74bc3b90051214e018842310a539d65f08e1a9ce71084244451388f2144c2264e7188f24c6a735c6a124c539a622684490a46145a731c4c71a45398686b872a853f11bc14f9046956b1c8c88746bf803601aa18cc427019e11b455a421b8a4e1312006c47f0839002e0cf80550632002c82386bf20e6003410d400b8012002c8434e238436402482140fd81f603f270fc073052e411a6efc7bb1bbd38760178e1b819e0172395c0d50919095e14c82570e5617c21e3c479078d073603981cc9c2f144c7bb4bd38d5a34443044bc7861a3eec0268120972325542ed89d0971b17642eb894a97170b4499149199232386a559ca9515661764562cbbd18b20d8c6094ab38bb22a9e5538b8b06de2f52553c36d06ce2dda413cb8d06da209a26cc4d909a618e254acab3152a2a9c1b78ac4956742245528363156527c643d89f113712e2687a824890f721ec4c74b7997222f1a5bacf3717792b865c4836f17a525ee2eb8ae091eb21cc4f248cba532362245bc94d124a04244a04853819e214c24448a781a21cba44ac0c31df92226023812689131144244488590060a1a43dc97b12f921ce89c897890df0d9c1b68b7490ab24dc2eb893090a3193c90f47a58f4a3d9a3c3c78721dd212e24992590961211606f8839808a01aa413c36716f1206600c80270801201624d91e28feb046c3fa47f78446091a3fac35b0a5e482217bc2d11c3d056617b882b02b200544538077003e008417b91450a62215a17bc8a702b22014711885082b320143fb88a702b2208417b8fd1103220e441388450ffe1fd419a8fba8feb0d6476a87f4908b208472f866f01720dec7ac88851096211445b484b904202e41bd8f591cbe19bc44488459c323dd427c4839914e05644108895104d20d679b8f991e65209e415882690333f444198895113220ac40c8251119520666b0885482b3206440f8158905701dc03d8e62903f01dc03d8e6310ad056640c8805114e007400a811f10e620ac437887b086e056240cc07d00ee1da4231852d103201f403b842d08c1206617b88078cde13fa402c2f9114e0bdc03e801d002a20e472f883502b6047c0ac880711ca427c40c85c51009201e4078807086e207a0acc07d00ee01e40ac8e171d36058c71748359072229c03b8079108a239447a8185106a212a47ac839108a239417c88a7003a005408f8e2310ad211641c82f9114e01dc03c8845030a14bc71184c308ca215a422c8450ba2212a41cc2f705f2229c03b8079002a007409281851ebe20e403c82f900ee005400e8125030a3d7c70e914111e9387617c8015003a049403b8079030a3d7c70b85cb1129385e03e807700f205647354839a28220e2472c52d07e61192453c0b3114e07140df8e2900fa01dc7cb88568e4301dc03d87209007005400f8802915f138415048a78ed2071c168885791ca215a447cfd1037921d674b910c905f3f440e248219cbe01dc010801d002a007c09081250a4a451217bc2f71041200e168820c8c031ab4301434980fa01dc1f58460821b1a0405d807d00f2043217bc0bb0042007400a801f05ee4164275841c85ef4d1432d87c505ee0c9c30e8349268a02cc17b80150f8a02ec0108415038a01dc03c8185003a139484043278d161a3458a42f7817600841a4841509ca1f1405d80210692105417b833d04464cf426d832685ef00741a480bb0042105432d863b003e3df430086b30c3a134c1a086050b6e0bdc31c460186921f1405d8021082a02e4300838109aa4042300d3450f8a005400e81210cb60d2443a8f5f0176008420a807d00f21acc376861d09a6135411882370a3a432420080b30386229c00e813900ee180444788031c2d180603e80791ce239d473086011ce5200e05c837f0166070c03c893f105e39a440183670ffd20be70e882e914f02cc0e1933e86931f149a0834890eb0d047db434989e24d1405981c500ee01e400a801d024a06147af807d10060d2443a82e10fe2229c9a488ae905f057c417434980ee01e400a801d024a06147af887505fa1d0439e87130ebe1fc4409807d035222540b28e730716172c1a488ae90eb01dc03c818500fa21d4415887b269306a444a85cb1ce54d1605d8021268a13a42798414a68b1da49a2534785a218129a2c8e90ba6247a9a1c2d7038d4d061a0907e910b0d9c1b688849c3b4cfc1a48e1ca67f22543f84e1d80ee38743f8533d81721b9c1bf4f858d5a182a711c35d19f1)) (q (ReplayFast.packedGroup 6 0xa2248c669092218dc198812b099d418633482a5054e41828cfc11311493f369268abe86670bb41998fcd01e20cb2847d2a916f93f3692992aa94e332cc5ae919114e13e6e8ab91d924d53d9e04b83fe82870dbc591853902863f32785c353211d3c263fa8f669e0f0d74728c09d0a62062a6dfc5d1172d07361b782e70c8a3cf479b91650fa21f3c3ed8dbf032e1d443a2876508ea0d2c18d908b01a20732727c2e104a2393a3e6c55d0f99393e21b849702863e6c2854e4d89364972102d19f06f507ce1ac84c5273e128424f820503e600a2455c5572001115605b81bc86ef0ddc22a845308a2393222acf0708b2393a1bbce511e161154784437586ea22ac1bb53ad8baa25228d9cdbd23661012143c35d050d4eae12293ab04812116122884504814eae06f806aa7534cb499f50f58c6643d268dc43b007e346a950d33d062529365268b38815f0a44057525f83c6478e168840487a70f4c4dd4139864604e28dcc6651a9944be0f1912e9ef31ab433f8f490c360b442028ff503a20aae13192f905561a92566cacd1e53176492f4a4d949a4502792cf7923c53aa633f8f448f63012c3d84287813a0a1a6eed01f05092e667948f250a063aa2569cb9923722b4a221c54f1bb90b5608b92a0858b027420282c505aa14c40c6921b1dda110c96180231fc103f607e813aa74f078c736539fa73e0c4a6a3c11b1a8e18dc97e53a5892618629d1c11b25f936562908d94a74303b4280814aa73f18dc262539d83f2351a7e3c3631f8e3cca9cdc35d050110161ae8404a733065c0d753978d72375a9cac637061d4e4e28f90bca44b013c9124e898f023a22566cc7f0baa2b329c8c2ab26dd4e3e2eb8be8a1bb0fcc29690dca71b18fc94084bd1f61073e2c481cf0b49051e2298146a7171a24301538999f6345a958d0a50501486e03c80be87671a2434883b285ff486c08482fe9c5f01bc03a8e2ea093143c23c92b0998f19246634b3d88d6114c2439049010d229679a84c489572cf445244a98d0218e425584a900514e1e10e823e9ce711ec22440d581aa39ca3dcc0710f712e0631f8b809e7b3cdc79e9156a70b065c0d08e8aa7071a94596867ca4971ae42948ff38c16118c06d8b00841308249698ff29b8f0cd46e34f678c6e127c25092531a8d328631586350b792c0623190f308bd25ee4bd8ca10bb62c024bdc5d912f52c1e583924a992b0fcc8924c5f999e174c64a4c5798ae174462f4e859d0a3d9a9c0c24b069d3b363498ecca6ff19f43b7937d8a6a3eba97ac9750ba225c27f8c01525e930661b38c18997332e41bf4c1987163fc4699420984123e1a608cc110ba23062081c6350c6604dc0814c25984a1714622537b8ba225d2104cd59041216a2465c0b92532232a815c1ed03f600a2465c66b2056232a998c9db021225b2814c1a91f9134ee4e08c618ba227125adc9df158b17444f14a279a764dc23e4cb5b144e06a459744a389461a4c348868d0aae1f2487f8ac50a2a11ec1e4902902a6008c6f985b72662163a2a5c54b0aed313e62c85d118c131366268c4ea6f34294121429785360a5c76b5377a2ce27fa893c1e3224d4dd68148514a6e705747e442ff9d0a0bfa562c4a321fe344c8b74aa7954e2b126b7c1411add4dc61b3834ca6df18ac31186310c6e45c209ec0fb02794b4631a862b0c6218dc0ee92d0a6db054c28d536b81fe055a9a7c4970a86132a8e1c36f1f512eae2e88baa998f192c3228bae998b33142e88cc6818b06440624d2b8c9a4d3a1d0c1910741201632791c2888b18fc4024357888a34aa0dac357036935fe2378d7e99cf008c67353658fea483290bc633242d38762138e1ca5d3187c9b252638d76498a92dc52d24b507560ea92e8a5f700ac97d4c698cde31a26aac5211aa9156e331855aa5470d6c9514cc383a2330a954c2f525514da632491c099cf005c67352178952485a602c68718091846340861098d3191463453678d5a321a99cc4df08c52e265c4824682df03640b74fb1809a3ec2062c0c52671096e0e8825a873f012c1dd845d07fd0e4e1c9839f0d294d9631386350c5a469a7f5c11902263faa9b1c3eb08bd4d8615786eca2cf459c4da535f9f923fc47d950778a7a41da8b4c3f304063e1c319858925fa356c8b451eb8e920c6a6ddc53d23d636ec7d7535d83a24be22acc55919ed42de33f90b6a6b70d746d45359844a0782835c64f06ce422c835869ea6af0fac8924be597ca3ff2158c2b1048d451631f9144a6ab1ae42948576a6a70fcc7fe53518af617042d851ef8ba247ba9a7c57f0bc216ca080c1010a3141be039906ea66f013c99b534d81c207129a3d32d1a0141a634090689eff083c15a8240824b013c2618f7f024933be19b8ceea4bf1744568510185ce1f1a736ce6d1f65418677585bc849b0d9c12647dd89020acc3509101268e1f741ab807920c2497a3eec2b30fb94d2e3508481255d4d260c981aea68f4bbc1bf51018a4a14ac88053458c6a0bd417992209f131acc9a34483890615047c4534187d616a27e6c7e70ea21e4c7e6533f9a02105299ec01900460482972d2e500d54c8e49c89e1021225ca54ec04b15394c6e2338523089a11823e6c7cd0cf90abe157837a838702cc0e152838bae174c670526386aa481292cc0f302ad487e02380a0a413174c50a51e3866e) (ReplayFast.packedGroup 6 0xc84921862707da16a40ac8e6723ee00949a284e317a20cb411b840a97a308ac205c00d0c0d0cae168933303fa2f4414043218cde13e4032822502b2399c7e8832123424d1421681370cd616a419582370c0e102c957432182b24d1473381371b12009400b8320a3430894032918b885a3ff2876c74f096e2b52860c00d0c053f5e68f80db258112c67eb84b0844f19a42fc82270b79366e7d987d11b362b52849cd35168d2cd661d8a4923162cd2841c4f91eee13548814e6d88c24c6c233847b2341111e04f90332581089611284471392170c508444780ca08942238fd123ce05648419093100e080c0f89299005219bc7365093983e174c61450838cde01941128fd123ce056427f820303e24a6401490830cde13fc1018e6d89fa19ac09b8e6d06c236241988231255939b67d987db0eca39b2841c5c3136524e649c81a913f93f060d4929098d742941204a4f949e31ac8c88b3a9cdb3f049564d358ba625d258fcf87163e169266ac0f1023e01346504cb5a32e0a12650c1590b5216941fc8d5891ff22dc2ea8fda91970f947c344dd82b216a41f28cb4888f0894337806509fe0fcc2968a868643232c1bf42a18a7a3eba112c66f09fa19bc03282251ffa432402885850c7a056420988ff09fe080c24d8b6b088e32b43418bd7254e182c035808a844b3ff486480510b0a19a40ac83210542080c8fd822509ba424c20a42a197ca3ff42c283e505410c8635d815908260c8247fd0c11ff901960ac88ff0d7201943328c998aaa42ca5c8cf9325011a6e7d987db0eca1f443a883671cda4b1c845406591fe01946508fd113621a6c5054065994223fc8e9806514e62e4234dcd350c8a1ae4964860b0bbe0ad434d926f2145309e62985c3184d29ce35c92c922f2492a47fca7311fe1ab433f80651932497468184e3249a2b6a64cca7311fe1ab433f80651a7617142e18cdb1932340c669c5d515f9326647f866f21da13d256fc5d3193929ce841806514e6334c2e18d3b19aa497456f8c99249b4b8484f4adfa10601945398cd30b864a0a539d08311fe1ab456f8a729e73177c8224b5f8ba6274256fc8ff21062d7c9268f390c8e06a43568adf21453ce633286ad00ca3ce2926c8ff21062d7c92692839a76138c92e524d8cca1ab403285c321da3ce665e8f390fb21f6c3b787651fdd2d7e7e8908311fe1ab49264a7394e6460c5af525d8cde13e487688fea49b31548c191b4a35b2bf42ea8cdaa1db1ab40ac855b21673494305508391fe16fc3568065230630f2831c5d70ba23292253cf93094d3fbe7d792971f493f9e2e98a0691ff32844fd8ca11416328c47f8971210235864aa85d5140d23fe4cd872f9f661f6c3b287d10ea20d9c736935f211623fc79f81ab0b921cba651cfd1136132862df8065142216fc0328ca112e6420461e4ca18b7e4aa44ce412b8d7204aa626c51f0d29310e16b8890987b17644ab4a9da1f611e4445c49d0a424db4079851a836b1aec2ef85f70bf23cfc16580bf06c206d23fbc63f0d02127431c458b8116420a26ec63f1e6a32b2268c3cb1f010ece9418ca286e704749264333877247e213ac5bd08fa162a106c45f153a118a095c60b01b61102032c66902b2088c095841100ca0ce416b8333245a09043fb804325320ca4196837309ba103c20980bf26423fbc1d9888a80cb04ac2688065041a25942e28970841b088c1768335041a43348084065a48a134403281eb936217144d2406580ca07ac09584130d720564692860483d713442ef93b11ef9019609584d10cd2088c0328ca1187a136c19883611e7e3ecc3ed876507120a4c3e887510c8a4ebc69d8e6d20c623fc2e2803904ea17240f540658256134411184110cd219bc0ac85df0bee17e461e8f3f06c24acc6269315026e02fc69284dd09fe18fc92e806504863ec48158c42989b04ac2688fb30fa21cf432284110cde056431b82dd25323e4417d810503c64cac27f8c43a1122b6a61ec4d11ef930ae7d884c4984b014487644d1881e04aa248cb170b8a2c6a106c2230cd2310a095c20d1ac246b42688c4d185604ac11186691f661f3c9da8c3d0922177c6508fe7099a11549c98c2489233ecc3e7878d1e7613443228f3f21660d8461284910a3e137c28a53b58a6a1b3c2ef847d1fcd30f67d987cf09a219a49da8ca10b7a133431984df187a30929dac6b902b217dc2fc9020a35b3584626820d02561ae47be91ad27633cfc1b393af933617144c952f78cde13ea93cd27913c53f9e11186691fce32842de861f267d495e2e88a589ac33134106812b038e05642068d24841b088c334815906720b5c91692f70fee010c92b93b126423584106525780860ce4111866908120ccc9d8820c989b05642fa90110dda0de423e8701017d310e1768335275d2cfe59f85c516c12d3e2e88b4e89a330fc2e28c22825713440958c3f0ba2310a095d25709a23134111812aa4af1344627412b9f661f3c3c68f3b0c8a495c402853d06c204aa7beca0b0b8a2722268d3b51f661f6c3b284d106c23df479f44d189a227ac9dbc5d113d913467d987cf0f1a3cec32293090446201429e812b8bbe328498a812b09a14ed650593b38ba22852615cc2b0b8a31628f7d1ef1f994ec601182f316f94ebe19492a7212a49ca955c3df00514aa62cc8e6c8deb1bd4959524d822a))) (q (q (ReplayFast.packedGroup 6 0x2f7463685e91841137632586750fa21d3c8b981e31a7643bc2498cd509ba2a145658ac91523155c8814a858baa09bc5f18835185128ae0328b970baa2a5a50dc2ff143328ac8688a1b02122862515c0651726464451542ff8b8606d45428a911506479c03281b50cde033487882290d5a170c550917303c62a9432586750fb61d943e8875115822b4c5828aaf05fe2be2569c5d51f8e3052560cc5b0baa2b02552c5a50b520b5c7a38c2502f52a865df8a938baa2a82548c5c30b8a46b2542c5c3036a28bc541c9750baa2a32517c1b50b860194517932321a129c68788228945f2e948c88a2e857b170c2e28a70836b06d44f882bc9493036414242bd857a34ea0fbc1f71e6906d652482bd036a4d4c66a4a49857a2b3251fd16502ba4a223f1c1591e9a36147f283e705de0dca17fcf370fb61d943e787450c960d8c41a916523b60e2412a87e303563dca15ec2ff23a60af2222cdd71716439400342bd85fe27c417f844503f20af251ac63f1c990af617f844506b20af23e4c03f048512461a2803f0491111633784fd0b8a0bfc922844505a219bc03281b52666126c333837d154e18fc1a289871b92180432591710cea0a143e7803f0e8a091c107921306360b9c248466186fa2a9c33781c1068a261c75d91730f9111ce33784fc888b48b417fc1b505fe432422284730402080c03292450cde033435c86030bee198243bc6b902b242ca330c37d06be4acc8a24473888a0bfc59390c9036a491433780cd0b0a15440f184e10cc221dc2c28551248a01942398baf16262ecc5bf8ba1146a2a947278bc488e743240f185850aa20194239840b1d1e2a02330c6b918864812222c2ff219208047e8866f05fe491406681b509fa01940ac924506fa19bc1a281c11ffa16142a88fe92192078c1018667082632a49598a83088a4e3416e936b08e6246449f8661147e45945244a838936148428d8d130fed29ee2c2855110ed19865d085db15490bfe17f806514f6198435685f520224d842de8275082637ca53dc5c50b5601944c3864b0e6e19d43e8875114f607360e6899a94f72afc62a904717a90abe33085f50dda404493482af04e9290e5af8a0685ff0bfc03282d71e160cfc6b386010bea0e0a17fcb3f05ae2a2c32586bb0b8a45cc33a87d10ea2491430285df05fe17541378ce10696303a17fcb03155a0dbc79f41b5836a27c40da90c904020bfa30bcb4d22e62ea217fcfd1036a491486482ff03c60194541917317062dc454d869b17510bfe0da8b2705fd12c623986171b3511ce7d9847315010bfe0da92451fa219bc06690c903c63ff41e580651486177c53d8cc705fe45cc4ba84b1217217545424a7ba19216148cd927694870bfc8b9897514862cd459085e9152112c6258917309262d4a521cf3d22e62cca50ccc6d0baa2b1a43bd17315010bfe43b8b7b12ea0bfc51848778baa2a4c53d8a1905ff0b8417f41eb86da3cf40f58fd2836b06d497b473798b233845818c130bd3094441a41b5a48a06d20f5c5e9044906d60f581b505fb4ccc0fc82bd85a22e2c144803f26f1089679b87db0eca3cf423a916124d6065c82941eb9efa06d40f589df05fa0b4491689711f661f6c3b287cf0e8a3cec3e8873d04ca131c11282bd22190bf6032898683d706d417e866f05a248b40f58f3d0bbe181435c84fe85fb17140328dbe857b3cf423a916124d6065c0688293057a1cdc81e82fd10f221dc82042fd9f3e2d646c0422598aa3ecc3e8873d24f6290c8b981e3080a45fa0dac1b505fa471a0dac1b505fa16ac0328225067e3c2c16b83830c0302d41109272844b0194112860115a52cfe2e2806504492b4e55f81cd155918062ea8c55039a303a0dac1b5167e471c03285c515a50bf62e28f28836b18042d58f29167206d417e46018b5617143008a8b05fb019417e82248c0317140daca8b00ca089416f864502b23e4480d81b51acd0bf67d987cf0e8a3cec3e8873d098e0b7c8b982fd1f9a455c8868d811f0606845ac900920b9089654f85d517750196032822523c2180464c5291845e08ec1964601a48a1804101800c9933089464c9290a55b18cc2a7937508854aa61ae8d52a30f461c1215297a66645da948d1e124f93266357866502b23262941c00d19d61a8a937c2a7048d49762c283b923f54786112815923431ab42ad85fd208b46f405f48919a4a22422fec3790bfa411289bc5530aed3e3e89b85a88d7b14ac35e8f8e8737080462e43918b0e16241b9432187220e6a112c065044a0c840e392c902b2399c01286b9214e4684273800ca3430b6420680be915f0d6c6b64321864219bc03280cd044a1ae4305860326860b644578fd98a4e12048f048af8d72294410188ae9943005c1fc8b1f1941335620589c499030d7c8a24c2b88162dae65285db160922be2c288ae959f32042ea8ace963f080c31e81591f0e18cc316862718550c8611286b92306019411286b9214e180c33780cd0642439a205c5d30baa252a190c6691ffa16141118be507ca47ec86486b90c1640cc7fe80510b0a104c31e8159163e2dac68e924a844b01940ac822523ce399c00b832107da3cd42058bd182264bf2205c22500ca0c84921862707da3d342d481591cce005c8f38f3523ee00949a2840b19aa04dc262868b17a23f643058cb9046e0ca2205c22500ca) (ReplayFast.packedGroup 6 0x26499982d10c0e2b4c2fb85cd245a01943378159068a2cc4599c091017d2cc668b85bb048d2b0608f802907be229230bc0990c2e2b045988acf9dda0b448c18ff50c0e477c356875c958302649168b31159e185c1ae806505a207e4582860b0c0e1cbc35685df242219d43e887db0ea21d944138a9b166616fc5604b339826464c62c4b31813206d48e9840f24f92b3e04c861706ba019433782d104822b3c05a80911bba0a22120c2d113e20902567c0990c2e0b441ae80650cde48b430586070d5a177c5988b1d03c6209c5678b650b7e2d82598c09905a2181c0ac85cd0bee02fa567c065159e2c8658f87430fb619d4325864717712c7e1a391a316ed2c769818f3105012c4e2e88986961f474c93e4b0586ba025c896487385a20d644398b8a8c2f02641688f850c2d2bf64f893571549185e04c82d10c0e460c3468617171607e43f192f88c2f02647e891830d1a048c032866f068a026416886070bbe474c0e08af903c6185c032887b1e7d2be6958930290e73cc40fc91868c2f185c49f88731cdd209e4138f3e95bf4ac41214ad385a20a2414281ed25992b3e2df906295430d5465a92dc813302649b386ad02b243c48224a2d9a22379a2e1d34107d636b430590330b0e4c6a258d3671a490bfe32385c2813306d42588ad305fe02645168ae28e5f05643974a2d836a12c456982ff013201949a081e304022d9c8b9898e85ff0564297924307da32843198bd11ab1026617f8acf15a612c40da815901320bc617891350e5f080495140999fa20262178c63505de0bc4910409995a612c404c806505fe48440da81591cce009467386750f9e2adc56c8aa11e761d145408b73145a1cbc862409995a612c40da81591b5a02646ac853126c619bc8414ad385fe2b4c2df8d6095a7255c2ea8a0c904f019455385bf104d12c617f84b1159f1ae4563d2c908fe2942560c5d119c52a6e0328bbd0b7e2f02542d29d0e012a0e271924c945b0db48ab85e10b5a484c4ba44b189622b8c2588fd100ca0bfc90886750f9e2adc56c8745154228b479e836d178617842d681a923b628ea516c6750fb61d940328a2d081640a45bd4a2d945a174c51844b19fa20bfc0da806509622a1439b85bf15062f0239bc73717792a160da82ff09623f440328a8489630564733934107d6009473684478092111a17fc06509620bfc15e4a9587de0f7c94f44b180ca06d425891f71fa22a5216acaaf03fe07bc16a44b1a48a2a6c5608ffd21920f2c0f1820109622b8a560ca9b15b52abe1ad8cff062a045c94f42d586b60b5494f830e954704148764a9fa0b2301a54dcfd1248a06d48a18065152b29fc5428a839506313a542ca8523dd2a363a78f8115a92a167cc8a7e95073cdc3e78f3b15060ad430385df22ae472c39b4a839e6e1f6c3b2926b07121cdc2ec8a9494ff29fc54f85d1154529fe2ea85d91775293602680288ddb0bfc37647e385de4a82376cf0b0b9a0e0a17fc5f51acd0af696786ec83d72a6c2ec8ba2836b07ac15e81b50fc64eb44e242bd836a07ac3f1815905fe0af41008807a546169431a9134857b06d40f582bd0fc701943e4c359171607e41688f310b8b1f2414445c38c92192c5d642ff836a170c03285c505fe07ac40387e31541201e56d85c585fe07ac15e852d07e643742d48115163d13762ed85d316090bfe0da82ff0b8630aa17fc807036a056435c8aaf14e507ae17f81eb036a137459d85bf1672171489283f3149a2a922e2c2ff14fe137617f81eb0cde171429784dd06ba23522e2c1eb036a137456082ff1a75137617f8cd51506171432384dc95070bfc56645c585fe06d456742ff83d606d4032866f0b8a170c17f8975161e2d74541852f019a28ac994933316622a342f48b1c950717142e18b5d1582170c54142ff8b8617140f581b50cde2a1429782ff06ba28ac66d85c30b8a0194337852f06ba28ac5dc864b0cea1f4439e8adf0b8617140328bb905a246242024aa195422dac2e98add186617a45f54a8583d60bfc0da8a8515833254552c2d1266644940fe918305121ab47eb4a858b86171450248d38d720fcc30591751ea90bfe15e81b50b860bfc3258c2b09bb07ac1f990dd020a3e3a17fc5c309b90af62e185c5036a46b20f5c2bd05fe234c0f54a4d8cde2cec2df8a85167123565158d3a91a719bc5428d3a83d70bfc15e826500ca29345c98c6d11a623548c186ad0d7631bc0f58c20945f147c5174a4f996a0a02526c2ff057a06d4032866f149e16fc1688a4d2666090250cc1091d250af617f85c30b8a06d415e835d158228645528b5c95830d742e185c519662a9616881fd080a0a2404b817a943319bc50c8a85819a286e356918294330d742e185c5036a01945dc8cdb0c9619d43e8873d2282468c2e9810503c60b1464e42bd85fe06d4032866f057a4ccc168824183fa45dc79882411f9e0d1217fca1b14fe0bfc50c8a1b0cde34ec56080cc945f189c9564a199432286e50d85c3036a2a0a50dc2ff145e286c3378fd1150a2a940664ac18d720564557d2c90c1617ec6924aa5a2e6078c2d286270aaa21da542c5c30b8a06d457e8cdb181a17a46134a2ba16a033250dc5c3036a13760328aa085ff0bfc53f82ff143628ac8b981e300ca19bc69d81b5019a16a42d291e721e21ab41e5857904523f0c55284dd158e)) (q (ReplayFast.packedGroup 6 0x19bc4e5828311a6016448483450a5e0bfc04c867113862b342bf8d3b0bd203348f390f1162e45cc1148b7303c621122f4c5e912912b3617f80990ce21f4439e8ad112ea17648b98f9f18fe078c08290db19a924261618acc80b30a0c29789cb05fe19bc02c89b5136615fc8e085df121235a45154909936a23562e889b080b3272c5bf866f11aa0d145748b4f0afe0a0c297815b13960bfc04c86710fb61d943eb87330e5a1f4439e85b5041e17444b891a316e6078c1e5842b09fa01642b3823f056a0e241c7836b1211235614189cb11a92bb62ea8aec969f2ba4469828313960bfc04c86710fa21cf43378b4f068a2dec06681f123ce43c413082291dde4eac8c48b62969f0b0c2e88cd295d3234c14189cb0cde23541a2897522e647c40f18a07019a16940f8858914e329c49d548d59e12046c93a92fc8587080416148d391a60a0c1ae852f0cde2352469c28306ba14bc4e582ff013219c433788d316d60d141688a2b15d215fc5bb8b4f26d217844bc8b838cfe1ab46814b778fa21cf48d181e316ee13f2574c52f0cde0d745158b7a91a70a0c1ae89cb05fe026433887d10e7a19bc1688b6b068a25d48d181e30d870a041448f310d8520d61f985a885070a0c41a866f14fe2ba446984fc94fb175453e4835906a272c5bfc20308312dee2e88a0496e71f4439e87cf1f7246fa54cc5d315310e466b988e507212dc66ac85a487230e4486d48358506272c41a91b501320bfc590c6710fa21d44556c5d1147f2554826899a941b17545564835a3e60a0e4e5866f05a20a0c99981fd05121f2424842838cde13f414185b39626262a141c66f1a762dc41a282d113960bfc04c8a0d16e60a0c0f185d1164225c2141c6710fa21d4414190d10ba2266c51f89b0850719c416887d70e6625cc2bf85b3041e08fc01f82830496444c41a89608b671ae48d585b296ef0a248a2803f0ee52dce2e88936941b1ae404c86710fae1ccc5038a0d23564d425b8c66f16d713f4222c2d106b218fc35c85271a960df4222860896cf24e42e98c328c2f18dc30b48d39582234a5b2c6af226d2d761519060858b0d741624b538d7218225a6c64f269d188e31192d0959f18cc56741b181a606c2161c2c303ef1fd40fb4b43804a339a59fc6851809232e2c388ca967701c4717413d864604f259cc49f24b52cd634392c2893303bc24c4b31851e4c02587c0531bc12be61768bc695d7065c674400b8536002a567c3c91cd106c60cb81b0958323948b44aaf99062aba4e5c081039a19bc1a289cb23ee2b04575898b0ba617445678b9a95d747dc56081cd15a619bc8b981e306ba0b4457c4ad392ea2a2c2e985d116862b3e1f490b0953b3f1c6074a31928241344b049cb810218fc0e6866f068a02646e984fd21ee2b0415e80cc810307343378345013202040918e8109f23f6c8e9888b8baa22da040c1cd0cde0d1404c808109da070475f91f70ebb4ddc2e883ef926e45b44d840818cde13f40e683ef0cde0d1404c85270102374c35c870186be354a040c08107de11262e885d512a902060e683ef0cde0d1404c89750cee47cc3e89353219207c439e81e3014a25648d18e53146202045ce43ef8cde474c27e4303808e119a161c7f517b5088611082c3047d0b3e04a82ce85fb026c0278466848318dc181875c8253222c22481291539073617e840f039a090458743cf87a20f3c4e542fd85fa0732120c1cd06b207e412082d115be00fc1444241839a09040e6908103f20264922837d07de0fa46a384ed03820b4430385df10f63d0449f8ec487df07340fc8359171620ac16890a507de461a0e6cb271fa207341768669066a088c19487010b9b17341bf47018cd2088c19685f5202217f4866847d0e02405a560d2451581128631b84a1093e494c1884ac186fa02645598f028ddb0db478141cd8dda16ac92291ef14fe073439bc5d123e107360e68736817302e41bf4a9b85da19a419a8223065a190409b924f24a51d7692d86168cc30dcc92983148c2f0bbc1b99089253d0fbe9ce8d471fee0bbc1f792aa86a732dc5fa8c3b209a2baa105d0d122e604140f192fd0c66169a0fbc11b1a8e4bf410581f6867f178479e427d84fa370a120c33f06a619040fc82cd1b664b44140416b8cea428c3e882b50e1e05ac14441b587da449204cc1b502b2026430b824106b219840f9c52f023607cc1f783df03f24a2a330c09904820d64330861700ca1d7433f86ad170221ca3aec065036a026430b866104820b445c58873213e181c8ef875c904f0fb42d442418cc2185c04c81b500ca19bc0ac82d1245a4ccc305860704822c7435681fb03da3cd41a28ac1104e044c97e843325ae091a413c1b501324ccc168866f00ca19849168b1d03da181c0ac86170c16090435681fb15822b3c345921103c6177c81583df114a041433a88270fa22a6c39e915b21252b0694e868b0d062b047c98ad325f2293a569c63f09c60fa433692811149198630b8099036a47dc922806505a2474c56983e91fa2181c85885df038219840fc837d10f63cfc49f8ec11d5a166c5054661836a2b4c04c82d10c2e056429683e908ce026c8588065248a138c66393331fa2474c8fb866f15f2078c0f68661114a1744082916b12e92b4e04c82d10c2e18fc999860715a62cc40fc8b8b15be4b449ce8d169663) (ReplayFast.packedGroup 6 0x88417f8353089219bc1a28059013218048f3866f068a192c33887d10e7a07c427184e103823afc2f2893923460cfc0f18a71127d11261a980990c9619c43e8873d0442112486481e3234629f2224c66f068a026411082ff06a6192c33887d70e661f4402c85cb0c021cf427184e103823afc49f844903e216a49d583f3041e34ac5b345cba3ce19bc1a2864b0ce21f4439e90f10452172c300c12311163a022e5c1f109c64eac224c1e32346258a1a9c2210cde07f44f8844885ff088417f8f370fa21d3c1a9835b04023d342d283cb0c6a48ec189435386a63cdc3e78f3b0cde0164110849123ce098404c83451dde17542e485cb22ae3c5c787807d229611ec22691850a4a141c014815121fe25721a9c2210cde124442242ff844219bc248835304020b0c2d2863505fe13421a9c6011e6e1f443a8866f00b2088424891e704c202641a28eef06a6156c2e58f0f00fa46148a58507089a2a440144353813219bc066837d09c61bb41a946018442180410082c30b4a22ec45746018cde0164110849123ce098404c83451dde18040f88ac10406369c7a885cb1e1d18065e68251157112460fe89f1100e112699982e6871f1ab47544221889208840fc88d51e6e1f6c3b287d10ea24ccc8c9880a8443174479b87d10e7a0884256838f20363e7c4b8438f8ba2235404c82d11f0a2d7c20281e31f32416c5b042e785a22c72167c67f0d5a375a110c2210ba2277a110c22105ce3cdc3e88751059e2ab2173d1ef059f073424887c8844308848f780990c962c82110c0990c9619c43ed87650fa21cf41108c390ba22d248d18f9f03c6041480d91b31909088602c80990c9619c43ed87650fa21cf4337834505ce124430085d116be25c424d863f2666468c7cf81e3020a0b3c84484e100d60fbc3b9838f01020ad4333822122e20a02300c2e70922026436186cb00b2199c24d863f013219bc1a282d11fea18046e991708d971744999866f068a192c33887d10ea20b440408ff503c6092c82d8f3316351b0e2e88b5e8923138c02c42e781320164271864b0ce21f4439e82e7266619bc168849105110b9e0f185d1163e2cba040c2d10d85016604089ed12120b9c100808100b2278c36583cb0b5125f660785d717d92426040898b0cde016427d808112ea016404c864b0ce21f4439e91a303c60b9c337834509f216a486486b9179248a4853822885cf02048f9866f00b20b9a040c0590cde020427d48079f7e201a457c63503e513461ad8a2b226a14c40bd42f184024d02173d1d309f10af615182288103016433784f923a60a0c04085d30ba217544e689eb26ae253a040c08100b20af40e68f370fa21d3c04c82f109a2124c79b87d10c96202c1739101219e15f4502480b8ba2266a178c2f124f23e644f286ad26ce460c2e18ae685e3202c1788b5a89a313447a642ff84024d0456a42bd857a19bc0408f370fa21d4402c809909f2474c17f857d0afe22bc48490c903c6416c51849099e6e1f443a88a3e915f17544ab42ff89263f0c172c5d512810af604082e500b23e6415e89e485cb19bc0408f370fa21cf402c84f923a63e644f0894d12d227942bf91a30bb23f0c0f189df092e4d042d28a2f13b5020602c866f09f602044be41f3a26a4a8a040c05903e6020433784f9013207341a28dd31ba243dc8c591ee83e7481c04c86710fa2016417291d303e60bfc1008f4d26820f2c54685d3185917a632088ae85ff0b948e991ee83e7026402c866f068a26cc2bf91ef23ce07cc4d490cb12c50b9602c927c84172bf4104cfbf1b2208220f9cabb179e0984724405983e6262c02c820b07da44940f982838baa250a105c1f313162c4c0f9c059050607cc1f682c3224a082c5608a8083e70a0c02c89cb01320b942f48909236a0bfc1ae936503e62a4c1f48c30952714bc33885d1165e2a5c6294909936a17a6141805913960bfc04c86710bd22a745668b7b121215fc2978a92959b24244e14a9d8bd20b94141805913960bfc1ae936503e610b429780990ce217445698a05152f15fc5b94a9396e62b4a2f4c28300b2272c17f80990ce21f6c3b287d10ea21cf42f48909138625d48f891a3153a2bfa4e1cf09274524261f48ada8bd30b94141805913960bfc04c86710fb61d943e8873d06ba4d940f9897523463e7c0f181052366133e50385d713a507ce1ae81f28507016404c828307da449426785e9108b17544a345e98cde13b40e083ed1e9a16a41a281e31d7e45cc2f2d1b1124d133e04c8059050619bc27681c126ee3afc1a28201104d0a0e26782830891133e503828323e10b9627680588507133c33780991396016414182e5068a13b40e085e387de3afa267c5d105050b9646a81f906b20bfc2e889370ba6274429683e9273e041427683ef02d50b8e2bf85e30b610a0e14180990cde0d148e981c126ee3afa141c9b5088a4ddc8b2899e80b30a0c29780990cde01641718b971a760b0c1a28909152e033487891e7159a2db2171c9cb0506016442285e913862dfc17f80990ce22c3493a857f0a5e1f3c3c687d70e661f4439e8fb90f8e0b941718bab26d23ef42da84cf0bca068480649c380b2262a2f4c0590506272c5df85e913862a4a566c25d1c91270e29789098cde234e1ae8a2a908b0a0c33782c316d629fa2f4cbb90ba22efa02cc059134a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc36020820103f22b6a020c0410172190418686311ad90b5635a85ca854702f41c040b980823f4405c82d5162a14c440f40b9854607e405c42a38cc20f841b9919d05450f861f08f4c8cc319846d98b8b0c461f22330cfd10082198406680a48cc33edc45d862b2481157e60b8c1c86e73f44020855f06e614c458a82d50772117a1b9c04106e6207c16a437388fe009c6f583731f6e18ac32d830f253a17fc767926e86e7009c97c8b8b06e5157e03e83c105a911162e88cce8813302c6288363176d0dce7e88059075d0cfe00d802700fa12a421f43158ca21a748f587e8857b4c9c140424584920af4122425190c2094445940a580b22c1a020c041014a13cc8e982a304024a92151cb0704e33f4402c40a59fa2029410081f9054607fc0f782611f6e189432d8a85013e09c2164c87b06fa07042af89e7108a3b0c778825126ed09c643d837d03822b6c3ae8da91c723adc291827110890a8e16480a484532e3415140a5814a010418687e304521b0a151c37d03820c52114c067049209141518229081e18ac7db84f8862b0fbc75d40a58082029427882c99fa207e44454143940206a44db41299cbe050a052c30d0c6a0c54261922f014a02e61688c6b1715029618a84c10986029483e8924814b0c54020830d05de029405980b506e609142048228814b0c5426084c3008213b418682ef023a3fdc04f8467048a092416482290812198409481428083029405c804101be071a05cc33f10563f4419f837d016606f44848015003a02e4090433f9ed60cfc187862b1f6e111219fc445014a1ad42e584e9067e3edc315830d03fe048401284188ddb1a0462644459fa2222a19fcfd1014a1114052852701720c543768201067e2b6a05cc4c3014a13bc27085271fa20df435c805916f202e415d8d52817302943908ada814b3f440e080a50172242441081438ff2204c41287ff0fe2050c407490980ee01e443d8e910fe1029648480a48c2f0df40e0887b108a3a442ea893a814b22ec49681ef040207fc30b80a516722b6a445c0590c95029649681ef03fe185c01284c3098224e4052888b1eee117a49cc4c1098624b41008924925b0c5426184c10b5224b401f8924925b0c5426185a9098224948f48248924b119c56d490983f23dac020803f11ab037c14448bb89ee13fc32e8fb6915f24e44d9464b8c96284a452ca130ba62752445c3570a46043401448858ba22822422c943124a25144a9895102862572020cdf500d6010418a480b99ae33623fac5031c211f5601284008e43137c67d4617a53e185a376d39509891b2e012801b02411b0e5b783148cfb02d40df4667814202d48b8464b8baa256a19fc4c307c60cfa10bc1c91662085a30bc373061d18066e58e3b16950e0e05e83828bcb0c34187804d1ead178e0279337004a04822e5c65b068218722e2cd5925323a5222accfb089a3d9422a935483eb436c47283f30a5a2ac42338049114a07d404f80b7089a3e2a2cfc66508850bfe24e82ff0776146a2abc6470c923102299cefd1b290d9632491e484ab09541b244d18cca4a32267c2d10446171213ac665044640442fa827489234dc49b98734889301ec03b888505090dae3908d51262202fa18ec9f1154905ee582817a82cb3ebc6b78164825f0dac097831c86a70fcc6ca412b82563d8219fc617061d0bfe24e8cd121f50b9e340851f272d0b0e1be8dc8844324b44d4416b8232044c6ac40818c52339202cc059131602040b582210506016454c42838d721da492581c72592429c16c847b017d08868e9816a84170804178839109fd05ae0b5805904164ccc02c8081013219bc110834503820b9c4f885d10bc508860fe8b12841707341058b12810302040b5c0590505020602c866f09222c4a02cc22100b20bfc04080990c9619c43ed87650f9e3cec35c8f9b142a325c2a987d481030164110808105fe026432586710fb61d943ec876f26ee45948b0838b06c228ec6048a151f5e198c3568b44810305ac0e680810132192c11086710fa21ebc02c866f06b60b0c19f82010b4a3d3431a83cb09a20c4c1788aa2867f088404091f28587026424d82c3140e270c1e587f502360b0c1ad8adb1ab60f8c94581e30b3e15ec61e416b8102026432582210ce21f6c3b287d10ea21cf44ba82df05f626d44ac8fc7133d020604c864b044219c43ed87650f9e3cec3e8875100b24ccc17f8353067e19040e681f90416464c040816b0d72133c7a18f9b1ea509065c8812082d707e499982d10512399404c864b0ce21f6c3b2937722c20e2c1b08a150cc61ab41678a2d0cfa02542ab853281030cfc0e681f906a60bfc02c933305a239943258221088a4ddc22485cb09c602041208313020a45840b58a768b970164325822105fe0d4c19f81cd088a4ddc224820b013219c43ed87651fda4722224c49b1716190404c86710fb61d9433f866303ba0e2c1b092f91bcd0d4e17f933305a2026432582210ce21f6c3b287d10ea219bc248833f03f210148c9897c867f0bfc99980990c96088433887d10e7a19bc4ba91a303c60b9c9228f9914290bfe4da822185fe0cfc11081cd041601641a9866f0baa174c4a582f109fe1da45398529038e325c2ad911116c90d4e10083910815082e10587c8867f0bfc1a980990cde0d14110833f2192078c53d8600867f) (ReplayFast.packedGroup 6 0x13e052866b066a023c3208d7518ba1a1c349804f048107ce05283352102023c1788283117507c608b80a52102007c5838117014a0734047908105e229cc27a41cd822e029404781f121020732027c04f060507c6100839083b71a4c2558029231a0efc22f41179436045c10081cc822f045c0e6c01f160d045e047839105e20a0c27f4111845e045c035404180820bb4105832d06161792047c111039a01045478111039a0104840808f022207340209081003e33c41d741cd8222076c0e68db283b7007c91c83ae824311ec3514115969608147ce411182220cd405281cd02420cd4052811103f20d6418982d1022907365c590f126dd0486088833510e504762e98a1282230d040884115859e060c1444111803e0eba05cc89d0f76163a033c067136d023e00f897a80cf26841b1898c803f007c8408270803f073400f8067040209c419a808f07220bc41768cff14e622ea047c01f1e9a09c400f80670cde080419a8d75009e0bb4158839107361a3467f8121003a023c2ad9044811f08041c882f109f5019e00f8f4d003e080413883351aea013c04782ed19fe3f44033812101e2368c1974067803e080413883351aea013c08a80670b49023e00f8f4d04e20bb400f839b0d0e190433287bb04020cd46ba804f19fe023c1fe8121003a03c419680b9046601a45e940b989620922047c641009e045425e863900cf215c6ac401f839a09c417681f11fa22b6c16c8067011e007c01080bb0b1e1bd474a408f8172045408e808f0a5a4afc33582ed0222009c1f181f308ce111c62e4117a54e0ca2088c66b05da3f44014926d043a1a3465c832881732ce41f0408f8a5a4afc33582ed0c8219fc2fe86ad0ab6076c2538b81227602fc69284631a5a41f404783e30052494c9c3406784e20b6456d806503e204440338dc7071e17a408b822909ce01ac15440678ed214a41768fd10c82019c05c84d90d964cf41648454822309c416c8adb05da07c47e8820d1b8e0d6c0888531162a49b420388ba841b0b6456d827100ca07c403388ba817319ac17686411f760f84343903f0419019e1ab866b05da1904542806701720c141ee40b98c820c42033c01900ce0aa405c43dd96020bb4320809f08ce0f741f0933d05923dda1f0c6411f7635d434384a724a50d5e33582ed0c8219fc356855b094e2be434984a322763fca16ccadb05b20d5c13881f1257e0f84539436599c233741b28cbe87c31da41efc665070315541bccd25038d0d5e56d82d9150611ca0f9c641023a04540f942d995b63f4493e86b90ed2071c96482d91a2229cc5288f4508f64a4a114c2d904510c46342869304823eea05cc40701710c1e115860484170bb467f820a860b01f40598b0084170bb41948fd11aea425410542c986ae163c30842b18cca0de410f832884170cb487e823e83e71a4c34381f30b1e00a431c84bd08c907ce1f1903b1a5907c67e8833500b1076e29084e3115502960ed80a5040216943168b2703e21f220edcfd100820d04052820100b22de42d2863523ce2c9c1be826103e6076c53983ae83e708040f991350e5e01dc361886083b701041a08fd100b20ebc0208341041602960ed91d30149076e7e880410682016450b8fd100820d0402c880b03b63f44020834100b20b2405281f906b20b445c5828904960ac404e817e8563016415840a59fa201041a080a485933f44020834100b230420edcfd100820d040ed42b1927a26348949028849f10244378ae084534a745a94209a31e337a0f8c201268219041ac8209224a448496983f10c66189c96186670579076e02c8c5682a712042b24143828624f2094ce3b0c050106020835906b61a4c34683e103b6054c094860b1ad20b648bc8b0082a708042d28635062104a60f8804106b20d6c1148fe903b60f847e886930252093c16484f31f6e10cc31482b103de4a6c9b681530c2d0b267e8804106b20292158c31105de0912094c3e103e213c402081db09c619b41ad84ed04520f7c343864102522a5425083110c7207bc2c741f184520f84020868d070207c41fd91fd040209120f8c0410d1a0f84114838105620d641ad8fe903b63f441be86930d0e19040f88ff1113a4b9c250824524020c1494d8ddf26da054c2f1865d09de070443d82c91d2224aa0f8c20103e20c1a2f1c0411fa20d6444542b18c0a0ac45c4422980820d6c34683590d260f84114860b08ce0b6483e9033013e0064122422980820d6c7e8835907c23d343468ac704510f4e81981c6861b26f41e989c083b701041ad81db0616178c1f0866106191b0e72c8ef28cc3130c0ed45e383b6013c020830b07c20d6c346830709b3130c2f14307a3ce46f4035824483b701041858fd106b216a418381db09e602920edc04106b6076c99e830b07c21a348de8f0104890c1e020835b03b64cf418583e1117610c41224229956608a20edc04106160f84343868d0c8204740ed84ed09de138433691bd275601ac12284bb03b1076e020830b0b520d647e881db09e202920edc0410d1a0c2c8de811d060e0f843438641275601ac122802703b6139420c41db83b6136427e43e180821a342e58fd106b22c9c0524381808a4b92186d33d0866091215dcc031eb902e62c784d880833f4405c864100b21ae41be8041061a3d0c3128fb716f20aec1b9c2390c15)) (q (ReplayFast.packedGroup 6 0x39442028141224d183e3c38b228beb0ce46da45f3958621822f4c53d0f4220122f2c01f12e9178e2618cba880312e420045cb94da1f722e4cf0f08a6394a2e2c1e31efd170e8ff80588b7f194418d8b851f5116c63a7873d060d0f3e2d883cf184648b42df8ac8879f16fc56483cf143631e22dfc5d518e90f3e5ef83cf10a20b841b385bf1da21a740f187e70fda1d443b28491250a422c525824b056a099c9cd8ac88b7f0f3c63985e118e916f61b385bf183245442ec8f4108061b240688197232916c600f8b36879f0f3c88c8c708b4f1c0c7fa43cf879e16148908b950b4e17d463c865118ea177c5648bdf208e0dbc82a45a7803e2cdc2d38c77013216c488c8c7123fe416c5ca45b198ea078c86485b08b4f31d42d385b18ba231c22d3c5a718f21f14611865b003e2cdc2c289f123fe16f45648b95041e0b7c7c187470e7a468c0f181e7219231c22d3d08d1a7512463b287430eb2124227ac0e721c513763138635251e47b226cc07d0d72182c301847b1a4912f651e8a6114f241ac52344b781b2465a027c051009d12ce827860289630fac06641f787da07da255c37d000d129e9d4841486f702d41bd44a388d611443cb44a18062017481280cb1d6512669a6818e88cb005c3ea445f8836106405b86be82074d040814455906a040a223d0db02050d663148358883b149c2bb440980ca3d02203c0bb00421072128c251123d0fc66ae9095050905ae1f6816b1f0d0e761aa839d1492293a1f2c7a51b410e6e335839a87c318ec33f86ab1e910f762f08974879f19a47fe822324b90f361f283f725310efe1ae922287370bd4468413b81fa3e4c09d43919c8e2ce21c7c52f0232489497e43818bbe16c21acc6330c6e423a078c2f501e20d5a15ec1dd05790d5e11191b68127024c2204063a1ae018a0f6c1ed03f6467c81541219c7e04821a9c5d113150d062bd9368866b0134446811e865f14d4196c36109a10c9e189817506062742189c17506063f9a188c7d10fb61cf43a8876509210c3e999835e840b0814961430d8446163a183c1090602167425a43058e8e1cf42cc91a28607175c2e889d285ff175c4b342e393a2277c1e689c085ab0f3c18642d38a420bfa158c65305c50ab62c682b0840f081c403429588f62b3a141c0550931095605b8fd8845f10cc68d422992464bb20ffc2d3154107e63279076806f064401b41efa14235020edc2930f9505ee03c807d0a3105d68648102821b0b4456f410383b6040c1ae827105a24a5c56f914905060ab488541038206209c2d48271021a199408183f10796076c04c85a5179218cc31a82d50c7a2d0c2928aa903dd04360ff810307e20f2c0ed80990b4a2f2431a862705aa18f45a18525021a07ba081c2290cfe076c35681031a0605ea081c1db04aa040c2d3885702d5040e12a822903fe076c2d283f904e219bc11785fd04be026442b8b71022613f42ad81031a4a05d414a81f884ab16a412a809907960b5657d867684ab08a4138866503fe076c3378559230a489c27a422983b619bc06641ff83b607fc138852b0cfe1abc954866510ae0e02105c0c9167907fe0ed852b1fa219bc0668229038e1ae41ae82b50c06294424090bd09ce069463490a3156d076e16a81db04e21ab404c86770fb61d943ec876f0cca3f4412a81ff0baa082a12ac27103b60b5435680990cee1f6c3b287d90ede19947e885db04170c7455b825504150b560ed82d51fa2007c31e830317f90816023820484ab3fbc56c41ff8fb61d943ec876f193630d47f78a5283b707fc0ed82d5104e3f441388317003e02642d48c690ce21f5c399872d0fa21d4439e83cb241232ac5f78b47194e30dc633834705c215fc21482550b6a33cc3ad4303863a0d7a0ffc31d003e3f4404c81db18d20b5455b85a50ce21f3c3c687d70e661f443a881ff0a424aec0a08303151107fe183830503fd0c1e26e85d30bb62bc49438af4860b17548568adc83ff329464992871919076e0ed831d15c5076e18e8fd101320b5441384e1156e16a425f8307060a076c56c853903fd0c1e800853503b50c160ed8ad90ba6176c29c8af486070d9c5138d931e8217244ba42f1892e485216ac31d05a90b6625b90ef266224d216ac01f01322b54540820d041617548cc416b8c6605ac97e42cf87f20f9c2e242c9800e340a158c2f326b10a0e85285a525a61bbc775427d8d62182a124c63d0b4a18b434a4241803e2a02117c52f104e28aa114c63d1ada18b42d2420d8212183c2598670841728745114205857a487c05a826284031ae437641ff95ae175464941f9881625620fac5f30dfd07ce28f851683e31eec05241ef9ab212a20edc6770fb22b6466a876f1f5e15ac49841cd8a4642da08bc9f7086e2752052cf691a090126024827c811f04141a981f480831ab49b385c2803f01047e8808f003e0d042e582d50d061a3435584e5014a0bb411191b719de17941938a9a811f010400f83410b96196c34686ab014a0bb411191b71f7603c45be401f803e44745938040809f012c961404180822a3c02092390149010600f804106b6013c052908107362c1a027c041071e023a020c08f0c82045c052908105da07340f881f3009e07bc0ff81db014a0bb419a830f03fe19ac7e886410482179402086831b123f7c18341db8d0e1a4c253830503b5) (ReplayFast.packedGroup 6 0x812059c06902b6344c00140698006134c0348e4101663ac406e8dff01ca03ec746813925e203fc74e4139829a1c1207fc0e11db203746ff84d304521e2207dc0fb04b103960088ee3000606740d081a31d3a3a3476d83231a29037e22c924911d902ce0088ee3032e3b842b480c1035e00447718ee109a62ad438f40699dc20044771846d0006030406b80db01b237fc76c8eb100a615a40cb80b301be3b6c1c3829103621c5c3cd87b90a8e01a474e40df81f604e2059cee100223b8c06c8eb10ad2035c0608e8d26921c6c36a84888023000c2698ee1018213540088eb1032a441c76e80df1bfe128401886d10da61b5c02f90510df6039474e80b311da06b40d78e410ace036c9058ed90a020e1c0a58edb01da074a059c0b3006d03968838edd09a6004406f8dff09421b443b380e500063b8407f81571e2a143a059d1071dba134c00880df1bfe1284368876701ca3ac40018ee102be02cc74e8edf01fe055c09ec5010879037e07280111d62000c06b8e410416441c76e8ee101ae390422c80df1db2039400184d500223ac40ca84d311da1b6c372805f0e4635fc773814f027a344c7358e8d27423a720a7cee101ae39048838edd11da1b8437d80df1db2000c26a80111d6206540608d4f1db503968838edd00223ac42698ee102b6053c06f80d71db2390422c88ed1f961b943918d7f1dce172c76d80e5070e10c460f414f829e3a740ad91071dba000c26a80111d6206542698ee1018237fc250803118fa1b4436b81ad1c82017c37d80db035e3b642b3838724163b6c280813d029603b4746414f82b6441c76e8ee1029e37fc63e8036829f056c8838edd00223ac42698ee10182037c06b8ed91c82116447682290dc61b9436387231afe3b9c2e58edb070e053a105c15f1a263a720cac19503263b6c0e9c13d1d1902ce0b1820a8023096c76e80b3016e02d40088ed91a5e390406e8dff1dc2074c227845325be3b7a0e9c4d325f61b4c8288003016a2254869826503a5096e05a80b71a5e390406e8dff0166004476c800304b60976132827303a709a47658ed703a6097212dcee108b2096a287c5010a1d08a6001862b0c6e02d46cb826504d208a2287c43d1dbd08a61148ed6891337fc26990be8783056c00f8126851b11ac76f427b88b63b82105c6611cf104b692c8e9c81ef3a749758ede8007000c01bc0f71c81000e00191071dba13542698ee10182116413d8ed901c2037c7588dff04161ecc773803725c2122476f40379dba3b8422c807f1dca000c26980c11b2e366468385b9051a3b7c230846b090e159c91a920b0dce1a84280851101320ca474e8c8f24662e7c01b812d1d190a3628790491eaa482a13dc003220e3b74770845900fe36646cb80b709aa0ad413d84311bfe038c14685710aba214c2378edf1dce4b842878d0684f7372c99f85b90c0d000e77080b7016a3b8c23680030ad23ac406e8d2f1bfe390413d828d89a63b840608de525f509ee00180b5016e3b8477185691d6234bc720844f08a645f476f425b89a62252105c77b03a3134c0a640f781b6035c1234069898e03e2001cee11dc611b400180691dbe0f0407b8e4101ae036c6ff8ed90526082c773877b1ce61b5422e854881ef3b8c770846d01ee1b94391820a81ef3b8c00180691dbe0f04059825b1bfe037c06e8ed91d620a4c1468ee71dae39cc2278f7721a6437c2918ecb1cf203dc0e88a4c84b73b8423684d304161dec0a6c6d525f501a6770846d09a601a43bd87790daa0534828825b1db2036c06f8e4125f637fa12dc4d31dc2365c6cc829105260a3476d8ee71dae096c720845321a63b2c0e885b71dba014497d8dff01ba09ec32f8eb08b6f10f447685010a06056c8098e9c84f702dc05983b9085e00a420b8f710b6e4a0212dced71dc2035c6ff8ee51c3a3b2c13d825a8a93409476e406989a63b84060848708a6390406d872b1db1000e7708ee308da01a472080d701b2082c6ff8eb11dc2134c06080530ef61ddc36a8aeb00060172105c4d31dc2030424640699dc23b8c23684d3018202dc03780691d1a01540d087710de21ddc3938487089e11642298edd1dbe3dec2808e630a8d01a67708ee308da134c06080b7016a02cc0348eb101ba00446ff8ed90056398402e406980de3b84771846d09a602d42a484c70c462bac02980011bfe037c76c80691dbe082c132827304d23b2c69f8ed680d3014c6ff806909bd188e2698ee1018202dc3bb848708b2348c76e45499dc6065c0378ee108da134c06086230ee215243bb8501090e113c229866c8c47134c0298dff00d2136c46b44d3883e3b8405b8d971b323b9421384211bfe3b7406f80d701ba0ee469191071db239047588417098e136c2698ee30ad2065c74680550d1a0a4c77386231a0d1a36770846d00de03043e58549089e114c280866d9ef63b7a311c28d0c463b5a333cee1016e113c2298b091dbd19860ad815f1d3a03cc78a465fa1be39e2329cd391a6e1a521d5d0230755185e0c6824b22b912a61ae8d3318320d9c3e887db034a1d443b28e5107120ad40a093811fe9100e0fe817487ef019420143cd880a4d747fa41cf8cbe18ec3408ffd228616141fb83cd0c7212a40e792168a83196c95a42578a82095a308c367013a18443af873d0ea21cd48aa834c8c233f2484581a5056a))) (q (q (ReplayFast.packedGroup 6 0x3b94062902507ae159c36886d90b36017c3b387231d96039406a8e9d1db209dc0748191029240c458782531dad00d600184d5220e11f420a83c300c2086c01a406189aa11f403086e70ac5018626a84fc8023000c73c80611d620044720803182c600c2008c0111dc2018475880851dc615a423680d3089e018c03f815480c7004477080611d620214771856908da034c2278e9b09be121c21880631bfd02160308eb1000639e49878e17083e10c474e8dff074214047bb40118022135400880611d62000c73c8e9b1ef6137c81c850108623a741d08dfe802301847588ee101a6004476e8ee3032e15a404281af02b6345c6ff842300c61e3a042c0111dba1c6c38b86d500fe40946ff843109bd0186000807d1dc20214030847725c2032474680111dba37fc81286d500d33b846ff80cf00a600040448edb033e091c034844b1c3e3b5a064c13f01e602fa042c0111dba01fc368902500c237fa03fd03509aa04cc771406180c23904218803e80c303fc03084db1d1a13547718477098e000c73c803102c23a74770846d024901860018e7900c23a740b0803080c303e47468ed51dc606840018e7900aa01bc0088edd0076000477080c908da11dc26f921b083e10c4145902f00c1004607d8e41002204e2019c77b0eea171a018cee1006201fc06480031cf200cc21884d509b63b8c746813301ce1be4828900311da02140878edd089e12b402288c680ff00c477080c9000639e4019807f0862137c76f845308d6021436d86e50ece1c8c24580f70876441c75885691dc503de2b3843109be3b7c7708edd08c210f428080f71dc614dc4e640f788fa1572018cee1000639e40198dff0062116c07b4139885a137a018cee1006237fa099c0031cf2131c26d81331d1903ee22e917c802310b426380031cf2000407d930f09b63b8c74681a116b23db436b92fb002237fa07dc41f261e3b8c07d917d083e137c263847708ba3b8472080c908da0494096c4db1d19049603780031cf2000407381a10e720a2c90d40fb81f6107c1dd84771d0e137a07dc41f261d00d601a83b901f610bc8fc92c881f73b8401a83b9085a137c76f80f51bfe033c0018e79005a159c7ad87bd0ef503d6227845307fa012c72040359dba159c77080350ae215d4771846d01ea37fc21884fb1f56117a07ac423204a03760678be0806b3b742b38ee1000639e40008eb101a600d46ff8423204a031436b86d91dbe1bec391807d08ee4b8405f80f3027e3a349a4815d1d3a385c06e40f396ba091a01ac43109be03cc01a8e8c81e73b747708edf08a211ac0698567000639e40c98b111c824e240ad900f2691031681290d7094500ae00f811e800700ac0014031884e3b92015cd991b2e00c40158e410002011c062802b1c8200c40c08d971b323d0a062d0f70145030e227845d051a121a015c03102b6159c07d8edd025a37fc09c8eb100563a7403c80f31dc2030c20f83b9266e2abc2f140c381864bec07a86d71dc61bec9cc402b82723ac40968dff0056030c07d8edd00fe00c4295815b0ace0504062818b0e361c641ad86d520a24bec042841f089e049209cc12d01f63b740ad803102da3a7409c8e8d09b6425a09ccdff0ace3b8477281990056030c21380f725f6113c22986d10db23b7c02f872325e214048258469091904b607d8edd0002004207fc0c91dc103ee0008ecf02b637fc63e8ee081ef4bec0618bf680c301846ff40f581a600ac97d86d30dae414437d80850e62031422780f680c7034c03140e588fa39c476f813d0ab9037e3df8dfe80633b8400080df01ca000c07a8edd204a1b5c37d8eb101a600c46cc815b18fa39040c0817303063a740c881af0ad23b8c26a8da909f103d621680f4800700c400140df9dc203d406f842d1db9037e00080e5000206fc0ad817901bd03d601888ba81bf31f472040dda21e3b8a018cee1095a000426184bb1dba037c27180dd089e039407a8d971b32033c01890250da61b64379872307aa0f6c1da83b71dbe3b9403e92e10f66166c7738ecb1a1216e47d840df9dc2037c77084c31dba03d425680011e0237fc01890250da61bcc63083da81eb000421180e59d9e37fa06ec0dd09863b7477084e308ae273206ecee1098e037406f84f113aa026477240df8986115c76e40dd89863b7477084ad00023b3c26f8dff1dbe108c018902508a20edc84c86d28183435427f40b3852e0c62044d111048d021e2108ee480d311bc2368ee7165a3b8a01bc4691a4900d60008259002e33b2008c433008a4eac11c92728007007c0914001806e004477180031d623b842b4846d09a60304037827b090e1de43bb877d20a21bec03481b1010a000401a802b15d63b2c6ff82391db20adc0444069810e39e40018eb100d2056c0af812c810f3b840088ee300063ac42b4846d09a60304019816301be3b7433392490109000e00180b7016a34bc0708e411db2097405986df016a02dc6978e4101ba37fc01580691dc203046868147010e3b7476f844f209502ce05a80b71a5e390406e81d11bfd01a6280806901663a740728e4102be05847588e7901ba038407a804d047d03d6001850100d202cc74e80e51c82058473c80f5002243ec1e040e58022000c31b85010166145c291869321f63a74034815b01b23ac40ae8e7901ea4c2c444830905de) (ReplayFast.packedGroup 6 0x3ff44bb80cd12e6191404c8675124e17843e887d90dd21c3c2ea876f0a7225044b6816524c6258a02ec4eb00b903164b4896f0d2e25ac97180c50c9e46742ef88050fd21e0483640c592ee0314064c97301320f7437440c592ee4dec4b8896b1ebe3ff2051c5850cb616947fe86b324ba08b47d5405d80ba25da030c5db128100860fe8940801b003405180211652462c0644021801a147c03080c5004214542a68aa906f100868a580208193003428f80a30d7215dc2a68a50818b12746bd4021801a147c03080a3243242f2006c02100c2003406284ef17c90316006802109d21ae40944089934e275c4b38fa312fd00860308021114900ce08b8a12804301840ba81fd01120084064803300b213441b0801f0d7201840ba81e30132028c3059007056a43ac06283de81931ae46434033814600cc03081750c7a026415486bd2352034c044800d06ea325c06484fa81a70b6c07140c98042028c29390bc81133f4400680cd00660264154801f011232040914089803e003406686b900c205d4019809905521c0435c85270c1608dc0448e80813f4adc2d24033801a008403080a30d720dcc2d285a90b0e011420e83fc801b008435c80a309ce401c27692c9083e164400f91d30246022401992370b0e161400640339cfe39f47408e6f221e02640194089803e23fa010c6b9013e4b240e38481054e00842ff840f0111008696486b9237a49142a98d11004233aa04fc0610d72180c240809f0aa613845f28a50813f1ae430586030902022492284071a4902260a98602810f25d42f08b6880c3028c0308b2926aa1da435c812a80c3028c9aa86b9010e13a48ce90a7090201842ff40878d72021c06684b11eb2139c02540878112432435c80c9010e474c283809e8193022405186b926aa4324294846308f22942044c0a326aa14d43b485290c7a1ae4064868707a6118c7aa844107760f1c28984790b42014404481c71ec2294415a918305964a9c656835f00b22de41858e910979032605193550c7a1ae4100932f0881028e2b986b90c16028c11b82390ee6354c13b929705ae007c1af80c90d72180c853847f036d032635c860b0ae615c4051876902f608dc0ac807d00ee01e47898f111e1e3a8c2e4850311bd031644c88331182419c43540c39f5604a2059c62721361872051c0a30b4a13a427990c925d1028e35c80a3038e0e8c3018573049203840de81710b520b443d885a50ae20a542318175075d028e35c86032686071c07090c90d7215cc2d285a9049218cc2c480a326960b440de843b0dd61ec40b88245212a07cc1ef85fb1d9a05640ba85f28147071c2d4934301c2432416880a3037a03342588103075d028e2d282d10dd6189c35c85fb270621dc3b48eef02ea0942044c51f0a95021e06d92b8810b2c2c201407f835240dc33b836126fe1f62034c6ad0c11018e4ba86ad23060b92030c5851a463e1a02fcd251f0901764ba82e5013234cc3eb87330c8a25d402e85d112e227c46b5897280bb15f42bf897113e225ca025cf87078a430201dc6330b42131201ac53106ba027430b828680630d9c204402d836e153c22182b319c900460a292fa800702d415390a8800300ec20f80031cf200d46ff802d00623ac40088edf00ea00042168ee11dca3b740679025018a11440ac83b707ae1b4436c859b0ece1c8c765843d01aa1ecc2808ed91dce09dc36e847f0f863b8c76d853b016500ee77080111dbe00ec76e83b7006a37fc067842308a231841eb403b877200ec263841508fa3b8c77091f9006a37fc0088edf1b2e366402580f9027e0d6474e851d0a063b9421389be809711f477180351bfe3b840678ee708d2000c73c802d00223b7c03a8e8d0342012c76c82932061014e38e85f0809711f47718e8d034200d46ff80cf1dce02f402980311d62004476f8075000639e402586d10daa40d414f84f51db60c5c710404b806a37fc06780031cf200b402d403b9dc23b9401a8dff084e0f3c09680351bfe3b9421380031cf200b4067805d0da240d436a815900623ac45ac81a11dc611f403440359dc200c47588011086210ec01f8edd06ee118404389ba806300d40cb8ee10ad2034c0188e4100c23b74000805f089e347c0ad81af0e3640f402580a3007614d40d280111dbe000c73c83b901ea0ffc2978d55210e3fe47469085098e27c493a405f8062390401d806300a6017a031c0351dc215a406980111dbe11c40cb80750f9600c472080611dba00ec01a8ee10ad2034c0088edf08e2065c0318e8d00fe3b9c14982991db23b5c13c815b21d101fe1dc84db23f1018e0318ed9000639e407380611dba00ec0188e41006a3b842b480d300223b7c238819709161dec3bf877d207a1c7437d9085026206bc0d984c7062e056c1c283691a4649d413c8edb08fe0a8c2d58ee71faa1a5c2f74063800639e40308edd007600d4770856901a6004476f8471032e01d40ed8ee709161dec81e9085098e0cca030c03b0062390401a8ee10ad2004476f80c500bd00ee01a8ee10ad2004476f803b1dba03142188dfe8077107c0188e41006a3b842b480d3032e000421980df0e361dec01d81ae80bf00fc6ff403b82b6030c68f4035806a3b8a018c003006239e201ac0111dbe01d40018e79220e135476e803b076e3b84069846b08a200d420f84311bfe)) (q (ReplayFast.packedGroup 6 0x43409b82cf0b51043602380971d2a162408686ef252d04369998047012e3a540da81fd224a0fe40a784dd15bd025e3169120811b163c052804d80320af2023c635011a44ac27284e3012e041402382f505e60bb4999804d19f214bc08c8029021a078c208811f09aa400208fcfe11e0e047c032817e823f05fc7e2917a821b025c02680c1823202d6999809b85a2053c56f404d812e0bb417a82f3023e1aa4026832702fd025e04682f32666126c97e90d9098a1a2c04d81fb012e4c94305409ba58600fc0864087941e157c7d08086811b023417982f5013601dc74b409ba6660bcc961809785a20552046c2f32666013a023c2f3016a013427284e309c24ccc027912d008e023404b80c10cfa4dbc0ff404da666126c04d9089009a4b0a05ac631266618fc05a8db1028e18c405a8d030381051e3189333016a2e0419c8d030cfa4dbc1ce8d3c816b138499980b5253239941d38156816b1aec99981c1028e05e405a41478d1607049998b39240605bc05ac1c5269a02d40a34157a6ca070a0aaccc30509054e02393332259053e01f88d500d505361c984dc828b05140a4c55b00bd051e9b78284828b051447286ad028e46bc27f4147a3420d240a2c2f710ad04f62e88cc08273007c5a84133846e181a098c735133104be24e8d95073e146a096cd1d1eb904ae68880bf0d4a0a9430441258cb21aac3e64121868e2662081c0d5133e02042ea894481cb007c1a240d581aa266c08189a31342267c072800d1331045e25a8105058a078c98c411180ca19ca087c0650ced040e50d89450baa267a080c0d5001a266a072c1010ba236742ea87510e7a026400f805d01ca34cc3ed87650206266c49b8347229a40a40f1901913624b74931824b03dd040e2e8801f0132367439e85d50202038c072c05d12aa25141a3914d03c6041407288b6820302646ce873d0baa1744080801f0cde1a5c02e810312aa251425893a70b51040e02e8b0b013a266c2548347225e26c2080c5d30ba202644e88995003e05d402e81e3164903fe35a84e9025203fc274894f01ce4914277895d12b22534327857d07a24e9416f8a8f128503fe35a918281cf271407380812759039e69d80e70baa174c4a48b0b1375039e00f805d125e271c08089c901fe269435d80e682031ab48c193ac81cf174c4dd91910baa26f44a4835501ce2e0207fc92f013234cc188899281f73ff421680a281f33a147cf40f7877a100207ac19925e1010e021811081e70d741b540e98cae04ba073c68323050396864844681c7479c19540df80ca34ca025c4eb0095036e0b580cc818303040e040d3841a2772025c6b307d6450c02540818d66460a016c54f20222ca4040859f0a9e1abc3328e190a3e034c016847b0a3214540b8862120d1034e06981bd01c2071a040c0df01b6020206fc54f0a3e1eac221862925c2145206dc0d30f8102060e380e10a9e1abc28f8ce50d4e18a4153851508f638642a7921b0f86020496d40d39c32153c35780d3165236bc0dd8c4b017d034e59486af016e02f42a7851f0d0206e4080847b02421a9c30d8394815f02bc278864b015e13c406981b51411034e27880af223503262278312815f0264064882703c6490c31983ed0cee1f4439e80af03ee4bf4059d10500b902be06480d3104e078c8fb80b30cee1f4439e84e3083e02bc1a38062815f19dc3ec876f0fae1ccc4c8892b133e1ff44ce87fb132e06a47d785d30c8e0ac42b790a3206e14fc05740d381920fb48fb84e30d76012a064cfd10192138c4f580b30cee1f3c79d89b101a6282c126899a81a713b405980c904e2138c4f580d317063582069c9b10cee1f643b7893707de3ebc6c390370a6a0cb450540c984e213b427184f10cee1f4439e83030a5a0fa484f80c9003e01741c88fb901a614cc08286b701ab17444cf40d3886a3d9422680d313ce199467b40d38cee1f443c9850524a9032618183e921621cda062c5d112b102ce27680c513f647dc4fe92430af2204c0b584e313d2192404c86710fae1ccc4ff80b31ad6280a059c9ff008202ca062c4ed260d02ce2e989ce80c7007c02e4061807e415c977405d80c600864bc805d00424dec4b8800d018a034c9bd806112e1008602e802122f6018600680da8043259c4bb937b12e205d42ed802080bb25e4059896700c20174278897726f625c400691f725c60322059c0b312ee4dec4b8800d07e63ff404c897320161f3c79d80d312f24b8c95e897481671acc9bd89710aa202cc41a4061889e01844b7800d22f50186227896512f2121417f897100c20334272896b12c207e41b3836f01aa258a030c965089e0bfc4b8848500c225dc272896b014617a41ee897280c3259432287a7124e01847e0856b12c614e4931896c81b725d40318979018a036c06f80e481b74bd44ba80e312da1acc06d80e58ba6259a071c96f09d6259435989690a723e9c4b3937b12e23ff446584b281bf1acc32e937b12e218744b4806312f225bc1e580df12da14e487787831e7647444b98585246d037e359937b12e2036e34085231aa64ccc17240d58676257a069c96f12ea4dec4b880d312d2018c4bc805d12ee03343228675124e1f443ed874f0baa1d944a09333224a0f2c16c86810a4625846a990290d76258a069c06312f201744ba849b1b160fcc29684e5020a) (ReplayFast.packedGroup 6 0x21c0118b4b077e001c038807500de38c47198e2d01221a6427288cf116a241c47b83631a62224c3cc87591c56442419b888081231a6404889130a6e241a011c3bf000e025c9188f6300ea01bc0398e4516763f84011847d0ac21aac155409787c2158423c8f96812322f447d83671141001e1ae863b01221aac83480910d56007c0038d5f013a025c68180a10136175c46e409b80e201d404d8d308143175c46d409b8136175c436409b8f321d6488485d71135025e04886ab003e001c6af807100ea025c454890110f244243ab8d030eda34c447840978122001c04e92d30d561964038807500e6483c1558e9e81230d7491180071abe1acc681809d00e201d404888b5120e23ac47b8d310f32175c3ac891b2212081c440409186ba488c0038d5f0d66340c04e8091011a1e0c04b88dd0ba6240a04bc07100ea359429c87990eda1d643f58097112e22e488491c3092a21a47928886812f01c403a8d650f321d640398d930ff90246038807500e6230c47e899913ba453c6c940078d66001a046c07100e6419404688bf120e364c451408da0ca1e44038807500e635942858d631169001e0bb835d0c76001c34a408b81160d740038de8810f457c7f0400780ea01bc03986811abe001c68c80871a41001e6af86fd0d02027485d86ef04c6001c05e843e81171fcc2ec800d102d021e8af8fe2810740546af40798f2a2032035c07100de351402e40298052003448b4033a21200ca033cd712211018688488a2809f13c427280a2809b48b4023c7f3008b175440e4033803e21f2015c5d5123900a62e8891c804f04c402e4005805214bc9998005031a024404e849b25fa062400c82d323ea009c0158399074a0b22015c52f000a126c27180292666009c1c792fd008a1dcc0234027805600160138019006600141be40338066001600280468067130c99984e30a5e00a424d838f00661394013801901ca01645bc8efb1c02010e07384231dfd00ce82b806b01ae062a002c4e5005214bc01384e30032130c00280e500b22de4161400580c20ec415f868102b6136c26a8f770b460b0400280f50e1610e4058843c80530b44021817326660a240898033050a013400c804f004e1acc072868303c6371408c811300f200a408d81410c7e0164125932d25f22de425280871e09013e7f18d02809b498c7f04045887601ac06b818e808748b4015c0190056006402c852f09ca1384013933316f20114021809d1b7a126496591231fe9011629784e509c6234a021c019004e0df427280e509364bf40ad84e304ca0ffc02780450106392a015c4e500b2126c97e8b3907ce05fa013c4e50032009c9168058804f2e0c9169333004e1ab49029012804f138400c849b25b2009c0a990891eee00aa013c663003e19fc31f80270c6a4bcc00f84e1003203940138143038201340338019266618fc75d837b00860282026c2dd123228a45198a47147a0d8c39f8ebb03c64e4499a40278c7e126c8b786630cfe4ccc9228027008714b485b4027a6660c740134033a1560a22015c0e50382016401981431d7900662718019009a00ac02180478d76340a021c683067217d49908772805701340158019012e011c335849b0c7e010c0458237011a07c43418b3f073e4a52046c0430032139404b802b009a08dc04d8683009201945078605079a023204dc04d0a5e19ac023801901164ccc00f8cf903da18fc680408b808600ac00c8097008e19ac24d863f011642740f8408b808601342978019008e19ac999849b0c7e138497e9365259649fc0bc81ed046e022c3cf8d00811740ec1e485a7067d010e0158019012e011c335849b0c7e010c045408d84121704632404d8056006404b84e5008e19ac24d863f1fa20134045ce95078a0292026c66b09c20704021823b058e01240328142808719fc02187728093374c11d82a8805700640fd8047011618fc335802b266601241118137066214b41cd8321216e1732024c08b005614b40238e35146900ae24d80470c7e022c6ed866b0032025c99984e107fe0124262804d1f6200ac7148b14809b126c023863f011600640788d07026501263458019009a0124305404da6660064345852f011a126c023863f0116376c111866b1ed2026c11b8e651c6e0134014409b808e088c335933306ae0ca426b901107e102362fa8339059a12dc1d5408b80321a047bb80470cd6136c948858a8033138c9958018809f3d9c97e404d8cd604dc37783308033006424d804d211202d2026c0190936013c26286850099013e04b9333113a013c04d404d8032025c023866b2666126c31f8e9501724bf4013cd01011900660a98097008e19ac24d863f004e3a54026801903b20c3200cc04d008e009c74a9333012e022c00c866b008e0cc40138e95009a4ccc24d863f0b1a077420b8281017a13040a6855b06fd022e267858e809b011c01383c51d29009e00c9333029e130c18b84c7064a0ec4160803d00aa013401383b5258642446af82bf208603b437c86c10392072c1cb90a507510136026868126263ddc83c808b0759013616087730d020c5c26385ab1eee001c18f907b072e022c15f81c9075a0a3c7114019a666030402686850136006417e8204809b030409b866b2666126c31f804d021a00aa026c04d0409043629682fc812f025c0fe93331c4e)))) (q (q (q (ReplayFast.packedGroup 6 0x23a421b84851e5502960a4805e8147138c02fc0a50d5a080c02f91f72505017e0518fd1001a02a405585a90986190c8ce85fb00bd02ae35680aa81531ab433f80a91b5212fc2d480ab8c1608dc37340a99fa2007c1af40a79fa21ab400f867f17022b041af40a58cb23f4433280590c4e15441d740a3801a13f2050cbe7041a28da003c0070b79027e00382248137001c8184097800e0a0a04ac00720390246003905e811f001c786408d800e1ce2045c0070de1021e0038b8e8027001c0094083800e1e7203cc007208101d627e801909fd01ce249853d1d49012e2e88a68808327e4020804b00d727d42e889f28097039c0358af713ea012c205406ba52e43c48a440418082007c0358d35168101ae035913900e2078c0ba8c910ba6332a038c2e1013244fa020c01f008234ec030937b16a9018605786ad00e201842ec918315ca464450f406180c232c2038cf79248e01be57985d51995010650d80410a6201bc6d6936326ce454a037ca1b00dd0106020806f9596175463d406d8ce61f4439e806f0602023c036406f8ce61f4439e8347147246445f8406d813219cc3e8873d068e01ae60080678ba62fa2030d19114c9013e04c8032809b194488a4047942600344424045812a04b2019ca13110a192c006811d13aa32549ab84fe80570b8490a86190e7616741a34029820a00d2011c66f01a9001e00385d100521f440114029803e1d440144007800e00ac1c28059008e01c403980451242037c3e887510065011e0038099008e1edc3e98676808f001c015838500b20114026881b009e011c003802b070a01642c290c9044e001c04c807500e6407c8be8ef4809f001c015838500b20114026881b0cde01b4038807500e6013c2bc860d0c26185408887d10e7a1d443c980610c7a3d64864808303c6027c465850b195a0d4417d80671e96219a033c01f10e10186015807312364a14454404f800e00ac1c28059008a013440d807500e6173c2ef804f123601843e880de80c300ac03880730ea2364c454404f800e00ac1c285c2809b001c015807500e6191c899811112361f442ea85d3001a1c3c43188eb12262c2c0b3884e808b00ac00f80230fa21f6c3a887b50eca491440d804d06c200a402285df07120ad4034404da48a206c01187d10f6a1d4400f800700560e1402c80291e72011603a80730089011e2e988e2808b15fc2e7402992ea44244564023800e002e04c8676800f011400387f280131bdc84540078016001c03a8009003e00a402784e5004620fc42088291076011c79740238052007c004804d00ba008c47e88bf02ce1c3483280608047013440080230052002c408807100ea059c0d4870d0e261e443b191810a11013e00f805d0012013c03c8808809f0024003807100ea20fc41b8d31008f1e643ac9109105900a600584ef001601c403a80290e1a1e4483280471a62142c24b84e911dd011e00f800900c221c2014c01f000e1fbc03588088047208c01188110052002c004804700ce0034027406780e201d44818d310a1a23cc27088f8809f01c403a85d1120234c427788f0808f002c003807100de1e6438a8759001a011c2e8816909de007c80d4047809a01c403988c90067364c45640238012001c03880750066213c41f8d650f321d640114033801201340158167011a1c32004c103000e1fbc004800b0066011c02784ef1225013e0168810808f00cc038806f008e007c016805d1a862772023c00900e201bc47b804f0eae1c4c6a28046809f0024884804680670024015800b00e201cc0b3870d20ca44241a783610066011e00f88808067059c38a87ad26fa458a015c04d10010026132800b009a01c40398029001222b44648d930eae1c4c0b3890d001a0b9c279891501fe25d2004c00b009a01c4039802b00661acc023889710d20d3c1a592c50011011e03880731b26219c2e99073113500ce0159109006617444544033801600ac884804d112e00a4036807500e600344cc81670e221c4c2e9874d0ec6226c89991dd1036073c441402b8052002c038807500de01cc3aa87570e9a1c4c2e89133103600cc02e8d450056227c02788a88067013498288c502ce0b9c485402b80160134038806f1a8a00ac46288f102ce13bc485402b80e201cc86481e31f4100a6003807100ea01cc416884900461d543a685d12266210c40d90c9260a078c7d088288047001c026807100e620b46c988308017001c426804d119a00a448781670e1a419401988b0800f001c458804d000e233400f887d0016217c03880732212019c7d08751020a078c3af91b311ce174c48e400b8056001e026808b000e011a004c88706ce220a003c07500de01cc00383bf0046021c7228b3b00123d3c1354009812e001c043806f00ea01cc72280091cae4a9c6f1400980ea021c03780070016397404d83bf16763fe471280231cb6002405680a90156024434c84c7119e22d44758363026a174c0fa400b812e0efc003808700ea01bc7ee8e570142131c03a806f16763fe4712800b09d6105c0128fe08017029c056807500de16ac2dd800b1c850286003806f00ea021c1df802313ce396a04dc075010e01bc0038d2106ba487204bc3bf000e021c59d807500de01cc72280bd04d5021e043806f000e01cc68c83bf06ba48747bd408780460efc8a38b4b1aba) (ReplayFast.packedGroup 6 0x475400f8c47000e0d74600861112e901b6036806b01062ffc00f8015021e1f443a7873d0f5e01940038b1901ae2fc2041c06d00d64e3c5ff406d802a043c3ed87650f9e3cec3eb87330fa21d4439e8065062e1914003815b010630648458031215e03440cb82b5052611d403d824b2736078c1a3806c81073f44623406d803e01b203dc367250a0d3c30a82eb05d2052c38487070e3a020c2da85f080db01ac00a80651fa2001c5aa8b2b09524982035c015010a001a030caf50ba22bca027cd330fb61d943e78f3b0fa21d449b89151183242bc8458031033a0a64068847520dd00d600a80070132332c699914d164a1f4408281e30ea200d48e6404784de0d2a017cb251511005662f8007088a33345858af6800f00540038047005e176400391d312a1012e1e880e6802b01b4022827100d601ec08789f900960c440278015021e01843e8404b809e012c532407b80ca01ac0368fd1148208344d4406b800e007c035801f00da3f44595804513f2001c138810f0f9e1f6c2eb8f3b0eca2d042948b191f92327c857406d800201b41388fd1021e018c2ec87db000e149c4d6893512a2040424889f9266642da038c7db0eca1f443a88fc92116229c942406d800e00344f9406b801a2d52030c5b117e1013e0068007800e010605c806a805f02e44f9401d81a201e2003cfd1000e31247e8801f165629048c889a900b2311c04c85d30baa17446178abd188a00649a984550aae078c03640079fa2007c003805d14c6332402c810f005e00744fc402f9fa2029c662401d86222662003c007003a30042ea80e3155500760038c010ba22ffa003c01f000e28945ab81a91fa2016404c8c1913f21ab4055400785c2001c0f183470e821cf43b7875f00e229ac0d490290e7e27e41b08363176215b426840078066032419380070b2200749a090c90132011407380b113f2120c3ed849106ce306434d8f3f0eca20f45338389034e06ac2f082930bba022a003c271005e20f453280410bb201144fc85d1000d0106138810f0f9e3cec53285d9143e00641688a5b049a27e4020806104ea01a453380378bbe0d02017c10f0fb61d943ec876f06223ebc7d2832f13f1007604c930d21b500568c88cb080230b441af400381a2065c03c4001a63a000400a931e8003000c00081591ba1000e000807b0d22056403b841f0c7608c411e82371b4a342c6dc8d271c4e0944008831704e100060008003047a08dc31d841f002a00cc0178d771a16007406590bf0ace1b6439180c9091e37b2017c63b0066019416b87e0800718ec0278dd08003349420680e1000618ec6e880991a4a11a420f8a0f005e000411582331b0633f416b81c51b9a159c06e8e1c805f16b423f8dd480070e8c9a68d29005e000c20681b6805f038430d80a50c76039450782310ace08f411b841f005e03c4076803719ea16b407d8d2481db35f42d680ed1b1d00de0678e1d0db21c8c01b40f19b3e16b46f780ed854e439a01bc037091900be20f80f11a1600bc69284691bda033c73a40e5846218ec1d180e5062e069420f82b50c7a18fc0228065021e36943ed87651bda043414d829d071a3cfc627401d8c7618fc27c40038c3e186c05e8002802b03b434786910d1218fc32084131a4a005400e8159262e499c0938652821b3744078823d042a342c813802f0da2386a076c63d0c7e1904168810d00f601dc0ac880301da36346dc8d27008a09b499d885d10ca216c2f08df6821b349423f938a81f711fc68740f19b1a08dc6e840ed85a218f431d864102b2200c43f8d8c81bf17442f2408f8992023a003c645021e1f3c79d87d10e7a01941a390af22a200c400381e504ad035e8a080f1095e045a069c5990b2e447a022c01f01be043c3e8873d0e9e034c02280d701da0c1c4ba40ed8ba2034a06bc0a301a6174449d404581a6028c92b80c1008a26a44ee809901ae03ea069c0990146007c076810d14aa034c5a4410d81da028c49b919100c5034e060804501ae034c8c889a901f71ab403f40a38146037a078c0651aad028e07880a301eb1cdc6b040f1803e0114060835d241a19bc8d084f881db030405340a1a042401c23d817d1f2d011602280df014217f406b8555001a00b400f835d089240b2050c0a10ed2215a050c5fd01ae155400680451a9a02fc56d8093805a024a022c045001a2b9c00680451442037c0068065003e01141068a8a808b037c00f800d008a1da4050404581be17f406b8555001a00b400f80bf008a02868bd832703c6043c3e8873d00ca028206bc0d70cca037e060805881af196401940c185ae09f205dc66f02ea16a41f584fe8173003488b86b3017213ac272922b21c208dc8648587096502e605c80bb085a16a205dd11701721acc11b861d0c4e10b47c340b981f61acc09440a1868e0c040c385d3014102d605d85628163043c93840ad82420172055c66500ca01fa02fcb8300bd02a605480ab191502a609c813d197a02a45858a5d015a32bc05891910d66283a058d183015102b609e8cbd106a04f465e81fd015302a457740ab8ba63302054c5d51981029e356918301460162052d3670d5a04aa051c6ad235e00340a284f900bf1ab400f8fd1014e017c2ad918501464814913830e81473f44006805f028a016405384e50ab6461405180a502b22364482891f1222)) (q (ReplayFast.packedGroup 6 0x87c1fa8067253201e40168093013e0cc415992c8805b008c0068035009e0fd402f80f7008a13840008fd107c602f437a82710a5e00c48a292c90aca01fa000c00d04e200d402783f507c6019c94c8037008a01e402f810f0fa21cf47e88019006202841a3873503c604140008f3500da018402c8abf005a2c0a036c045009e09c40328687045e0aa202cc00d008a00dc138810f09c2006402f8035009e0fd41f18067253201e43e785790b1e024c02c806d000d000635c821d055a078431692c918c60002050c05f04e23f4400f8019165e00b45b0406780ce011201bc05f003200da02cc00d00be013c01a83f500f2011413883e32532024c0038223021e1f3c7e884e1099a0162049c681093a1fdc0358feb02a20372022c05f0032281c2ea805f00320034022800512a901e603c86b90c06003401a8625228a006402f802304e21994334866b0c52013c1f180e70a5e177c03f85350d9e0d9203fc6b9010a1da49aa80010f6205c405e8e6908c501e601182710cd611ca036c0e5197d013e0068271006a01b486c8105000a017c00c8065009e1adc01b404f80be013a036c045006a008c3904069893a001a033c7690069017e01a800d0cde239402f4045804611ca01ac035001a1a04011866f008a001404284fc808b2b6c01a800d1cbe028201ac0231fa219bc01a80a7019900d6003800d04e2043c7e8801f00322b6c7da800517060ecc01a85d318aa019c607403584e2043c00c80bf191100a6030827100ca0122011c0af001b008c071800c80473f4400c89b1102a0114505899b06ce008c00c80631fa200d2011c0650c8a0034132840907ee35243648475032e00a2006c271021e1f4439e800d03c6018c1a38022801b03d405d800d01e9019e3e8873d00d9016600c8c3f0d362fe2027c01f151500de5068c0e80631da4049402d8d7200c2014c0d100f10066138801f0032043c3e881e30ba21cf43378975068e035200cc32701f6039c06f8271021e1f443a8873d00ca1cdc01685d1003200a45fd800524be2fcc1e88f8c803300dc2e8802d01be0be4138810f0fa21cf439b8a3b14be1cd400c8fda806f174402c85230d02037c138810f0fa21f6c39b8037003201142d88067196d00de2e889ed005b174401680df04e2043c3e8873d0e6e00dc863873500fd00de0168271021e1f443a780fb01ce44c402c80df0e7a019439b8105006e0d1c0804037820a013c01680fb04e21cdc0f182c501ce1cdc53b82d1265601a401b8a74809f00b4138810f0fa21d3c07d80e72262016406f87510e7a019439b826501fa04142e8810100520d1c52c884703ca013c9318a4482032fcc03f8d9507963e3207ec02d04e2043c3e880df0e7a1cdc86387350ba201fe92f8a3a805b09c408787d10e9e03ec073913100b2148c34080df0fb61cdc01685d100fe019e5f9849100ce26a203fc27101be00b408780590ba21f6c39b80230922498c4da402d80b209c403285910202174407e8c1b17b2199401686ad00fe2a7a080c5d104e2043c3e8873d01be1cd408284c700b219bc50a8045005a14ca07ec5230d02019c39b405981be09c408787d10e7a1f3c0038059068e03f42c980e481fb03f4138873700324eda07ec271021e1f44003874f01f6039c91e8ac480b31cdc1388065021e1f5c07e8019000e03ec39980590ba22fec32480bf05a24cac60d8c1500d215ec1c040598e6e09c4032810f0fa2037c07e80190a5a001c0f185d11f1a2fec1e580bf08ce306c13f805881fb09c408787d10e9e03ec0738007247a17445f940fb8e6e03ec06f8271021e1f443a8873d0052008a07dc73723a63f4405780df05f2048c1388065038217447ed93771ced00c608787db0eca422c8ec803081e3145400340eda1f6001a072c64905e101e61498078817f1f3c3c68b4c80cf0d5403340938cca46e42fe8555012602fa033c6bb00cd0376276849d0a56370406e400980124dc206ec525025e061206dc4f301b6196435a8dcf235e0d0c15740db89d213cc808860081af37e42818e0a81970d746f840b187f6014423282ba80530d1c39a81e300510286337805f80be036a000c001014102ae00081cc814b00049a340a38002129a04fc0010275026600091a68117000407e4085800243da041c0011e8501ee0008f4880e300040be406f800235b2035c00121f1019e000869480c3000431c4059800242da020c523000d004e7ff8012806b0114020805904ca00d43ed87650f9e1d1479d8987102a2a9c4d8910d242649ac147809e80b3011401a87d10e7a1f6c3b28987154e25548dd89b08083011450540359f662dd200ac2df06da1cfa003c041002a001c01a89f90146017c02c8b8300dd016601a8015000e27e40518b8300be176403040359fa2005402c806b0baa01ac003807100f600d45ff8b0b00cd00d603d800700e2005408787d10e7a020c1a3873503c6041416281750069020e03d801f00e201ac0038b551616473a03dc5d100d501c65558fd1157a00540328c19021e1f6c3b2908b01a221643e78f3b215e065c018829300d6179c03c406b80d6005408787db0eca1f3c79d87d70e661f443a8873d00ca0c5c3228fd1000e056c6238c0115ea30648458031215e065c15b82b908ea007c03d897504ce0d1a036c34705c201c2035c06b1996001c036852f1fa2) (ReplayFast.packedGroup 6 0x1c0b8806e802f3c6470180451e350016012808b00ea00b4038800501aa01b40498573027e15c406f80a100be007c03485ab007e08d411e823b1ede118400b801b23f618cc0788035033600a4051846901f6008c7748e551da6031c048407589b201c2036c02500e2028402f8069017201b440c83fb00f602740588b3480db009403880690142022c05c809700ea01b204bc07100be01a405083fb0ae6024c99c4075873e00b2038c025017202cc305406d81b201c48794065804a022c1a9406184260a4c18a405b8af60db416f8651247e44342df8e991d4a21d40f281e703d21f9c109819301a21cf47cf809725fd009600c8024800f018400340599e420114703402580d20092019c0a7109500ae019810e804b016c012806d013e019403a801f00ba01644c18987131226042bd84930055016600f805d00ea0b7c0528059017e032e2bd80a701b6032406b84930f8e475a02cc0a7003e017402c85d9017a14f48c18952817b029c8c1894e814b007c02e89eb194627ec29e805880db02bc035806c80cb0034032811501c627ba032c065098e01b6053806c80cb007c02e80af01ee03d403289e51416263c4f784930af61954015c02b02050196006809f1421016e071811480b30b7c1b6923f20ea17142df4043813a032c8f1402580b6009404980a1000a117c20d838300863802012c01f00be009409180930142001403288f512520db4089805c804b016402d80250142039c0524025823e15c402d852b0126028407380bd0c52137c20c811d004a00d4030411f8142024c22f805b80be024c050805a80b3017c04980a101ce016493a411d89be372c078411b8a6e150c501411980fe295a07fcfd1115d00b67e8802c800303fc00040899fa2022208bcfd1049d04567db800082273f4411041119fa21d72087d35b000104367e8916682033e2400040fd9fa22a9a07dcfd110f503de373800081eb13ac00040e78d6a0002072c6790001038e32e800081bf196c00040dd9fa2315206dcfd11355035e7e889a881ab3f441be40cd9fa20702064cfd1135d030e7e889b481833f444dc40bf9fa226ca05ec61d000102ee7e88946817319ec000407d8b3201f2059c0e1105d02ae03f8a54815301fc49940a78d660002052cdcf200d027e83f8000810336a4000407f80fe006404f80811fa227744d48dbb05421e8c79d88050bbe000405c8f8903d5027e04f80a189e6000204fc0010172018c4ef85d901fd01fe03f80010172277a049c4e9000101fe000807f13ba13a44ec408b867a000203fc07f010300344f2407f803e3f444d480190ba225d45d38fad227901d6326864f015101b6061800080c3018403a807f010200dc0368dfa81033c8c2818ea680ff011401d80d680eb01d4022803b1c1901d670980371e4d01860308b99009201d203ec5970f15010e93a80431df501e603c8b87140501e62a1853913d101a605c8000801341ac00485350a860504076403180d200c203bc4930c9e1b1203aceab1e5a140c795406d9c1e140c709406b89ca0002033c077166500a601482e280cb3a0403292751cf5019601d8e7c80c338543fa8dfc806300c4078405f89de000202dc4fb0d6a016627d85410c39014621580e6809f10a407340498846039a022c42701cd00ee21080e6806f109407340358a023f82003c519000d00ce292800680631484003402f8d02001a016c67f095500a62c882d480234d0c00881c680473bdc75085031df100360068019951e0002007cf01098a13da006c00500020034060800f022a17ec092400f80021964922801f0cfe13ac2ad80a5082d0036000800d0172002c56d400d8156148c00086590ab238d4448400b81020002002c0db000300cc0068023064e20d40008fd10052070400c83ef001a008c19380af04e2019418b852d019212b43378005150e16ac1118eb51d5e3b1c0e4821909fa135401e87250e52131c26d8ec90de63db4745938507b2003c09a400580023f44014801907de00340578005073e002c00680af1b55002e006800100460c9c138801f07220fd403e92991fa2070403280af0cde16ac3348223248a3ad487a8d791d5e38f403584fd042e04dc75c9095262900161e580011fa200a40e0801907de003401180af00161f5c396827100ca0c5c07380050b56088c75a8eaf0392130c10c8e77204e00e436884290856033c02d4005801a00040118327015e14b40028b01016e1f92014c00100460c9c006852d000a1ae47f9800d0002008c193801f07223f449648255000a430c6404023804609c4032801f000a00047e8800d00923202011c27100460014000801f066a00b400680af003e008c00292d505e6075402880f708e619ac014402d8046003401680af21b211ca016c00515b5008e0f180051fa2003413880a700ca008c01880351f0e00ec8ac802f005900d6138810f0fa21cf403281e3001a19bc1f685a1006a0bec16e80491d2a13f201ac023005900c60118271021e1f4439e81e3020a0c04016c0050481008e138810f0fa21cf400681e3003e02cc86e4005801a09c433780af23a601d2000c035004600342978001000a027499c400180f200d4006804f07c60fd413880672532000413081d704be3fec0ef80bd17ae0cc474a808a8003017c022800d09c200047e88035009e0f8c05e86f504e2))) (q (q (ReplayFast.packedGroup 5 0x12c2ec857b0caa01a4062805d05be286430c8495005e003c999885500430104040401b800e005c2bd8013001a017400d802301ae279400480031f4600840f38497001e2532011c007003603d42bd865505be003401180c1019601dc8e9873b234a02ea011c01b092615ec0108493001a029c3ef918312b90086001925124c9006e07a800d13de036c0018fa303ce02f200bc013001a01a400c805d002e03d4003865505be277c5058ca3102a03f44f5800320e2455c18a806109261f9c3f487ed0422494439e87490f021d942c08f9f01d20e2c265810b020e03442a28094802f001c02e801305be003403480191416328c07e80031f4641c48ab831503c60ad43f387ed041e1cf43b282431f3e0e2c01f8105203606940c28141009a040a009c01900d216ca007c02f0055002e0e48012801302a4003c00d003202bc00380090ace01ac91a80b5014e3d82003c06b00360354005862f0c6618dc25c849f01f6001c01191fb0131002e06a80a7001e12fc07d800b000d003e00d806b003e00242b380d509be00b401880a3016e03ec0078839002e01e478e40178ace01e402c400f80d6003c003400b802e182a004c00900be045a004c00b00c6017c0108bcb1332280c32780c900120094327849702363a9434f8e890fd1009615a8a03133203b40a0834d0eb21fb48e2869c804303244cc8bcb0a6a0be42568a030c9e002434f87e70fda1cf43b28491015a009c1c5803901a2401474c89848017002c010806900d62bb42e8802180d627b200ec07f14b1000e2ef810100d2006453f801f07ba011401285ad00ae00dc014857b05be17ac2f6864d06da000c6c08035003a06843af87610e7a1f1c3b591a3099207a401080f50b3a013c02880cf0135009601482df00763e0c1828024808b1784061403b806e177c08080ba806f1764014c5e1005201a406e402980d20db416f85df00523e0c3a487611ee900a62f585ed0c9a16bc01487530e9200dc6c040298c9a17b42f580290b5e00ec2f08047181d00ee16f82fb002a1ea491f88e10e76065c15c86c501de1324046403786da0b7c3a987590ea23e543c287ed0ebe3e7c075910d0716023c1c4401d871600741c440298bbe00a201ac875003a41d2014c06902022552010c5df004100760c9801c80071b343a487ed0ec21a7c1c58003071100962bd82df06da193418d874b0e6616d2010c069014e1a5c06d801f020200844f5894f03ce181415a88e0804708d4012401b81ca009200bc23d0049001600280cd038e0014070888e800f005c003803b00923822003ce05006e3c7a002c02500e202842b8857300da022c03a802d000a) (ReplayFast.packedGroup 4 0x441ae800f02020b442fb85f901e6019c0aa4003801e003400280110e6e006408080030bbe17dc2fc85d701e6078c044400f8002004c006801900022814032801d00ba0024000800f247e23847d180150ba21ea40cb84750526034402a8053010d003e02e800103ce255c00d8017001200741b6804b002203546ec8001001e021430789fc803701740f381e3001200741b6801101aa008400d8371080900860008956803b00045084007800e2d6a00dc0a700f5005e00383fa8027001c4f04011800e004c00883fb00ba048c00b807f0212012c03e8e82802f004442a4013948600460088013126d004600c8007002602ac02e810900120034008801724f603e439e802f00821d7c040933322da3fb48e3401780ba0024084800d176a2ef40d48a7f07ca4ccc01780208023001c00980ab130e017408480f9005e004404140138026005c06680070002046402e9323024603fc03e8e76802f004c05380930251004e002801301264d5488387208027001c00985d10039004e002805d00261744069893a8027174402e80130212001c09181111ced004e003805d14de04347d681231ced002665185d10185000e00385310085000600380170036004c006805d0046035c2ec89e5001200044a6800320e2003c4ee853900b5008e00b801b0026)) (q (ReplayFast.packedGroup 2 0x1c00180690032001407a80a1003e0174000800d001227ec4f580fd130e282c40a84930c9e14f40198db705be281c2df90751d4a48fc01e8107051e160c00540098006003407a80092766019416f836d0ca2176405e853d006601cc2ca923e8013000c03480a12611001603480088007007c03480031ac2) (ReplayFast.packedGroup 0 0xd2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28049 : (runProg 6 (evenMask 217) (s28049,get4 s28049 0) p28049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h93 h99 h104 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s28049 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3999 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z905 84),(R (R Z4887 u12 12) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1762,(R (R Z5562 u93 93) u117 117),Z1762,Z1762⟩,⟨(R u120 Z2913 120),(R Z6839 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z267,Z4311,Z267,Z267⟩,⟨(R Z1124 u118 118),Z5197,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2023 71),(R Z5698 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7135 u28 28) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4627,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5301,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2295,Z5996,Z2295,Z2295⟩,⟨Z3441,(R Z7738 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z695,(R (R Z4803 u12 12) u76 76),Z695,Z695⟩,⟨(R Z1604 u79 79),Z5432,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u57 Z2521 57),Z6360,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4044 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),Z4931,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1830,Z5588,Z1830,Z1830⟩,⟨(R u121 Z2952 121),Z6895,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z295,(R Z4387 u93 93),Z295,Z295⟩,⟨(R u71 Z1158 71),Z5217,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z5741,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3257,Z7344,Z3257,Z3257⟩⟩,⟨⟨(R Z488 u76 76),(R Z4719 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1373,(R Z5339 u93 93),Z1373,Z1373⟩,⟨(R u126 Z2380 126),Z6080,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3491,(R Z7794 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1642,Z5463,Z1642,Z1642⟩,⟨Z2596,(R Z6432 u104 104),Z2596,Z2596⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4095,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4983,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1898,Z5620,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z334,Z4440,Z334,Z334⟩,⟨(R (R Z1207 u20 20) u56 56),Z5242,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2175 108),(R Z5807 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3319,Z7453,Z3319,Z3319⟩⟩,⟨⟨Z599,(R (R Z4768 u12 12) u76 76),Z599,Z599⟩,⟨(R u84 Z1435 84),Z5365,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2409,Z6184,Z2409,Z2409⟩,Z3569⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4843 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5502,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2669,Z6500,Z2669,Z2669⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4248,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5027,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5649 u117 117),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z3055 121),Z7053,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4528,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),Z5266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2269 108),(R Z5859 u117 117),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3376,(R (R Z7592 u28 28) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z657,(R (R (R Z4785 u12 12) u76 76) u93 93),Z657,Z657⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨(R Z2451 u79 79),(R Z6276 u104 104),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3616⟩,⟨⟨Z859,(R (R Z4863 u12 12) u76 76),Z859,Z859⟩,⟨Z1741,(R Z5524 u93 93),Z1741,Z1741⟩,⟨Z2836,(R Z6596 u116 116),Z2836,Z2836⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4011 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R (R Z4892 u12 12) u76 76),Z909,Z909⟩,⟨(R u99 Z1794 99),(R (R Z5568 u93 93) u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6854 u116 116),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨Z271,Z4320,Z271,Z271⟩,⟨(R Z1128 u118 118),Z5201,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2053 u56 56),Z5719,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3200 126),Z7185,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z459,Z4648,Z459,Z459⟩,⟨Z1322,(R Z5309 u117 117),Z1322,Z1322⟩,⟨(R (R Z2319 u46 46) u61 61),Z6020,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3447,(R (R Z7743 u28 28) u104 104),Z3447,Z3447⟩⟩,⟨⟨Z701,(R (R Z4808 u12 12) u76 76),Z701,Z701⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5436,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6380,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4059,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z969 u67 67),Z4950,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1839 u35 35) u44 44),(R Z5594 u117 117),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4399 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R Z5224 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z5748 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3261,(R Z7375 u116 116),Z3261,Z3261⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4736 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1389,Z5343,Z1389,Z1389⟩,⟨(R u126 Z2388 126),(R Z6096 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,(R Z7815 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z774,(R (R Z4828 u12 12) u76 76),Z774,Z774⟩,⟨Z1653,Z5472,Z1653,Z1653⟩,⟨(R (R Z2612 u116 116) u118 118),Z6448,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4107 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4990,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1920 u117 117),Z5630,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3021 57),(R Z6990 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4455 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5249,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2202,Z5821,Z2202,Z2202⟩,⟨Z3333,(R Z7486 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z620,(R (R Z4772 u12 12) u76 76),Z620,Z620⟩,⟨Z1461,Z5376,Z1461,Z1461⟩,⟨Z2425,Z6200,Z2425,Z2425⟩,Z3575⟩,⟨⟨(R u1 Z814 1),(R (R Z4848 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5509 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2723 54),(R Z6536 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3837⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4263,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1079,(R Z5032 u117 117),Z1079,Z1079⟩,⟨Z1977,Z5666,Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z7059,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4548,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),(R Z5273 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2274 108),Z5956,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3384,Z7597,Z3384,Z3384⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4789 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1558,Z5417,Z1558,Z1558⟩,⟨Z2463,Z6300,Z2463,Z2463⟩,Z3633⟩,⟨⟨Z884,(R (R Z4869 u12 12) u76 76),Z884,Z884⟩,⟨Z1749,(R Z5534 u93 93),Z1749,Z1749⟩,⟨Z2840,(R Z6668 u116 116),Z2840,Z2840⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4023 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z932,(R (R Z4897 u12 12) u76 76),Z932,Z932⟩,⟨(R u99 Z1805 99),(R Z5575 u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u57 Z2941 57),(R Z6872 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z287,(R Z4356 u117 117),Z287,Z287⟩,⟨(R u7 Z1137 7),Z5207,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z5726,Z2083,Z2083⟩,⟨(R u126 Z3206 126),Z7262,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z472,Z4668,Z472,Z472⟩,⟨Z1338,(R Z5323 u117 117),Z1338,Z1338⟩,⟨Z2334,Z6028,Z2334,Z2334⟩,⟨Z3455,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1633,Z5441,Z1633,Z1633⟩,⟨Z2560,Z6400,Z2560,Z2560⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1001 84),(R Z4962 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z5602,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u121 Z2960 121),Z6929,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4415 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5762,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3294 126),(R Z7413 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4740 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,Z5347,Z1393,Z1393⟩,⟨(R u126 Z2394 126),(R Z6132 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3525⟩,⟨⟨Z782,(R (R Z4832 u12 12) u76 76),Z782,Z782⟩,⟨Z1657,Z5486,Z1657,Z1657⟩,⟨(R Z2634 u35 35),Z6464,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4192,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R Z4998 u117 117),Z1032,Z1032⟩,⟨Z1925,Z5637,Z1925,Z1925⟩,⟨(R u57 Z3031 57),(R (R Z6996 u28 28) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4468,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5254 u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2214 u35 35) u44 44),Z5837,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨Z3351,(R (R Z7529 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z632,(R (R Z4776 u12 12) u76 76),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),Z5385,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,Z6236,Z2432,Z2432⟩,Z3591⟩,⟨⟨(R u65 Z843 65),(R (R Z4853 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,(R Z5513 u93 93),Z1726,Z1726⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6562 u28 28) u116 116),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4283,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1086 54),Z5042,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u7 Z1992 7),Z5674,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7073,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4567,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5281 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2282 108),Z5972,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3390,Z7657,Z3390,Z3390⟩⟩,⟨⟨Z681,(R (R Z4793 u12 12) u76 76),Z681,Z681⟩,⟨Z1569,(R Z5421 u93 93),Z1569,Z1569⟩,⟨(R u108 Z2487 108),Z6328,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3661⟩,⟨⟨(R u84 Z894 84),(R (R Z4876 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1754,(R Z5543 u93 93),Z1754,Z1754⟩,⟨(R Z2848 u56 56),(R Z6688 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4028 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z4922,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5582 u93 93) u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6889,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z291,(R Z4372 u93 93),Z291,Z291⟩,⟨(R u7 Z1145 7),Z5211,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2097 57),Z5732,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3231,Z7298,Z3231,Z3231⟩⟩,⟨⟨Z484,Z4688,Z484,Z484⟩,⟨Z1358,(R Z5332 u93 93),Z1358,Z1358⟩,⟨Z2345,Z6056,Z2345,Z2345⟩,⟨Z3470,(R Z7771 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,Z5453,Z1638,Z1638⟩,⟨(R u54 Z2573 54),(R Z6412 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4084,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),(R Z4971 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1885,Z5611,Z1885,Z1885⟩,⟨(R u121 Z2964 121),Z6937,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4431,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,Z5237,Z1196,Z1196⟩,⟨(R u108 Z2164 108),Z5794,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7442 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R (R Z4746 u12 12) u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u84 Z1425 84),Z5357,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2404,(R Z6164 u116 116),Z2404,Z2404⟩,Z3550⟩,⟨⟨Z800,(R (R Z4837 u12 12) u76 76),Z800,Z800⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5494,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u99 Z2656 99),(R Z6486 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3806⟩⟩,⟨⟨⟨Z141,Z4221,Z141,Z141⟩,⟨Z1049,(R Z5017 u117 117),Z1049,Z1049⟩,⟨Z1937,Z5642,Z1937,Z1937⟩,⟨(R u121 Z3045 121),(R Z7007 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4508,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5261,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5848 u117 117),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3359,(R Z7578 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z4780 u12 12) u76 76) u117 117),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u126 Z1544 126),Z5396,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2441,Z6252,Z2441,Z2441⟩,Z3596⟩,⟨⟨(R u65 Z851 65),(R (R Z4859 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1737,(R (R Z5517 u93 93) u117 117),Z1737,Z1737⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6572,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4291,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z5056,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z5679,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u108 Z3107 108),(R Z7097 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4607 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5293,Z1288,Z1288⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5984,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3424,Z7702,Z3424,Z3424⟩⟩,⟨⟨Z689,(R (R Z4798 u12 12) u76 76),Z689,Z689⟩,⟨Z1597,(R Z5426 u93 93),Z1597,Z1597⟩,⟨Z2507,(R Z6344 u116 116),Z2507,Z2507⟩,Z3690⟩,⟨⟨(R u84 Z901 84),(R (R Z4882 u12 12) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1758,(R Z5553 u93 93),Z1758,Z1758⟩,⟨(R u120 Z2858 120),Z6771,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4000 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R (R Z4888 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1763,(R Z5564 u93 93),Z1763,Z1763⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6848,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z268,(R Z4315 u93 93),Z268,Z268⟩,⟨(R Z1125 u118 118),Z5198,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2035,(R Z5703 u117 117),Z2035,Z2035⟩,⟨(R u126 Z3195 126),(R Z7150 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z436,(R Z4635 u117 117),Z436,Z436⟩,⟨Z1317,Z5302,Z1317,Z1317⟩,⟨Z2310,Z6000,Z2310,Z2310⟩,⟨Z3443,(R (R Z7739 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z696,(R (R Z4804 u12 12) u76 76),Z696,Z696⟩,⟨(R (R Z1605 u79 79) u93 93),Z5433,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u57 Z2524 57),(R Z6362 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4047 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),(R Z4933 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,Z5589,Z1831,Z1831⟩,⟨(R u121 Z2953 121),Z6901,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z296,(R Z4391 u93 93),Z296,Z296⟩,⟨(R u71 Z1161 71),(R Z5218 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z5742,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3258,(R (R Z7360 u28 28) u116 116),Z3258,Z3258⟩⟩,⟨⟨(R Z489 u76 76),(R Z4720 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1379,Z5340,Z1379,Z1379⟩,⟨(R u126 Z2382 126),(R Z6084 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3498,(R Z7803 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4825 u12 12) u76 76) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z5467,Z1649,Z1649⟩,⟨(R (R Z2607 u116 116) u118 118),Z6440,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4099,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4985,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1899,(R Z5621 u117 117),Z1899,Z1899⟩,⟨Z3018,Z6965,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),Z4443,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1209 84),(R Z5243 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2177 108),Z5810,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3321,Z7458,Z3321,Z3321⟩⟩,⟨⟨Z609,(R (R Z4769 u12 12) u76 76),Z609,Z609⟩,⟨(R u84 Z1438 84),Z5367,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2413,Z6188,Z2413,Z2413⟩,Z3570⟩,⟨⟨(R Z808 u79 79),(R (R Z4844 u12 12) u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5504 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2674,Z6512,Z2674,Z2674⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4251,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5029,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5652,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z3056 121),Z7055,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4531,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1244 57),Z5267,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2270 108),(R Z5865 u117 117),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3378,(R Z7594 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z663,(R (R Z4786 u12 12) u76 76),Z663,Z663⟩,⟨Z1554,(R Z5408 u117 117),Z1554,Z1554⟩,⟨(R Z2452 u79 79),Z6284,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3618⟩,⟨⟨Z864,(R (R (R Z4864 u12 12) u76 76) u117 117),Z864,Z864⟩,⟨Z1743,(R (R Z5528 u93 93) u117 117),Z1743,Z1743⟩,⟨Z2837,Z6600,Z2837,Z2837⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4012 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z910,(R (R Z4893 u12 12) u76 76),Z910,Z910⟩,⟨(R u99 Z1796 99),(R Z5571 u93 93),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6857,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z272,Z4328,Z272,Z272⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨(R Z2054 u56 56),Z5720,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3202 126),(R Z7200 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z460,Z4651,Z460,Z460⟩,⟨Z1331,Z5314,Z1331,Z1331⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6022 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3449,(R (R Z7754 u28 28) u104 104),Z3449,Z3449⟩⟩,⟨⟨Z702,(R (R (R Z4809 u12 12) u76 76) u117 117),Z702,Z702⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6384 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4060,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),Z4954,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1842 u35 35) u44 44),Z5597,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨(R u121 Z2957 121),(R Z6922 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4400 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R Z5227 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z5749 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3291 126),(R (R Z7390 u104 104) u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z493,(R (R (R Z4737 u12 12) u76 76) u93 93),Z493,Z493⟩,⟨Z1390,Z5344,Z1390,Z1390⟩,⟨(R u126 Z2390 126),Z6104,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,(R (R Z7835 u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z778,(R (R Z4829 u12 12) u76 76),Z778,Z778⟩,⟨Z1654,Z5475,Z1654,Z1654⟩,⟨Z2613,Z6452,Z2613,Z2613⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4108 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z4993,Z1023,Z1023⟩,⟨(R Z1921 u117 117),Z5631,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3022 57),(R Z6992 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4456 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1217 120),Z5250,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5824 u117 117),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3337,(R Z7491 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z621,(R (R Z4773 u12 12) u76 76),Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5378 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2428,Z6212,Z2428,Z2428⟩,Z3577⟩,⟨⟨(R u1 Z817 1),(R (R Z4849 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,(R Z5510 u93 93),Z1712,Z1712⟩,⟨(R u54 Z2729 54),(R Z6548 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3840⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4264,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u54 Z1080 54),Z5034,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1981 7),Z5667,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),Z7062,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4551,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1254 57),Z5276,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2276 108),Z5960,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3385,(R Z7641 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4790 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1559,(R Z5418 u93 93),Z1559,Z1559⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6304,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3654⟩,⟨⟨(R Z887 u20 20),(R (R Z4870 u12 12) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1750,(R Z5537 u93 93),Z1750,Z1750⟩,⟨Z2842,(R Z6680 u104 104),Z2842,Z2842⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4024 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R (R Z4899 u12 12) u76 76) u117 117),Z935,Z935⟩,⟨(R u99 Z1808 99),(R Z5576 u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u57 Z2945 57),(R Z6875 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,Z4367,Z288,Z288⟩,⟨(R u7 Z1139 7),(R Z5208 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z5728 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),Z7294,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z473,Z4671,Z473,Z473⟩,⟨Z1339,Z5326,Z1339,Z1339⟩,⟨Z2336,Z6036,Z2336,Z2336⟩,⟨Z3456,(R (R Z7766 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1634,Z5444,Z1634,Z1634⟩,⟨(R u54 Z2567 54),Z6404,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4072,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),Z4964,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1859 108),Z5603,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2961 121),Z6931,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4416 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5234 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5774,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7418 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4741 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1421,(R Z5348 u117 117),Z1421,Z1421⟩,⟨Z2396,Z6136,Z2396,Z2396⟩,Z3545⟩,⟨⟨(R Z783 u12 12),(R (R Z4833 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1658,Z5487,Z1658,Z1658⟩,⟨Z2635,Z6472,Z2635,Z2635⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4200 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,(R Z5008 u117 117),Z1034,Z1034⟩,⟨Z1928,Z5638,Z1928,Z1928⟩,⟨(R u57 Z3032 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4473,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1223 120),Z5257,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u99 Z2217 99) 108),Z5838,(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3352,Z7531,Z3352,Z3352⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4777 u12 12) u76 76),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u126 Z1539 126),Z5389,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2433,Z6240,Z2433,Z2433⟩,Z3593⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R Z5514 u93 93),Z1729,Z1729⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6564 u28 28) u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4284,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5043 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5675,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7076,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4575 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),Z5286,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2285 108),Z5976,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3412,(R Z7658 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z683,(R (R Z4794 u12 12) u76 76),Z683,Z683⟩,⟨Z1584,(R Z5423 u93 93),Z1584,Z1584⟩,⟨(R u108 Z2493 108),(R Z6332 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3663⟩,⟨⟨Z895,(R (R Z4877 u12 12) u76 76),Z895,Z895⟩,⟨Z1755,(R (R Z5547 u93 93) u117 117),Z1755,Z1755⟩,⟨(R Z2849 u56 56),(R Z6704 u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4031 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z4925,Z943,Z943⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R Z5583 u93 93) u117 117),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u121 Z2949 121),(R Z6891 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z292,(R Z4379 u93 93),Z292,Z292⟩,⟨(R u7 Z1146 7),Z5212,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R Z5734 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7301,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z485,Z4691,Z485,Z485⟩,⟨(R Z1363 u28 28),(R Z5334 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2346,Z6060,Z2346,Z2346⟩,⟨Z3471,(R Z7774 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1639,Z5458,Z1639,Z1639⟩,⟨Z2576,Z6416,Z2576,Z2576⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4087,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),(R (R Z4975 u93 93) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1888,Z5616,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6940,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4432,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),Z5238,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2166 108),Z5800,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7444 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z4747 u12 12) u76 76) u117 117),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1427,Z5358,Z1427,Z1427⟩,⟨Z2405,Z6172,Z2405,Z2405⟩,Z3563⟩,⟨⟨Z804,(R (R Z4838 u12 12) u76 76),Z804,Z804⟩,⟨(R u65 Z1692 65),(R Z5495 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2658 99),(R Z6488 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4236,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1070 u93 93),Z5021,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u54 Z1940 54),(R Z5643 u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z3046 121),Z7024,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4515,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),Z5262,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u99 Z2224 99) 108),(R Z5853 u117 117),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3372,(R Z7588 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z652,(R (R Z4782 u12 12) u76 76),Z652,Z652⟩,⟨(R u126 Z1545 126),Z5397,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2444,(R Z6256 u28 28),Z2444,Z2444⟩,Z3613⟩,⟨⟨(R u65 Z853 65),(R (R Z4860 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1738,(R Z5519 u93 93),Z1738,Z1738⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6580,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4300 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,Z5193,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5683 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 Z3116 108),(R Z7129 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z427 65),Z4619,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5294 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5988,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3425,(R Z7733 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z690,(R (R (R Z4799 u12 12) u76 76) u93 93),Z690,Z690⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5427 u93 93) u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u57 Z2509 57),Z6348,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨(R u84 Z902 84),(R (R Z4883 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1759,(R (R Z5555 u93 93) u117 117),Z1759,Z1759⟩,⟨(R u120 Z2859 120),(R Z6774 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R (R Z3993 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4004 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,(R (R Z4889 u12 12) u76 76),Z907,Z907⟩,⟨Z1764,(R Z5565 u93 93),Z1764,Z1764⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6851 u104 104),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z269,(R Z4316 u93 93),Z269,Z269⟩,⟨(R Z1126 u118 118),Z5199,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2041,Z5711,Z2041,Z2041⟩,⟨(R u126 Z3198 126),Z7173,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z440,Z4644,Z440,Z440⟩,⟨Z1319,(R Z5303 u117 117),Z1319,Z1319⟩,⟨(R (R Z2316 u46 46) u61 61),Z6008,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,(R Z7740 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z699,(R (R Z4806 u12 12) u76 76),Z699,Z699⟩,⟨Z1606,Z5434,Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z6364 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4048 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z4944,Z958,Z958⟩,⟨Z1834,Z5590,Z1834,Z1834⟩,⟨(R u121 Z2954 121),Z6911,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z298,(R Z4392 u93 93),Z298,Z298⟩,⟨(R u71 Z1163 71),Z5221,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R Z5743 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3259,Z7367,Z3259,Z3259⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4734 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1384,Z5341,Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z6092,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3500,(R Z7806 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z758,(R (R Z4826 u12 12) u76 76),Z758,Z758⟩,⟨Z1651,Z5468,Z1651,Z1651⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6442 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4987 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1902,Z5626,Z1902,Z1902⟩,⟨(R u57 Z3019 57),Z6976,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4447,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 Z1212 120),Z5246,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2187,Z5817,Z2187,Z2187⟩,⟨Z3325,(R Z7459 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z615,(R (R (R Z4770 u12 12) u76 76) u93 93),Z615,Z615⟩,⟨(R Z1443 u76 76),(R Z5369 u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2418,Z6192,Z2418,Z2418⟩,Z3572⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R (R Z4845 u12 12) u76 76) u117 117),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5505 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2680,(R Z6516 u104 104),Z2680,Z2680⟩,Z3833⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4252,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1076,Z5030,Z1076,Z1076⟩,⟨(R Z1975 u118 118),Z5661,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3057 121),Z7056,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z387,(R Z4540 u117 117),Z387,Z387⟩,⟨(R u57 Z1245 57),Z5269,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2271 108),Z5868,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3380,(R (R Z7595 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4787 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1555,Z5411,Z1555,Z1555⟩,⟨(R Z2453 u79 79),Z6292,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3619⟩,⟨⟨Z873,(R (R Z4867 u12 12) u76 76),Z873,Z873⟩,⟨Z1744,(R Z5531 u93 93),Z1744,Z1744⟩,⟨Z2838,(R Z6656 u104 104),Z2838,Z2838⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4019 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z915,(R (R (R Z4894 u12 12) u76 76) u117 117),Z915,Z915⟩,⟨(R u99 Z1797 99),(R Z5572 u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u57 Z2939 57),Z6860,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z285,Z4340,Z285,Z285⟩,⟨(R u7 Z1132 7),Z5203,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2055 u56 56),(R Z5721 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3203 126),(R Z7217 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4659 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1336,Z5321,Z1336,Z1336⟩,⟨(R Z2321 u61 61),(R Z6024 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3451,(R Z7756 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z703,(R (R Z4811 u12 12) u76 76),Z703,Z703⟩,⟨(R (R Z1631 u28 28) u64 64),Z5438,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6394 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4067 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),Z4955,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z5599,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨(R u121 Z2958 121),Z6923,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4407 u93 93) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R Z5229 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z5752,Z2136,Z2136⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7402,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z509,(R (R Z4738 u12 12) u76 76),Z509,Z509⟩,⟨Z1391,Z5345,Z1391,Z1391⟩,⟨(R u126 Z2391 126),Z6112,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,(R (R Z7846 u104 104) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4830 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1655,Z5476,Z1655,Z1655⟩,⟨Z2620,(R Z6456 u28 28),Z2620,Z2620⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,Z4996,Z1025,Z1025⟩,⟨(R Z1923 u117 117),Z5632,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3029 57),(R Z6993 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4463,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),Z5252,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2212 u44 44),Z5826,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3339,(R Z7510 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z623,(R (R Z4774 u12 12) u76 76),Z623,Z623⟩,⟨(R (R Z1470 u30 30) u61 61),Z5381,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,Z6224,Z2429,Z2429⟩,Z3579⟩,⟨⟨(R u1 Z823 1),(R (R Z4850 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R Z5511 u93 93),Z1723,Z1723⟩,⟨Z2735,(R (R Z6550 u28 28) u104 104),Z2735,Z2735⟩,Z3854⟩⟩,⟨⟨⟨Z194,Z4271,Z194,Z194⟩,⟨Z1082,Z5035,Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z5668 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3069,Z7070,Z3069,Z3069⟩⟩,⟨⟨(R u1 Z398 1),Z4552,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5279,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2279 108),Z5964,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3386,(R Z7649 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z679,(R (R Z4791 u12 12) u76 76),Z679,Z679⟩,⟨Z1560,(R Z5419 u93 93),Z1560,Z1560⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6312 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3656⟩,⟨⟨(R u84 Z891 84),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1752,(R (R Z5538 u93 93) u117 117),Z1752,Z1752⟩,⟨Z2843,(R (R Z6682 u104 104) u116 116),Z2843,Z2843⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4025 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4900 u12 12) u76 76) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5577 u93 93) u117 117),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u57 Z2946 57),(R Z6881 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,Z4368,Z289,Z289⟩,⟨(R u7 Z1141 7),Z5209,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z5730,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z7295,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z476,(R Z4679 u117 117),Z476,Z476⟩,⟨Z1340,(R Z5327 u93 93),Z1340,Z1340⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨Z3458,(R Z7767 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1635,Z5445,Z1635,Z1635⟩,⟨Z2570,Z6408,Z2570,Z2570⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4080,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),Z4965,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,(R Z5604 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z6934,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4419 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5235,Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5775 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3302 126),(R Z7421 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z519,(R (R Z4743 u12 12) u76 76),Z519,Z519⟩,⟨(R u84 Z1422 84),Z5351,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,(R Z6152 u104 104),Z2401,Z2401⟩,Z3546⟩,⟨⟨Z798,(R (R (R Z4834 u12 12) u76 76) u117 117),Z798,Z798⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨(R Z2637 u35 35),(R Z6476 u104 104),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4204,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,Z5015,Z1038,Z1038⟩,⟨Z1931,(R Z5639 u117 117),Z1931,Z1931⟩,⟨(R u57 Z3033 57),Z7001,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4475,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1224 120),Z5258,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5839 u117 117),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3353,(R Z7537 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4778 u12 12) u76 76),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 Z1541 126),Z5391,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2435,Z6244,Z2435,Z2435⟩,Z3594⟩,⟨⟨(R u65 Z847 65),(R (R Z4857 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1734,(R Z5515 u93 93),Z1734,Z1734⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6566 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4288,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1089 54),(R Z5047 u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1997 7),(R Z5676 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7079,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4576 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5288 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2289 108),Z5978,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3413,(R Z7676 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z686,(R (R (R Z4795 u12 12) u76 76) u117 117),Z686,Z686⟩,⟨Z1586,(R Z5424 u93 93),Z1586,Z1586⟩,⟨(R u108 Z2499 108),Z6340,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3670⟩,⟨⟨Z897,(R (R (R Z4879 u12 12) u76 76) u117 117),Z897,Z897⟩,⟨Z1756,(R Z5550 u93 93),Z1756,Z1756⟩,⟨(R u120 Z2856 120),Z6708,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4035 u12 12) u76 76) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),Z4926,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5586 u93 93),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2950 121),Z6892,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z293,(R Z4380 u93 93),Z293,Z293⟩,⟨(R u7 Z1148 7),Z5214,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),Z5738,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7322 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z486,(R Z4715 u117 117),Z486,Z486⟩,⟨(R Z1364 u28 28),(R Z5335 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2347,(R Z6064 u28 28),Z2347,Z2347⟩,⟨Z3472,(R Z7788 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1640,(R Z5460 u117 117),Z1640,Z1640⟩,⟨(R u54 Z2579 54),Z6428,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),(R Z4977 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1893,Z5617,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6944 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4435,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5239,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2171,Z5802,Z2171,Z2171⟩,⟨(R u126 Z3306 126),(R Z7447 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4749 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u84 Z1429 84),(R Z5359 u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2407,Z6176,Z2407,Z2407⟩,Z3564⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4839 u12 12) u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u65 Z1694 65),Z5498,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z6492,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4240 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1072 u117 117),Z5024,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1957,Z5646,Z1957,Z1957⟩,⟨(R u121 Z3047 121),Z7026,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4523,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,Z5263,Z1235,Z1235⟩,⟨(R u99 Z2230 99),Z5856,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3373,(R Z7589 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z653,(R (R Z4783 u12 12) u76 76),Z653,Z653⟩,⟨(R u126 Z1546 126),Z5403,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u79 79),Z6260,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3614⟩,⟨⟨(R u65 Z854 65),(R (R Z4861 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1739,(R Z5522 u93 93),Z1739,Z1739⟩,⟨(R (R u54 Z2795 54) u56 56),(R Z6584 u104 104),(R (R u54 Z2795 54) u56 56),(R (R u54 Z2795 54) u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4307,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z5195,Z1114,Z1114⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5686,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R Z3119 u116 116),(R (R Z7132 u28 28) u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4623,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5298,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z5990 u28 28),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3427,(R Z7735 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z692,(R (R Z4800 u12 12) u76 76),Z692,Z692⟩,⟨(R (R Z1602 u79 79) u93 93),(R Z5429 u93 93),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u57 Z2512 57),Z6350,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3692⟩,⟨⟨(R u84 Z903 84),(R (R Z4884 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1760,(R Z5559 u93 93),Z1760,Z1760⟩,⟨(R u120 Z2860 120),(R Z6777 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4008 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,(R (R (R Z4890 u12 12) u76 76) u117 117),Z908,Z908⟩,⟨(R u99 Z1793 99),(R Z5566 u93 93),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6853,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z270,Z4319,Z270,Z270⟩,⟨(R Z1127 u118 118),Z5200,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2052,(R Z5713 u117 117),Z2052,Z2052⟩,⟨(R u126 Z3199 126),Z7179,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z450,Z4647,Z450,Z450⟩,⟨Z1320,(R Z5308 u117 117),Z1320,Z1320⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6012 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,(R Z7742 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z700,(R (R Z4807 u12 12) u76 76),Z700,Z700⟩,⟨Z1614,Z5435,Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z6368,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4056,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,Z4946,Z961,Z961⟩,⟨Z1837,Z5592,Z1837,Z1837⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4396 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),(R Z5222 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z5746,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3260,(R Z7372 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z491,(R (R Z4735 u12 12) u76 76),Z491,Z491⟩,⟨Z1388,Z5342,Z1388,Z1388⟩,⟨(R u126 Z2386 126),(R Z6094 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R Z7809 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z768,(R (R Z4827 u12 12) u76 76),Z768,Z768⟩,⟨Z1652,(R Z5469 u117 117),Z1652,Z1652⟩,⟨(R Z2611 u118 118),(R Z6444 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4105 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4989,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1919,(R Z5628 u117 117),Z1919,Z1919⟩,⟨(R u57 Z3020 57),(R Z6980 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4453 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),Z5248,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2189,(R Z5819 u117 117),Z2189,Z2189⟩,⟨Z3326,(R Z7466 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z618,(R (R Z4771 u12 12) u76 76),Z618,Z618⟩,⟨Z1458,Z5372,Z1458,Z1458⟩,⟨Z2423,(R Z6196 u28 28),Z2423,Z2423⟩,Z3574⟩,⟨⟨Z811,(R (R Z4847 u12 12) u76 76),Z811,Z811⟩,⟨(R u65 Z1703 65),Z5508,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6524,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4259 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1077,Z5031,Z1077,Z1077⟩,⟨(R (R Z1976 u104 104) u118 118),Z5662,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z3058 121),(R Z7058 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4547,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5271,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2273 108),(R Z5871 u117 117),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3382,(R Z7596 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4788 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1557,(R Z5414 u117 117),Z1557,Z1557⟩,⟨Z2454,Z6296,Z2454,Z2454⟩,Z3620⟩,⟨⟨Z882,(R (R Z4868 u12 12) u76 76),Z882,Z882⟩,⟨Z1746,(R Z5532 u93 93),Z1746,Z1746⟩,⟨Z2839,Z6664,Z2839,Z2839⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4020 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R (R Z4896 u12 12) u76 76),Z917,Z917⟩,⟨(R u99 Z1799 99),(R (R Z5573 u93 93) u117 117),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u57 Z2940 57),(R Z6869 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z286,Z4348,Z286,Z286⟩,⟨(R u7 Z1135 7),(R Z5204 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2056 u56 56),Z5723,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z3205 126),(R Z7251 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4667,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1337,Z5322,Z1337,Z1337⟩,⟨Z2332,Z6026,Z2332,Z2332⟩,⟨Z3452,(R (R Z7757 u28 28) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z704,(R (R Z4812 u12 12) u76 76),Z704,Z704⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5439 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6398,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4068 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),Z4961,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1848 99),Z5600,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2959 121),Z6926,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4408 u93 93) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z5230 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,Z5756,Z2145,Z2145⟩,⟨(R u126 Z3293 126),(R Z7409 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z512,(R (R Z4739 u12 12) u76 76),Z512,Z512⟩,⟨Z1392,Z5346,Z1392,Z1392⟩,⟨(R u126 Z2393 126),Z6128,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3521⟩,⟨⟨(R Z780 u12 12),(R (R Z4831 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1656,Z5480,Z1656,Z1656⟩,⟨Z2626,Z6460,Z2626,Z2626⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1027,Z4997,Z1027,Z1027⟩,⟨Z1924,(R Z5634 u117 117),Z1924,Z1924⟩,⟨(R u57 Z3030 57),(R Z6995 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4467,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),Z5253,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5833 u117 117),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3341,(R Z7520 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z625,(R (R Z4775 u12 12) u76 76),Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),Z5384,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2430,Z6232,Z2430,Z2430⟩,Z3589⟩,⟨⟨(R u65 Z840 65),(R (R Z4852 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,(R Z5512 u93 93),Z1724,Z1724⟩,⟨(R Z2745 u61 61),(R Z6560 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4272,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1083 54),(R Z5038 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1987 7),Z5671,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R Z7072 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z402 1),Z4555,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),Z5280,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2280 108),Z5968,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3388,(R (R Z7650 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z680,(R (R Z4792 u12 12) u76 76),Z680,Z680⟩,⟨Z1566,(R Z5420 u93 93),Z1566,Z1566⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6316,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3658⟩,⟨⟨(R u84 Z892 84),(R (R Z4875 u12 12) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1753,(R Z5541 u93 93),Z1753,Z1753⟩,⟨(R Z2846 u56 56),(R Z6686 u104 104),(R Z2846 u56 56),(R Z2846 u56 56)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4027 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R (R Z4903 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5579 u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u57 Z2947 57),Z6887,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,(R Z4371 u93 93),Z290,Z290⟩,⟨(R u7 Z1143 7),Z5210,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z5731,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,(R Z7297 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z483,Z4687,Z483,Z483⟩,⟨Z1341,(R Z5328 u93 93),Z1341,Z1341⟩,⟨Z2344,Z6048,Z2344,Z2344⟩,⟨Z3469,(R (R Z7768 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,(R Z5450 u117 117),Z1637,Z1637⟩,⟨(R u54 Z2572 54),(R Z6410 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4083,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),(R Z4968 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1879,Z5607,Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z6936 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4420 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1184,Z5236,Z1184,Z1184⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5785 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3303 126),Z7425,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z535,(R (R Z4745 u12 12) u76 76),Z535,Z535⟩,⟨Z1424,Z5354,Z1424,Z1424⟩,⟨Z2402,(R Z6162 u116 116),Z2402,Z2402⟩,Z3547⟩,⟨⟨Z799,(R (R Z4836 u12 12) u76 76),Z799,Z799⟩,⟨(R u1 Z1666 1),Z5493,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2651 99),Z6484,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4212,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1046,Z5016,Z1046,Z1046⟩,⟨(R u54 Z1936 54),Z5641,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3034 57),Z7003,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4477,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5260,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u108 Z2222 108),Z5841,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3355,(R Z7568 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4779 u12 12) u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1542 126),Z5395,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2439,Z6248,Z2439,Z2439⟩,Z3595⟩,⟨⟨(R u65 Z849 65),(R (R Z4858 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1735,(R Z5516 u93 93),Z1735,Z1735⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6568 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4289,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R Z5053 u117 117),Z1103,Z1103⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5678,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7080 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4587,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u93 93),Z5290,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5980,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3422,Z7699,Z3422,Z3422⟩⟩,⟨⟨Z687,(R (R Z4797 u12 12) u76 76),Z687,Z687⟩,⟨Z1588,(R Z5425 u93 93),Z1588,Z1588⟩,⟨(R Z2504 u104 104),(R Z6342 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3689⟩,⟨⟨Z899,(R (R Z4881 u12 12) u76 76),Z899,Z899⟩,⟨Z1757,(R Z5551 u93 93),Z1757,Z1757⟩,⟨(R u120 Z2857 120),(R Z6710 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4036 u12 12) u76 76) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),Z4929,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1818,Z5587,Z1818,Z1818⟩,⟨(R u121 Z2951 121),Z6893,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z294,(R Z4383 u93 93),Z294,Z294⟩,⟨(R u7 Z1149 7),Z5216,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z5739 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7337,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4716 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1372,(R (R Z5336 u93 93) u117 117),Z1372,Z1372⟩,⟨(R u126 Z2377 126),Z6068,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3475,(R (R Z7789 u104 104) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,Z5462,Z1641,Z1641⟩,⟨(R Z2584 u58 58),(R Z6430 u104 104),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4091,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),(R Z4978 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1897,Z5619,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6957 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4439,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R Z1206 u56 56),Z5241,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 Z2173 108),Z5806,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3318,(R (R Z7451 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z4750 u12 12) u76 76),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u84 Z1431 84),Z5362,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2408,Z6180,Z2408,Z2408⟩,Z3566⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4841 u12 12) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u65 Z1695 65),(R Z5499 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,(R Z6496 u28 28),Z2668,Z2668⟩,Z3824⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4247,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5025 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5648 u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z3048 121),Z7037,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4524,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R Z5264 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 Z2233 99),(R Z5858 u117 117),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z654,(R (R Z4784 u12 12) u76 76),Z654,Z654⟩,⟨(R Z1547 u93 93),(R Z5404 u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2450 u79 79),Z6272,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3615⟩,⟨⟨(R u65 Z856 65),(R (R Z4862 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1740,(R Z5523 u93 93),Z1740,Z1740⟩,⟨Z2825,Z6592,Z2825,Z2825⟩,Z3868⟩⟩,⟨⟨⟨Z247,Z4308,Z247,Z247⟩,⟨Z1119,Z5196,Z1119,Z1119⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5694 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4624,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5299 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5992 u28 28),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3428,(R (R Z7736 u28 28) u104 104),Z3428,Z3428⟩⟩,⟨⟨Z693,(R (R Z4802 u12 12) u76 76),Z693,Z693⟩,⟨(R (R Z1603 u79 79) u93 93),(R Z5430 u93 93),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u57 Z2518 57),Z6356,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3694⟩,⟨⟨(R u84 Z904 84),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1761,(R Z5560 u93 93),Z1761,Z1761⟩,⟨(R Z2877 u117 117),(R Z6808 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28049 ok28049)
