import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s18832 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810733700605444124) (lf 155653) (lf 155653)) (node (lf 11208532105) (lf 14630764634) (lf 11208532105) (lf 11208532105)) (node (lf 1531272257522401300) (lf 936849887629803542) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3375445)) (node (node (lf 1187975) (lf 8264952087519248678956) (lf 1187975) (lf 1187975)) (node (lf 819754100241744018) (lf 1035940071595622476) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825498701911) (lf 1071961177267748926) (lf 69825498701911) (lf 69825498701911)) (lf 864774695634010119)) (node (node (lf 7822230220957885309074) (lf 105565196386356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526449) (lf 1117024657037197418) (lf 12953526449) (lf 12953526449)) (node (lf 1679533) (lf 122059750096976) (lf 1679533) (lf 1679533)) (lf 1138794)) (node (node (lf 12953313433) (lf 8855301946572114755638) (lf 12953313433) (lf 12953313433)) (node (lf 42336231399437) (lf 122054918258696) (lf 42336231399437) (lf 42336231399437)) (lf 16711876792) (lf 123155503644696))) (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 16643981418) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 103367511432038939215151126) (lf 118757322850326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440993)) (node (node (lf 5435957261) (lf 105564659515436) (lf 5435957261) (lf 5435957261)) (node (lf 11437260579116744491030) (lf 1080980466318524500) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025179345) (lf 999913478834339920) (lf 123710025179345) (lf 123710025179345)) (lf 10470121500)) (node (node (lf 48929945329673) (lf 8486367063997741006900) (lf 48929945329673) (lf 48929945329673)) (node (lf 5704884293) (lf 8191020976244990836744) (lf 5704884293) (lf 5704884293)) (lf 131407076245678) (lf 1035944471588290644)) (node (node (lf 1335331) (lf 8265123229802647207990) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 93467883945996) (lf 5436465227) (lf 5436465227)) (lf 3293449) (lf 7822338305145354944536))) (node (node (node (lf 13221666949) (lf 918820093004709916) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 1008911876090413120) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120901717) (lf 7231979450987862016036) (lf 8120901717) (lf 8120901717)) (lf 3408241)) (node (node (lf 10134659219) (lf 8486367059599694495788) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 125351439925334) (lf 12953526455) (lf 12953526455)) (node (lf 195719848542244) (lf 7969903271426765963326) (lf 195719848542244) (lf 195719848542244)) (lf 1026915279751708683)) (node (node (lf 1269787) (lf 1008905279020646452) (lf 1269787) (lf 1269787)) (node (lf 6912925767) (lf 93467615510536) (lf 6912925767) (lf 6912925767)) (lf 1666396739890462770) (lf 136348770959466)) (node (node (lf 1351717) (lf 12885606464) (lf 1351717) (lf 1351717)) (node (lf 6510223439) (lf 7010438369321756573716) (lf 6510223439) (lf 6510223439)) (lf 3490073) (lf 83571340132376))) (node (node (node (lf 614411) (lf 1008892086894460956) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 1026926276613275712) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007576) (lf 12349423658) (lf 136354476007576) (lf 136354476007576)) (lf 3187075)) (node (node (lf 99516071190675) (lf 8486529189186280128556) (lf 99516071190675) (lf 99516071190675)) (node (lf 532509) (lf 9150612004428334268512) (lf 532509) (lf 532509)) (node (lf 135805189808295) (lf 8191291225207982391364) (lf 135805189808295) (lf 135805189808295)) (lf 954863182198259719)) (node (node (lf 4228112407) (lf 112162400469046) (lf 4228112407) (lf 4228112407)) (node (lf 5973254153) (lf 7305793433487435923464) (lf 5973254153) (lf 5973254153)) (lf 7986798679) (lf 774702707247513624)) (node (node (lf 12148056197) (lf 123159530176596) (lf 12148056197) (lf 12148056197)) (node (lf 1080987069898653840) (lf 107762072190996) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3359031) (lf 6715389547731715719196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855247889082935050268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589989) (lf 131956428636256) (lf 12416589989) (lf 12416589989)) (node (lf 119311307415701) (lf 1071957876451164182) (lf 119311307415701) (lf 119311307415701)) (lf 3359063)) (node (node (lf 1302667) (lf 8855247897879028072492) (lf 1302667) (lf 1302667)) (node (lf 1387137825643986964) (lf 1026937269984608340) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364418591) (lf 999906881764573252) (lf 69825364418591) (lf 69825364418591)) (lf 954846692946640920)) (node (node (lf 30238650343447) (lf 119858847760436) (lf 30238650343447) (lf 30238650343447)) (node (lf 13356277955) (lf 6272523563778688778248) (lf 13356277955) (lf 13356277955)) (lf 69826572574827) (lf 918839882200645639)) (node (node (lf 15100780697) (lf 8486421108292781178934) (lf 15100780697) (lf 15100780697)) (node (lf 1495237412451287052) (lf 7674512144379207122956) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1720444884563509310) (lf 131951596797976))) (node (node (node (lf 872488965) (lf 119857237147676) (lf 872488965) (lf 872488965)) (node (lf 94569476931722) (lf 7822338327135587500096) (lf 94569476931722) (lf 94569476931722)) (node (lf 53332287348821) (lf 891813891624452122) (lf 53332287348821) (lf 53332287348821)) (lf 3391845)) (node (node (lf 9731940489) (lf 119858310889516) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 1117009264277127252) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709958062288) (lf 14497022040) (lf 123709958062288) (lf 123709958062288)) (lf 1026906483658555399)) (node (node (lf 14563877015) (lf 7822338320538517733428) (lf 14563877015) (lf 14563877015)) (node (lf 117111747289283) (lf 7010438362724686807048) (lf 117111747289283) (lf 117111747289283)) (lf 202317723467824) (lf 126452897726550)) (node (node (lf 2886000675) (lf 8486529194683838267446) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 891813890684928012) (lf 6375989319) (lf 6375989319)) (lf 3293453) (lf 918817895323631640))) (node (node (node (lf 73735) (lf 954848888681562140) (lf 73735) (lf 73735)) (node (lf 7449485359) (lf 1080969471202082880) (lf 7449485359) (lf 7449485359)) (node (lf 6510288921) (lf 118758262374436) (lf 6510288921) (lf 6510288921)) (lf 3506545)) (node (node (lf 12013723795) (lf 7822338316140471222316) (lf 12013723795) (lf 12013723795)) (node (lf 106115288703129) (lf 126452293746774) (lf 106115288703129) (lf 106115288703129)) (node (lf 125909249589412) (lf 8191327250706466537534) (lf 125909249589412) (lf 125909249589412)) (lf 12080734260)) (node (node (lf 711654513434574986) (lf 98964502921268) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1035941177349128326) (lf 891813890416492552) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859795) (lf 8486204919017992585240)) (node (node (lf 55528357404677) (lf 126456722931776) (lf 55528357404677) (lf 55528357404677)) (node (lf 62128917192781) (lf 6272631656766815633428) (lf 62128917192781) (lf 62128917192781)) (lf 3162407) (lf 981868288764755992))) (node (node (node (lf 1663115) (lf 1026906485403975708) (lf 1663115) (lf 1663115)) (node (lf 11216124826914795126800) (lf 105561572851776) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 50033349713947) (lf 891813893100847152) (lf 50033349713947) (lf 50033349713947)) (lf 3383707)) (node (node (lf 117110136283283) (lf 1035922479409578028) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 1035951068054077536) (lf 1564735) (lf 1564735)) (node (lf 1108012517094375590) (lf 130855037943876) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1008906381149601846)) (node (node (lf 1302679) (lf 125356540198966) (lf 1302679) (lf 1302679)) (node (lf 1477229061658411016) (lf 107761266884616) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 16712130743) (lf 8486313005409049673752)) (node (node (lf 125906229436549) (lf 136353669906516) (lf 125906229436549) (lf 125906229436549)) (node (lf 6107619411) (lf 114359142055956) (lf 6107619411) (lf 6107619411)) (lf 3350935) (lf 7822194192156302082076)))) (node (node (node (node (lf 1335429) (lf 7084369465202851627036) (lf 1335429) (lf 1335429)) (node (lf 828759099600830600) (lf 15301689444) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117112082825364) (lf 104463671476246) (lf 117112082825364) (lf 117112082825364)) (lf 3391835)) (node (node (lf 1433735) (lf 7084369473998944649260) (lf 1433735) (lf 1433735)) (node (lf 101716973625493) (lf 1117009263874195540) (lf 101716973625493) (lf 101716973625493)) (node (lf 123160269373598) (lf 936857586492899398) (lf 123160269373598) (lf 123160269373598)) (lf 1035911486239457304)) (node (node (lf 711652314142883974) (lf 12080463924) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13624729795) (lf 7674476113383164837896) (lf 13624729795) (lf 13624729795)) (lf 69826438324327) (lf 105560230330375)) (node (node (lf 15101075609) (lf 8412670160794827784246) (lf 15101075609) (lf 15101075609)) (node (lf 114912724082829) (lf 6493929530858903093260) (lf 114912724082829) (lf 114912724082829)) (lf 3318163) (lf 7822284261949826400280))) (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (node (lf 3288703019) (lf 8486421113790339317824) (lf 3288703019) (lf 3288703019)) (node (lf 6510288983) (lf 108861986488346) (lf 6510288983) (lf 6510288983)) (lf 3424615)) (node (node (lf 1187977) (lf 11543593004) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925142) (lf 119853881704534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 7305793463174249873470) (lf 7181492323) (lf 7181492323)) (lf 11543085063)) (node (node (lf 101715094446217) (lf 8855355988668131672116) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377182341) (lf 828747002958528520) (lf 125908377182341) (lf 125908377182341)) (lf 16174948529) (lf 1008926172627337306)) (node (node (lf 11476967587) (lf 1035927978309894198) (lf 11476967587) (lf 11476967587)) (node (lf 16040730831) (lf 7231979437793722482700) (lf 16040730831) (lf 16040730831)) (lf 3326223) (lf 954846691000483864))) (node (node (node (lf 1122439) (lf 8855392004271011168284) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 8412724209487914467392) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930389) (lf 104464745218086) (lf 136904298930389) (lf 136904298930389)) (lf 3252619)) (node (node (lf 29138736029715) (lf 8265096202707324796972) (lf 29138736029715) (lf 29138736029715)) (node (lf 136901614280857) (lf 8486511200076538052698) (lf 136901614280857) (lf 136901614280857)) (node (lf 13208400242012121219110) (lf 130854635290686) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 1008905281637974068)) (node (node (lf 1286173) (lf 8855464075059188760628) (lf 1286173) (lf 1286173)) (node (lf 5436399685) (lf 999900281473581064) (lf 5436399685) (lf 5436399685)) (lf 2023543) (lf 702645113209454616)) (node (node (lf 88255274414894044026257412) (lf 12885934144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 62128917192721) (lf 891813891221798932) (lf 62128917192721) (lf 62128917192721)) (lf 3195179) (lf 1008889887871205400))) (node (node (node (lf 81000833945388945089052676) (lf 9150666010240467468316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174817457) (lf 1026932871938097228) (lf 16174817457) (lf 16174817457)) (node (lf 122060489244874) (lf 108863462883376) (lf 122060489244874) (lf 122060489244874)) (lf 3506559)) (node (node (lf 117108257235077) (lf 7527091336166825705524) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565935550638) (lf 8855473108646722584676) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630363545429098538) (lf 114362497499206) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 14228217940)) (node (node (lf 12819095707) (lf 136351656640566) (lf 12819095707) (lf 12819095707)) (node (lf 120410282221763) (lf 108860778528776) (lf 120410282221763) (lf 120410282221763)) (lf 25233924214) (lf 100065759117336)) (node (node (lf 10846928735012479320070) (lf 15435874390) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295916739) (lf 6272631657866327261206) (lf 14295916739) (lf 14295916739)) (lf 3457353) (lf 774704904928591900)))) (node (node (node (node (lf 1597575) (lf 8412535038512355262492) (lf 1597575) (lf 1597575)) (node (lf 101166882275464) (lf 15435907174) (lf 101166882275464) (lf 101166882275464)) (node (lf 48934106488855) (lf 7969885235038023893014) (lf 48934106488855) (lf 48934106488855)) (lf 3318163)) (node (node (lf 1695919) (lf 8043600165833586163756) (lf 1695919) (lf 1695919)) (node (lf 101167217803412) (lf 1035944469642133588) (lf 101167217803412) (lf 101167217803412)) (node (lf 53332690018385) (lf 1071965575314260038) (lf 53332690018385) (lf 53332690018385)) (lf 83571944439832)) (node (node (lf 1253401) (lf 7527136372163099492404) (lf 1253401) (lf 1253401)) (node (lf 15235375299) (lf 828743704423596040) (lf 15235375299) (lf 15235375299)) (lf 131957436235982) (lf 112159515033676)) (node (node (lf 1008911880251736216) (lf 1026920777310191670) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 14027432133) (lf 7674521151578461880332) (lf 14027432133) (lf 14027432133)) (lf 3547567) (lf 864774698452910104))) (node (node (node (lf 13221568645) (lf 8412580074508629049372) (lf 13221568645) (lf 13221568645)) (node (lf 3288703013) (lf 954868679890862144) (lf 3288703013) (lf 3288703013)) (node (lf 5973401625) (lf 93469494558756) (lf 5973401625) (lf 5973401625)) (lf 3441003)) (node (node (lf 1712273) (lf 7527136367765052981292) (lf 1712273) (lf 1712273)) (node (lf 106115288719541) (lf 1035951066443415638) (lf 106115288719541) (lf 106115288719541)) (node (lf 15504007363) (lf 7969885257028256448574) (lf 15504007363) (lf 15504007363)) (lf 918828887084204043)) (node (node (lf 14563877001) (lf 8486457135990288580660) (lf 14563877001) (lf 14563877001)) (node (lf 1026937276495052932) (lf 6493992579054663139336) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 974899) (lf 123154631475296)) (node (node (lf 12013854883) (lf 1080963974583681078) (lf 12013854883) (lf 12013854883)) (node (lf 14966972615) (lf 7674728317161321299980) (lf 14966972615) (lf 14966972615)) (lf 3293463) (lf 981868287690981400))) (node (node (node (lf 9739988966106397196292) (lf 85769021210652) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226795) (lf 1008911878103760960) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007636) (lf 122056931524646) (lf 136354476007636) (lf 136354476007636)) (lf 3449251)) (node (node (lf 46732801155093) (lf 1116987273641639980) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 119855224012890) (lf 16711622809) (lf 16711622809)) (node (lf 127008828350631) (lf 108864805060676) (lf 127008828350631) (lf 127008828350631)) (lf 1080962874132037643)) (node (node (lf 10537361549) (lf 9150666023434607001652) (lf 10537361549) (lf 10537361549)) (node (lf 5436399625) (lf 7305766411889671651336) (lf 5436399625) (lf 5436399625)) (lf 8121147447) (lf 774702704563159064)) (node (node (lf 125906229436579) (lf 13691076684) (lf 125906229436579) (lf 125906229436579)) (node (lf 1080987069898670284) (lf 7305766418486741418004) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3244337) (lf 1116976278525526040))) (node (node (node (lf 7526974222789667537028) (lf 7084360466799689891884) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 1026932872340865100) (lf 3691421747) (lf 3691421747)) (node (lf 999919527894007962) (lf 891817192172601406) (lf 999919527894007962) (lf 999919527894007962)) (lf 10200743943)) (node (node (lf 117110136348821) (lf 8486322028001467220020) (lf 117110136348821) (lf 117110136348821)) (node (lf 1581121) (lf 1117018060370149476) (lf 1581121) (lf 1581121)) (node (lf 1974477) (lf 8781650087062056714310) (lf 1974477) (lf 1974477)) (lf 15301640203)) (node (node (lf 14966841503) (lf 8265006136212335362102) (lf 14966841503) (lf 14966841503)) (node (lf 981897982089117834) (lf 7969930263337716285448) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712122584) (lf 105563317338136)) (node (node (lf 15503581351) (lf 123159932829786) (lf 15503581351) (lf 15503581351)) (node (lf 1531272257522516036) (lf 828759098526138390) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3375437) (lf 6715425576528734748700))))) (node (node (node (node (node (lf 286725) (lf 8412526031313100505116) (lf 286725) (lf 286725)) (node (lf 12416589991) (lf 125359358771296) (lf 12416589991) (lf 12416589991)) (node (lf 119311307530437) (lf 972878684648833046) (lf 119311307530437) (lf 119311307530437)) (lf 3391829)) (node (node (lf 1302673) (lf 8412526040109193527340) (lf 1302673) (lf 1302673)) (node (lf 1482805) (lf 9150621000632472748108) (lf 1482805) (lf 1482805)) (node (lf 69825498701903) (lf 891820490707484740) (lf 69825498701903) (lf 69825498701903)) (lf 864774700399067160)) (node (node (lf 7822230218758660702340) (lf 112162266251316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115624272048) (lf 136347898544234) (lf 106115624272048) (lf 106115624272048)) (node (lf 131956697825452) (lf 122060286967896) (lf 131956697825452) (lf 131956697825452)) (lf 16644104312)) (node (node (lf 15101075615) (lf 9150449851752004452406) (lf 15101075615) (lf 15101075615)) (node (lf 44535388872717) (lf 8781650052977196253192) (lf 44535388872717) (lf 44535388872717)) (lf 69826438225983) (lf 125354526933016))) (node (node (node (lf 1597587) (lf 112160655638556) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 136355548954736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 103367511405016791359471638) (lf 8781650060673777647638) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3490145)) (node (node (lf 3288473609) (lf 112161729380396) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 116556689129556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321433) (lf 13960151120) (lf 15101321433) (lf 15101321433)) (lf 954848891969896476)) (node (node (lf 1261056275853262868) (lf 864790091615698996) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 6778626117) (lf 81372987424776) (lf 6778626117) (lf 6778626117)) (lf 62129856716849) (lf 123154362794070)) (node (node (lf 2617548835) (lf 8486484158687564480566) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 7010555458514021908492) (lf 5436465223) (lf 5436465223)) (lf 3178765) (lf 8043699234030272217112))) (node (node (node (lf 13221798021) (lf 8855355975473992138780) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 1026926274868330560) (lf 3288719403) (lf 3288719403)) (node (lf 5973385241) (lf 104464611000356) (lf 5973385241) (lf 5973385241)) (lf 3441009)) (node (node (lf 10403094675) (lf 864785693569187884) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 1080989262411497558) (lf 136902151184567) (lf 136902151184567)) (node (lf 1603336999258325028) (lf 111063425695806) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 94565113888779)) (node (node (lf 87421711769747) (lf 1026919677798563892) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217821735768159698950) (lf 96766150443016) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023651) (lf 85772107743256)) (node (node (lf 55528357404707) (lf 119859653066816) (lf 55528357404707) (lf 55528357404707)) (node (lf 7583965263) (lf 7305586274501646270484) (lf 7583965263) (lf 7583965263)) (lf 3178789) (lf 8265123213309972791320))) (node (node (node (lf 1155211) (lf 8486529180390187106332) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1035933474525855808) (lf 1450033) (lf 1450033)) (node (lf 1117015867454554264) (lf 7231979454286396899370) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3219847)) (node (node (lf 117108257235091) (lf 1026915280154820652) (lf 117108257235091) (lf 117108257235091)) (node (lf 434221) (lf 1026943868799320160) (lf 434221) (lf 434221)) (node (lf 1108016365720846534) (lf 114362363281476) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 954863185621057590)) (node (node (lf 6375596055) (lf 116560447045686) (lf 6375596055) (lf 6375596055)) (node (lf 5973352457) (lf 7453367386077380771848) (lf 5973352457) (lf 5973352457)) (lf 7986798647) (lf 98966247473176)) (node (node (lf 15369412773) (lf 125358553464916) (lf 15369412773) (lf 15369412773)) (node (lf 1728595) (lf 7969885233938512265236) (lf 1728595) (lf 1728595)) (lf 3408183) (lf 94568469331996)))) (node (node (node (node (lf 1106053) (lf 9150395794262824747036) (lf 1106053) (lf 1106053)) (node (lf 11879620745) (lf 136354475212896) (lf 11879620745) (lf 11879620745)) (node (lf 118761551708356) (lf 7305766419586253045782) (lf 118761551708356) (lf 118761551708356)) (lf 3424599)) (node (node (lf 1433739) (lf 9150395803058917769260) (lf 1433739) (lf 1433739)) (node (lf 101716973740197) (lf 1035944469373567060) (lf 101716973740197) (lf 101716973740197)) (node (lf 105784551419033653416149022) (lf 13154844740) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 83571944112152)) (node (node (lf 47832447000599) (lf 123157382692916) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624713411) (lf 6493884492663606050824) (lf 13624713411) (lf 13624713411)) (lf 62129856929871) (lf 105562176667712)) (node (node (lf 12953297041) (lf 8855355989767643299894) (lf 12953297041) (lf 12953297041)) (node (lf 1495239061920055308) (lf 81373255860236) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3162371) (lf 136349643374616))) (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (node (lf 95668988559498) (lf 918839882871832640) (lf 95668988559498) (lf 95668988559498)) (node (lf 5973401685) (lf 936849887898239002) (lf 5973401685) (lf 5973401685)) (lf 3424613)) (node (node (lf 1187981) (lf 123156845821996) (lf 1187981) (lf 1187981)) (node (lf 135802505322663) (lf 1008926169741606998) (lf 135802505322663) (lf 135802505322663)) (node (lf 6913040483) (lf 1071975470918910040) (lf 6913040483) (lf 6913040483)) (lf 1026906483658555403)) (node (node (lf 10268876937) (lf 918833285802065972) (lf 10268876937) (lf 10268876937)) (node (lf 125908377182403) (lf 7305586267904576503816) (lf 125908377182403) (lf 125908377182403)) (lf 16175194321) (lf 136348502523990)) (node (node (lf 3422871587) (lf 1026920777712959542) (lf 3422871587) (lf 3422871587)) (node (lf 14027448523) (lf 909828289194442764) (lf 14027448523) (lf 14027448523)) (lf 3162383) (lf 954846689658306584))) (node (node (node (lf 188423) (lf 8265096193911231774748) (lf 188423) (lf 188423)) (node (lf 3154468903) (lf 1116998268757917760) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 891813892429758502) (lf 66526963769369) (lf 66526963769369)) (lf 3359091)) (node (node (lf 14161207443) (lf 918828887755554860) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184565) (lf 136347495776342) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892455) (lf 118760007204926) (lf 1892455) (lf 1892455)) (lf 918833285130780683)) (node (node (lf 8043492070650799079562) (lf 8412697181293080428596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 126457193447558) (lf 909828288926007304) (lf 126457193447558) (lf 126457193447558)) (lf 1859763) (lf 702645111867277336)) (node (node (lf 55528894275589) (lf 12885770304) (lf 55528894275589) (lf 55528894275589)) (node (lf 7584096337) (lf 6493992585651732906004) (lf 7584096337) (lf 7584096337)) (lf 3211559) (lf 8855419023669752184856))) (node (node (node (lf 1155085) (lf 8855473069064303984668) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 954875276960628812) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224275530) (lf 12349472816) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3408255)) (node (node (lf 99516339658901) (lf 9150666019036560490540) (lf 99516339658901) (lf 99516339658901)) (node (lf 69823350956087) (lf 9150666047623862812768) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108016365720617126) (lf 111063962566726) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1035927978913873974)) (node (node (lf 1564831) (lf 126456051843126) (lf 1564831) (lf 1564831)) (node (lf 58829979623499) (lf 7674737322161552801800) (lf 58829979623499) (lf 58829979623499)) (lf 16577781943) (lf 8855247886883911794712)) (node (node (lf 8412526040113556504708) (lf 14228111444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839151171) (lf 118757188632596) (lf 5839151171) (lf 5839151171)) (lf 3547567) (lf 774704903586414620)))) (node (node (node (node (lf 1597573) (lf 7527091322972686172188) (lf 1597573) (lf 1597573)) (node (lf 101166882275492) (lf 131956697071716) (lf 101166882275492) (lf 101166882275492)) (node (lf 118761551593620) (lf 7453367393773962166294) (lf 118761551593620) (lf 118761551593620)) (lf 3440987)) (node (node (lf 1695879) (lf 7527091331768779194412) (lf 1695879) (lf 1695879)) (node (lf 101167217918116) (lf 116556688965716) (lf 101167217918116) (lf 101167217918116)) (node (lf 123160269275294) (lf 972886383511928902) (lf 123160269275294) (lf 123160269275294)) (lf 1080947482513244184)) (node (node (lf 819738705199775878) (lf 131953475846196) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 14161600707) (lf 7969624018563054534664) (lf 14161600707) (lf 14161600707)) (lf 61030076833839) (lf 105560230330379)) (node (node (lf 15101075601) (lf 8486457137089800208438) (lf 15101075601) (lf 15101075601)) (node (lf 13758980293) (lf 828744804203675660) (lf 13758980293) (lf 13758980293)) (lf 3449251) (lf 864774697110732824))) (node (node (node (lf 9463472261) (lf 136349911810076) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 918839884214009920) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769431) (lf 114359544709146) (lf 66526963769431) (lf 66526963769431)) (lf 3457383)) (node (node (lf 11879456905) (lf 131952938975276) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 1080983764853276758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181459523) (lf 7969876249829001691198) (lf 7181459523) (lf 7181459523)) (lf 11543085067)) (node (node (lf 119307280490633) (lf 918833288486420532) (lf 119307280490633) (lf 119307280490633)) (node (lf 1026937276964839618) (lf 7969687068957837836296) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132507124760752) (lf 119856096591962)) (node (node (lf 12013838499) (lf 1116992771199942710) (lf 12013838499) (lf 12013838499)) (node (lf 13893198023) (lf 7453340366678639755276) (lf 13893198023) (lf 13893198023)) (lf 3178773) (lf 8855392002071987912728))) (node (node (node (lf 1237127) (lf 9150539909450900865052) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 8486511185782886891584) (lf 12819243183) (lf 12819243183)) (node (lf 123709622493337) (lf 7674728331454972461094) (lf 123709622493337) (lf 123709622493337)) (lf 3375481)) (node (node (lf 29139004497941) (lf 981879282807259180) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 1008926170412744794) (lf 12953526425) (lf 12953526425)) (node (lf 13208400238163494748198) (lf 7674737355146901635140) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1026919677798285323)) (node (node (lf 15944730714125) (lf 1026919679543509044) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973270597) (lf 12349145096) (lf 5973270597) (lf 5973270597)) (lf 8523817079) (lf 94568200896536)) (node (node (lf 11611185315) (lf 116561923440716) (lf 11611185315) (lf 11611185315)) (node (lf 123709085573325) (lf 972878684514615316) (lf 123709085573325) (lf 123709085573325)) (lf 3309867) (lf 8855464059666025971736))) (node (node (node (lf 81000834017446539126980612) (lf 1080949680932519964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686353) (lf 1117004865827684428) (lf 16174686353) (lf 16174686353)) (node (lf 122060489244826) (lf 118759067680816) (lf 122060489244826) (lf 122060489244826)) (lf 83571943604235)) (node (node (lf 117110136316053) (lf 7822239241346715402292) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565935550622) (lf 9150621013826612281444) (lf 105565935550622) (lf 105565935550622)) (node (lf 1630363545428901930) (lf 8191327255104513048646) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1138774)) (node (node (lf 14966579355) (lf 7527136373262611120182) (lf 14966579355) (lf 14966579355)) (node (lf 8043708269824413548682) (lf 7674755336560062316552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 206716307161176) (lf 7822239225953552613400)) (node (node (lf 10847144907794593103878) (lf 868438) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916691) (lf 6493992586751244533782) (lf 14295916691) (lf 14295916691)) (lf 3490121) (lf 8855211860285916020764)))) (node (node (node (node (lf 1204363) (lf 819740901202378780) (lf 1204363) (lf 1204363)) (node (lf 101166882259080) (lf 131956831289446) (lf 101166882259080) (lf 101166882259080)) (node (lf 52232641372183) (lf 108861718052886) (lf 52232641372183) (lf 52232641372183)) (lf 3342687)) (node (node (lf 7600842271574581133446) (lf 8412535047308448284716) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 8855473099850629562452) (lf 1499191) (lf 1499191)) (node (lf 1585320401457315920) (lf 936859785516154954) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 810733703893778460)) (node (node (lf 13745439023113) (lf 864790090273521716) (lf 13745439023113) (lf 13745439023113)) (node (lf 8338874188302428700867) (lf 7010429355525432049672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131957436235950) (lf 1080976068271767563)) (node (node (lf 1008911880251736208) (lf 100062672371766) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 114912724033677) (lf 7010501415318493364236) (lf 114912724033677) (lf 114912724033677)) (lf 3383707) (lf 8855301930079440338968))) (node (node (node (lf 10000375941) (lf 8486367050803601473564) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 8265096213702441074752) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882073) (lf 7010555471708161441828) (lf 66526426882073) (lf 66526426882073)) (lf 3457387)) (node (node (lf 14027202705) (lf 864785692227010604) (lf 14027202705) (lf 14027202705)) (node (lf 12416639157) (lf 1117015860944044118) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 8191246185913173721150) (lf 15504007331) (lf 15504007331)) (lf 954857684640038923)) (node (node (lf 14564139161) (lf 8855392017465150701620) (lf 14564139161) (lf 14564139161)) (node (lf 1026937276964839556) (lf 90169080578056) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 811091) (lf 1080989262411497483)) (node (node (lf 15235080355) (lf 1116992771602710582) (lf 15235080355) (lf 15235080355)) (node (lf 16040714439) (lf 7969876222341210996748) (lf 16040714439) (lf 16040714439)) (lf 3326231) (lf 1008889885857857560))) (node (node (node (lf 684626317392527492) (lf 1080949679992782876) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452267) (lf 8486529200181396406336) (lf 16040452267) (lf 16040452267)) (node (lf 123159866671256) (lf 7010555475006696325162) (lf 123159866671256) (lf 123159866671256)) (lf 3473785)) (node (node (lf 46732801187861) (lf 94566456410156) (lf 46732801187861) (lf 46732801187861)) (node (lf 9150449853405433594008) (lf 1117012562812010586) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 135805726941383) (lf 7969903274725300846660) (lf 135805726941383) (lf 135805726941383)) (lf 98964502642699)) (node (node (lf 10537312397) (lf 1080962875072053300) (lf 10537312397) (lf 10537312397)) (node (lf 5973270537) (lf 7969849198544423469064) (lf 5973270537) (lf 5973270537)) (lf 8523800679) (lf 8043555118842196099096)) (node (node (lf 12148121765) (lf 131955086458956) (lf 12148121765) (lf 12148121765)) (node (lf 1008921229322190992) (lf 7969849205141493235732) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3309873) (lf 9150666008041444212760))) (node (node (node (lf 7527046280383705464964) (lf 7527082324569524437036) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 8855464088253328293964) (lf 12282405043) (lf 12282405043)) (node (lf 1826911) (lf 972881985465417790) (lf 1826911) (lf 1826911)) (lf 10201653272)) (node (node (lf 117110136283269) (lf 819754095341912116) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592305) (lf 1117019159479009382) (lf 4362592305) (lf 4362592305)) (node (lf 1974445) (lf 114362765934666) (lf 1974445) (lf 1974445)) (lf 15301959780)) (node (node (lf 10671595673) (lf 8412580088802280210486) (lf 10671595673) (lf 10671595673)) (node (lf 1679437) (lf 114358336749576) (lf 1679437) (lf 1679437)) (lf 16712122552) (lf 112160387203096)) (node (node (lf 15503646887) (lf 125358956118106) (lf 15503646887) (lf 15503646887)) (node (lf 1531272257522515988) (lf 7674638250666331865110) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3391821) (lf 98966515908636))))) (node (node (node (node (node (lf 548869) (lf 8486313007608072929308) (lf 548869) (lf 548869)) (node (lf 11879637129) (lf 126458870415456) (lf 11879637129) (lf 11879637129)) (node (lf 119311307530389) (lf 999900282413105174) (lf 119311307530389) (lf 119311307530389)) (lf 3473749)) (node (node (lf 1433745) (lf 8486313016404165951532) (lf 1433745) (lf 1433745)) (node (lf 3557187621) (lf 9150666036628746534988) (lf 3557187621) (lf 3557187621)) (node (lf 69825498701855) (lf 909834889216999492) (lf 69825498701855) (lf 69825498701855)) (lf 918817891967762439)) (node (node (lf 7822230220957885309060) (lf 116560312827956) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 5033730115) (lf 1117024657439916144) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 130856380121176) (lf 1957999) (lf 1957999)) (lf 16644137080)) (node (node (lf 10537345169) (lf 864791192469504054) (lf 10537345169) (lf 10537345169)) (node (lf 1495239061920104516) (lf 7231790286609372577804) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1720444884563640414) (lf 126454038577176))) (node (node (node (lf 1597603) (lf 116558702215196) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 16107159664) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 103367511432038939215052822) (lf 130851950936086) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3514795)) (node (node (lf 5435957257) (lf 116559775957036) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 9150666041026793046100) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321425) (lf 1071971072872398928) (lf 15101321425) (lf 15101321425)) (lf 85770967367708)) (node (node (lf 1261056275853262856) (lf 8855301945472603127860) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 6778691653) (lf 8781316786604770230280) (lf 6778691653) (lf 6778691653)) (lf 202317723713616) (lf 125353386082390)) (node (node (lf 2885984291) (lf 1008906379203444790) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 96766418878476) (lf 6376005711) (lf 6376005711)) (lf 3195149) (lf 8412634115505134338072))) (node (node (node (lf 7231862348606289805445) (lf 9150503880653881835548) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 1035933474257289280) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865689) (lf 7674728330355460833316) (lf 66526426865689) (lf 66526426865689)) (lf 3457393)) (node (node (lf 12013707411) (lf 8855301941074556616748) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 1117018059967332438) (lf 16711622839) (lf 16711622839)) (node (lf 195719848296484) (lf 7969930293024530235454) (lf 195719848296484) (lf 195719848296484)) (lf 1080958476085461003)) (node (node (lf 120407194837147) (lf 1080962874132316212) (lf 120407194837147) (lf 120407194837147)) (node (lf 127007486173379) (lf 855785093397463048) (lf 127007486173379) (lf 127007486173379)) (lf 2023635) (lf 702645110525100056)) (node (node (lf 55528894275619) (lf 123158187999296) (lf 55528894275619) (lf 55528894275619)) (node (lf 6510223437) (lf 7453160227091591118868) (lf 6510223437) (lf 6510223437)) (lf 3195173) (lf 8412697165899917639704))) (node (node (node (lf 1269899) (lf 1026906484061798428) (lf 1269899) (lf 1269899)) (node (lf 62126769446957) (lf 8855473088855513284672) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794139) (lf 7969849217236121141290) (lf 1794139) (lf 1794139)) (lf 3416479)) (node (node (lf 99516339626131) (lf 9150611975841031946284) (lf 99516339626131) (lf 99516339626131)) (node (lf 434205) (lf 1035951066711900256) (lf 434205) (lf 434205)) (node (lf 1108016365720846502) (lf 118760409858116) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 954863182198259723)) (node (node (lf 6375858207) (lf 12214517814) (lf 6375858207) (lf 6375858207)) (node (lf 1477229061658427460) (lf 7674728314962298044424) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 7986667575) (lf 7527082313574408159256)) (node (node (lf 15369281669) (lf 14227947604) (lf 15369281669) (lf 15369281669)) (node (lf 5839167571) (lf 108861583835156) (lf 5839167571) (lf 5839167571)) (lf 3424567) (lf 7084324429206577840156)))) (node (node (node (node (lf 1138821) (lf 810733703289798684) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 15033417824) (lf 12416491657) (lf 12416491657)) (node (lf 118761551708308) (lf 7969849206241004863510) (lf 118761551708308) (lf 118761551708308)) (lf 3490135)) (node (node (lf 1695883) (lf 810742499382820908) (lf 1695883) (lf 1695883)) (node (lf 101716973740181) (lf 116555346788436) (lf 101716973740181) (lf 101716973740181)) (node (lf 123160269373646) (lf 1071964475802632260) (lf 123160269373646) (lf 123160269373646)) (lf 83572212547608)) (node (node (lf 84022336846697872777953286) (lf 125356405981236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161584323) (lf 7231754255613330292744) (lf 14161584323) (lf 14161584323)) (lf 69826572574823) (lf 1026926277485690944)) (node (node (lf 15100780689) (lf 918834387998048310) (lf 15100780689) (lf 15100780689)) (node (lf 114912724082885) (lf 6051207673089068548108) (lf 114912724082885) (lf 114912724082885)) (lf 3195139) (lf 10201579544))) (node (node (node (lf 1409392645) (lf 125354795368476) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 8265060184905422045248) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 7969849208440028119066) (lf 66526426882133) (lf 66526426882133)) (lf 3457381)) (node (node (lf 11879456909) (lf 125355869110316) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 1026940568519524438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 1071978769453793374) (lf 7181475939) (lf 7181475939)) (lf 1035913685262712860)) (node (node (lf 12416393365) (lf 8412634130898297126964) (lf 12416393365) (lf 12416393365)) (node (lf 125908377247941) (lf 8191029983444245594120) (lf 125908377247941) (lf 125908377247941)) (lf 16175194289) (lf 136348770959446)) (node (node (lf 6644097059) (lf 8855464076158700388406) (lf 6644097059) (lf 6644097059)) (node (lf 14027448519) (lf 936849886958714892) (lf 14027448519) (lf 14027448519)) (lf 3211535) (lf 8412670144302153367576))) (node (node (node (lf 319495) (lf 8412670146501176623132) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 8412697187890150195264) (lf 4228243495) (lf 4228243495)) (node (lf 8120901657) (lf 12349390886) (lf 8120901657) (lf 8120901657)) (lf 3391859)) (node (node (lf 7748434236364146507923) (lf 918828890439909420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 1117024657037197398) (lf 12416622745) (lf 12416622745)) (node (lf 61029808136231) (lf 8781623061066245931070) (lf 61029808136231) (lf 61029808136231)) (lf 954862086109429812)) (node (node (lf 981870491076804746) (lf 8855419039062914973748) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 126457663250566) (lf 936849886690279432) (lf 126457663250566) (lf 126457663250566)) (lf 1728691) (lf 8855139800492854706200)) (node (node (lf 10773132750418740527108) (lf 131954281152576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6510223377) (lf 6494019607249497178132) (lf 6510223377) (lf 6510223377)) (lf 3227943) (lf 8412724187497681911832))) (node (node (node (lf 42334217805837) (lf 1080949679992946716) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460911) (lf 8486457149184428113996) (lf 12953460911) (lf 12953460911)) (node (lf 1558297154224275482) (lf 104465416306736) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3441023)) (node (node (lf 117108525703317) (lf 1116987274044571692) (lf 117108525703317) (lf 117108525703317)) (node (lf 69823216672815) (lf 1080987064327864416) (lf 69823216672815) (lf 69823216672815)) (node (lf 61030076604459) (lf 7969930297422576746566) (lf 61030076604459) (lf 61030076604459)) (lf 13690830855)) (node (node (lf 1826975) (lf 12214681654) (lf 1826975) (lf 1826975)) (node (lf 99739700883462732043010058) (lf 7969885227341442498568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2039929) (lf 9150395792063801491480)) (node (node (lf 1368103) (lf 15033172054) (lf 1368103) (lf 1368103)) (node (lf 5839151123) (lf 122055723565076) (lf 5839151123) (lf 5839151123)) (lf 3211591) (lf 8412490002516081475612)))) (node (node (node (node (lf 1204359) (lf 7822239228152575868956) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 136354743648356) (lf 96768164659336) (lf 96768164659336)) (node (lf 52232775721031) (lf 7674728322658879438870) (lf 52232775721031) (lf 52232775721031)) (lf 3473755)) (node (node (lf 1433759) (lf 7822239236948668891180) (lf 1433759) (lf 1433759)) (node (lf 101167217918100) (lf 9150593983432754987092) (lf 101167217918100) (lf 101167217918100)) (node (lf 122610177917086) (lf 999907981276201030) (lf 122610177917086) (lf 122610177917086)) (lf 1116976279532273688)) (node (node (lf 819742003801809030) (lf 136351522422836) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 15235342531) (lf 76974940848136) (lf 15235342531) (lf 15235342531)) (lf 132507192058063) (lf 112159246434380)) (node (node (lf 864778000343957648) (lf 8855392018564662329398) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 112713566560397) (lf 7231799293808627335180) (lf 112713566560397) (lf 112713566560397)) (lf 3482023) (lf 8412580072309605793816))) (node (node (node (lf 10000343173) (lf 10470015004) (lf 10000343173) (lf 10000343173)) (node (lf 3020251173) (lf 8855355995265201438784) (lf 3020251173) (lf 3020251173)) (node (lf 53332287348761) (lf 118757591285786) (lf 53332287348761) (lf 53332287348761)) (lf 3359083)) (node (node (lf 14026940553) (lf 136350985551916) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 1117012562409111638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181459491) (lf 107764890763326) (lf 7181459491) (lf 7181459491)) (lf 11543863340)) (node (node (lf 119309428007061) (lf 954862082821095476) (lf 119309428007061) (lf 119309428007061)) (node (lf 954875284410613892) (lf 84671522357256) (lf 954875284410613892) (lf 954875284410613892)) (lf 974947) (lf 1035951068658057312)) (node (node (lf 15235063971) (lf 100064014712886) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 7674701295563557027852) (lf 14966972619) (lf 14966972619)) (lf 3195157) (lf 9150539907251877609496))) (node (node (node (lf 1368199) (lf 954848891365916700) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1008911876761583680) (lf 16040468655) (lf 16040468655)) (node (lf 136903762026649) (lf 108862791794726) (lf 136903762026649) (lf 136903762026649)) (lf 3408249)) (node (node (lf 46731190542357) (lf 1026915279752052780) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688377) (lf 8855446081551400173658) (lf 16711688377) (lf 16711688377)) (node (lf 131407143526599) (lf 7969885260326791331908) (lf 131407143526599) (lf 131407143526599)) (lf 1035926879402246196)) (node (node (lf 1946378253) (lf 8855473082258443518004) (lf 1946378253) (lf 1946378253)) (node (lf 4765294601) (lf 1071957875511640072) (lf 4765294601) (lf 4765294601)) (lf 8121147495) (lf 7084324427007554584600)) (node (node (lf 12148056227) (lf 119860458373196) (lf 12148056227) (lf 12148056227)) (node (lf 132506252353743) (lf 999900282278887444) (lf 132506252353743) (lf 132506252353743)) (lf 3178801) (lf 9150611964845915668504))) (node (node (node (lf 95118293049477) (lf 1116978477951549468) (lf 95118293049477) (lf 95118293049477)) (node (lf 8855301943827497320592) (lf 9150593979034708475980) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122060489179290) (lf 122057602613296) (lf 122060489179290) (lf 122060489179290)) (lf 702645113813434392)) (node (node (lf 99516339626117) (lf 819754093999734836) (lf 99516339626117) (lf 99516339626117)) (node (lf 864796144030826654) (lf 1035953267077333092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1630361895557480490) (lf 118760544075846) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 14630871130)) (node (node (lf 12819095703) (lf 7822284278442500816950) (lf 12819095703) (lf 12819095703)) (node (lf 927853687049044106) (lf 7969903241739952013320) (lf 927853687049044106) (lf 927853687049044106)) (lf 25233924184) (lf 819738700836945944)) (node (node (lf 12282290339) (lf 16643981398) (lf 12282290339) (lf 12282290339)) (node (lf 14698569875) (lf 6494019608349008805910) (lf 14698569875) (lf 14698569875)) (lf 3195211) (lf 9150359765465805717532)))) (node (node (node (node (lf 1335435) (lf 8855256896282189807644) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 15436071014) (lf 1400875) (lf 1400875)) (node (lf 65426780905495) (lf 7674755344256643710998) (lf 65426780905495) (lf 65426780905495)) (lf 3375457)) (node (node (lf 1140957193) (lf 8486322023603420708908) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 9150621005030519259220) (lf 30239992635415) (lf 30239992635415)) (node (lf 193520556818520) (lf 13557497930) (lf 193520556818520) (lf 193520556818520)) (lf 10469212167)) (node (node (lf 48929945346069) (lf 8265006135112823734324) (lf 48929945346069) (lf 48929945346069)) (node (lf 1613893) (lf 7674512142180183867400) (lf 1613893) (lf 1613893)) (lf 131957436039342) (lf 116557292945492)) (node (node (lf 1008911880251703440) (lf 1116992771199778870) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 13758931085) (lf 90169349013516) (lf 13758931085) (lf 13758931085)) (lf 3178761) (lf 9150449835259330035736))) (node (node (node (lf 13221601413) (lf 864776897476165660) (lf 13221601413) (lf 13221601413)) (node (lf 3288702989) (lf 8412670166292385923136) (lf 3288702989) (lf 3288702989)) (node (lf 6510288981) (lf 96768029491236) (lf 6510288981) (lf 6510288981)) (lf 3506539)) (node (node (lf 1543675923) (lf 8265006130714777223212) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974297) (lf 123153758814294) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876069) (lf 108864402407486) (lf 1876069) (lf 1876069)) (lf 94563771711499)) (node (node (lf 119309428007049) (lf 9150539922645040398388) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630279) (lf 91268592222216) (lf 1630279) (lf 1630279)) (lf 811059) (lf 126452897923174)) (node (node (lf 12013887651) (lf 112163071557696) (lf 12013887651) (lf 12013887651)) (node (lf 16040845519) (lf 5682272796012252938260) (lf 16040845519) (lf 16040845519)) (lf 3408153) (lf 1080947480969527320))) (node (node (node (lf 106507) (lf 1116978477548617756) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1026926275271098432) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454554264) (lf 96768432144426) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3506553)) (node (node (lf 83418980732527781374738436) (lf 8855419034664868462636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532533) (lf 8486529217773582450784) (lf 532533) (lf 532533)) (node (lf 135805726941351) (lf 111063828348996) (lf 135805726941351) (lf 135805726941351)) (lf 12214919222)) (node (node (lf 86321998758028) (lf 1116991672091082804) (lf 86321998758028) (lf 86321998758028)) (node (lf 5973352517) (lf 8191210127429340741640) (lf 5973352517) (lf 5973352517)) (lf 8523800663) (lf 8264916047727113371672)) (node (node (lf 11611185285) (lf 136353133035596) (lf 11611185285) (lf 11611185285)) (node (lf 1080978823360118928) (lf 7453367392674450538516) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3391797) (lf 1116976278928293912))) (node (node (node (lf 81605370723245044590002182) (lf 810742496698466348) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170915) (lf 9150611993433217990732) (lf 12148170915) (lf 12148170915)) (node (lf 53332690034775) (lf 999903583229689918) (lf 53332690034775) (lf 53332690034775)) (lf 10200743947)) (node (node (lf 6641530511650192507012) (lf 8855256909476329340980) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953575609) (lf 9150666050922397696102) (lf 12953575609) (lf 12953575609)) (node (lf 1876173) (lf 118760812511306) (lf 1876173) (lf 1876173)) (lf 15436177510)) (node (node (lf 12953313437) (lf 8486367065097252634678) (lf 12953313437) (lf 12953313437)) (node (lf 44535388921925) (lf 8191327221019652587528) (lf 44535388921925) (lf 44535388921925)) (lf 136905708208312) (lf 116558433779736)) (node (node (lf 8486322024707295297670) (lf 126458467762266) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12544182333624451366932) (lf 855785094336987158) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3440973) (lf 7084360458003596869660))))) (node (node (node (node (node (lf 286739) (lf 810733701947621404) (lf 286739) (lf 286739)) (node (lf 12416508041) (lf 15033253984) (lf 12416508041) (lf 12416508041)) (node (lf 117112149942421) (lf 12349259798) (lf 117112149942421) (lf 117112149942421)) (lf 3490133)) (node (node (lf 1695889) (lf 810742498040643628) (lf 1695889) (lf 1695889)) (node (lf 3557072917) (lf 1008922871206690900) (lf 3557072917) (lf 3557072917)) (node (lf 69825364451415) (lf 936856486981271620) (lf 69825364451415) (lf 69825364451415)) (lf 918817895927611416)) (node (node (lf 47830433718291) (lf 12080300084) (lf 47830433718291) (lf 47830433718291)) (node (lf 5033746499) (lf 6051162634893771505672) (lf 5033746499) (lf 5033746499)) (lf 62129856929895) (lf 1138814)) (node (node (lf 12953297049) (lf 918834385313693750) (lf 12953297049) (lf 12953297049)) (node (lf 1495239061920104460) (lf 7453151215494289850380) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1720444884563640382) (lf 10201415704))) (node (node (node (lf 7158066364012550996100) (lf 10469687324) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95669055742090) (lf 16644030584) (lf 95669055742090) (lf 95669055742090)) (node (lf 1777753) (lf 882806692369694746) (lf 1777753) (lf 1777753)) (lf 3375461)) (node (node (lf 5436219409) (lf 11543429164) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503480342) (lf 1080980467258097748) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272273) (lf 999917876880851032) (lf 15101272273) (lf 15101272273)) (lf 1008892087498440732)) (node (node (lf 10268893333) (lf 864790092957876276) (lf 10268893333) (lf 10268893333)) (node (lf 55531042086981) (lf 828744803935240200) (lf 55531042086981) (lf 55531042086981)) (lf 202317723713584) (lf 125353654517846)) (node (node (lf 3422855203) (lf 8855446061760190873654) (lf 3422855203) (lf 3422855203)) (node (lf 5302214727) (lf 882806691430170636) (lf 5302214727) (lf 5302214727)) (lf 3244301) (lf 8855355973274968883224))) (node (node (node (lf 1105927) (lf 918820094346887196) (lf 1105927) (lf 1105927)) (node (lf 4228259887) (lf 105560230510656) (lf 4228259887) (lf 4228259887)) (node (lf 8120967257) (lf 114360215797796) (lf 8120967257) (lf 8120967257)) (lf 3482023)) (node (node (lf 10403111059) (lf 864785694911365164) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 125352782102614) (lf 12953526453) (lf 12953526453)) (node (lf 15369543845) (lf 114361960628286) (lf 15369543845) (lf 15369543845)) (lf 1116987273641295883)) (node (node (lf 120407060603027) (lf 1116991671688151092) (lf 120407060603027) (lf 120407060603027)) (node (lf 113263053914246) (lf 882806691161735176) (lf 113263053914246) (lf 113263053914246)) (lf 2023603) (lf 8412417942723020161048)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (node (lf 7583965261) (lf 7674521155976508391444) (lf 7583965261) (lf 7583965261)) (lf 3309861) (lf 8486484142194890063896))) (node (node (node (lf 1400971) (lf 8855464061865049227292) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681342992) (lf 1035933475868033088) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 104465013653546) (lf 52232909840411) (lf 52232909840411)) (lf 3359103)) (node (node (lf 117108525670547) (lf 1026915281496997932) (lf 117108525670547) (lf 117108525670547)) (node (lf 368669) (lf 8855473106447699329120) (lf 368669) (lf 368669)) (node (lf 1071983720075411622) (lf 122058944790596) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 100064618528822)) (node (node (lf 1302683) (lf 123157516910646) (lf 1302683) (lf 1302683)) (node (lf 1477229060987322376) (lf 7969876220142187741192) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 16712130791) (lf 8412526029114077249560)) (node (node (lf 99517413499013) (lf 131955623329876) (lf 99517413499013) (lf 99517413499013)) (node (lf 6107603027) (lf 7674755343157132083220) (lf 6107603027) (lf 6107603027)) (lf 3522871) (lf 7527046286976412385308)))) (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (node (lf 12416589961) (lf 126459138850916) (lf 12416589961) (lf 12416589961)) (node (lf 972894631594852500) (lf 8191210135125922136086) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178841)) (node (node (lf 1302663) (lf 100067101294636) (lf 1302663) (lf 1302663)) (node (lf 99517816152213) (lf 1080980466318360660) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008928926708908190) (lf 909835988728627270) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1008889888475185176)) (node (node (lf 84023517438318590189256710) (lf 126455917625396) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235326147) (lf 7453115184498247565320) (lf 15235326147) (lf 15235326147)) (lf 69826572574799) (lf 1035933476472012864)) (node (node (lf 15101075613) (lf 954863182332723254) (lf 15101075613) (lf 15101075613)) (node (lf 14027432139) (lf 6272568601973985820684) (lf 14027432139) (lf 14027432139)) (lf 3293443) (lf 7527136356769936703512))) (node (node (node (lf 2483134469) (lf 10469851164) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 8412634137495366893632) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106603545) (lf 107762474844186) (lf 48934106603545) (lf 48934106603545)) (lf 3506533)) (node (node (lf 14026940557) (lf 126455380754476) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 1035947767908483158) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778806339) (lf 15973417070) (lf 6778806339) (lf 6778806339)) (lf 810742494416699403)) (node (node (lf 14563877013) (lf 8486421107193269551156) (lf 14563877013) (lf 14563877013)) (node (lf 117111747289221) (lf 82472499068936) (lf 117111747289221) (lf 117111747289221)) (lf 132507191877809) (lf 9060728918)) (node (node (lf 11208532131) (lf 9150611981338590085174) (lf 11208532131) (lf 11208532131)) (node (lf 14966989007) (lf 12349177868) (lf 14966989007) (lf 14966989007)) (lf 3293455) (lf 8486457120597125791768))) (node (node (node (lf 581639) (lf 8486457122796149047324) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 8855419045659984740416) (lf 11879702699) (lf 11879702699)) (node (lf 103972048137830297584173080) (lf 7231979452087373643814) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3506547)) (node (node (lf 1220629) (lf 954857684774584364) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 136347898544214) (lf 16711622837) (lf 16711622837)) (node (lf 13208400242012121219142) (lf 122058542137406) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 98961818288135)) (node (node (lf 981871590588432522) (lf 8486529193584326639668) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1035941177349128326) (lf 972878683709308936) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 135255098540210) (lf 9150287705672744402968)) (node (node (lf 10773348927599370608674) (lf 136352327729216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 7583965201) (lf 855785094202769428) (lf 7583965201) (lf 7583965201)) (lf 3309863) (lf 9150593950447406153752))) (node (node (node (lf 80999653353768227677749252) (lf 85770363551772) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953460909) (lf 9150539935839179931724) (lf 12953460909) (lf 12953460909)) (node (lf 1558295504352788506) (lf 7674728336952530599984) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473791)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115691372703) (lf 1117015861346893920) (lf 106115691372703) (lf 106115691372703)) (node (lf 1630363545429098570) (lf 8191291226307494019142) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 13690830859)) (node (node (lf 10671579287) (lf 131953610063926) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 8191246156226359771144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 206716307161176) (lf 810731504266543128)) (node (node (lf 56628540203047) (lf 15301640278) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698586323) (lf 8781650059574266019860) (lf 14698586323) (lf 14698586323)) (lf 3408201) (lf 8486276978811053899804)))) (node (node (node (node (lf 1335431) (lf 8264961085922410414108) (lf 1335431) (lf 1335431)) (node (lf 101166211170440) (lf 15301853284) (lf 101166211170440) (lf 101166211170440)) (node (lf 52232775720983) (lf 107762206408726) (lf 52232775720983) (lf 52232775720983)) (lf 3490139)) (node (node (lf 1695903) (lf 819749695953223724) (lf 1695903) (lf 1695903)) (node (lf 99517749035156) (lf 1026937270387376212) (lf 99517749035156) (lf 99517749035156)) (node (lf 1843297) (lf 13289062470) (lf 1843297) (lf 1843297)) (lf 1116976279800709144)) (node (node (lf 819742003734659206) (lf 12080627764) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161633475) (lf 5534689829625983565832) (lf 14161633475) (lf 14161633475)) (lf 132507192058031) (lf 1026932871938015243)) (node (node (lf 1008893188419813520) (lf 9150539923744552026166) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 13758980237) (lf 7453160222693544607756) (lf 13758980237) (lf 13758980237)) (lf 3514795) (lf 8486367048604578218008))) (node (node (node (lf 11074084997) (lf 7527136358968959959068) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 918839885556187200) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901719) (lf 7010528450110397169700) (lf 8120901719) (lf 8120901719)) (lf 3391851)) (node (node (lf 1450129) (lf 11543756844) (lf 1450129) (lf 1450129)) (node (lf 9076653868811560468630) (lf 1026943867054456918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 8781532989073698357310) (lf 15504023779) (lf 15504023779)) (lf 864785690750451723)) (node (node (lf 12416393353) (lf 8412670159695316156468) (lf 12416393353) (lf 12416393353)) (node (lf 1026932878448541828) (lf 6272631650169745866760) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 974931) (lf 1117015861950873696)) (node (node (lf 11476983971) (lf 9150666024534118629430) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 104463000387596) (lf 16040714443) (lf 16040714443)) (lf 3162391) (lf 954846692342661144))) (node (node (node (lf 1630343) (lf 1026906483659030556) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 8855446067257749012544) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930329) (lf 114360350015526) (lf 136904298930329) (lf 136904298930329)) (lf 3424633)) (node (node (lf 29138736029701) (lf 1080958476085805100) (lf 29138736029701) (lf 29138736029701)) (node (lf 136902151184537) (lf 9150593986731289870426) (lf 136902151184537) (lf 136902151184537)) (node (lf 131407143526567) (lf 8191246189211708604484) (lf 131407143526567) (lf 131407143526567)) (lf 98963160465419)) (node (node (lf 10537361557) (lf 1035926878798266420) (lf 10537361557) (lf 10537361557)) (node (lf 5973352519) (lf 7231979435594699227144) (lf 5973352519) (lf 5973352519)) (lf 8121147479) (lf 7822194189957278826520)) (node (node (lf 99517413499043) (lf 123158993305676) (lf 99517413499043) (lf 99517413499043)) (node (lf 123709085556881) (lf 12349243412) (lf 123709085556881) (lf 123709085556881)) (lf 3211569) (lf 1035911485635477528))) (node (node (node (lf 6346382602072256233604) (lf 98967589650476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 8486529206778466173004) (lf 1466419) (lf 1466419)) (node (lf 120410617757850) (lf 882809992917844030) (lf 120410617757850) (lf 120410617757850)) (lf 810731504870522904)) (node (node (lf 117108525670533) (lf 8412535051706494795828) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015575691422) (lf 1080989262411546724) (lf 105015575691422) (lf 105015575691422)) (node (lf 1974501) (lf 122059079008326) (lf 1974501) (lf 1974501)) (lf 15033524320)) (node (node (lf 14966579351) (lf 864791189785149494) (lf 14966579351) (lf 14966579351)) (node (lf 981897982156300426) (lf 111059801817096) (lf 981897982156300426) (lf 981897982156300426)) (lf 136905775325369) (lf 9150404799263056248856)) (node (node (lf 15503515811) (lf 1032278) (lf 15503515811) (lf 15503515811)) (node (lf 1744981) (lf 828755799991205910) (lf 1744981) (lf 1744981)) (lf 3342667) (lf 774704906270769180)))) (node (node (node (node (lf 1597579) (lf 9150404801462079504412) (lf 1597579) (lf 1597579)) (node (lf 10994466657705893576714) (lf 16107044970) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 103367511432038939215151174) (lf 114359276273686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3408225)) (node (node (lf 3288473613) (lf 819749698637578284) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1035944470984310868) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556769360) (lf 972891881070067792) (lf 193520556769360) (lf 193520556769360)) (lf 10469212171)) (node (node (lf 48929945346057) (lf 8412580087702768582708) (lf 48929945346057) (lf 48929945346057)) (node (lf 6778560579) (lf 7969660047360073564168) (lf 6778560579) (lf 6778560579)) (lf 1080995317645164718) (lf 1008922873824018516)) (node (node (lf 1008911880117485712) (lf 100064014549046) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 936861435992506508) (lf 7010528436916257636364) (lf 936861435992506508) (lf 936861435992506508)) (lf 3211529) (lf 864774699795087384))) (node (node (node (lf 11074183301) (lf 918820091662532636) (lf 11074183301) (lf 11074183301)) (node (lf 11879686315) (lf 9150539929242110165056) (lf 11879686315) (lf 11879686315)) (node (lf 66526963769429) (lf 12349374500) (lf 66526963769429) (lf 66526963769429)) (lf 3375473)) (node (node (lf 3422724115) (lf 8412580083304722071596) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297269) (lf 1035953265466703958) (lf 136901614297269) (lf 136901614297269)) (node (lf 195719848542276) (lf 7674755366246876266558) (lf 195719848542276) (lf 195719848542276)) (lf 1008900880973791243)) (node (node (lf 7969822186296669536392) (lf 954862085505450036) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 6912860231) (lf 6494019600652427411464) (lf 6912860231) (lf 6912860231)) (lf 679987) (lf 131948912394251)) (node (node (lf 15235113123) (lf 116561118134336) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 828744804740546580) (lf 1712209) (lf 1712209)) (lf 3424537) (lf 1116976278525362200))) (node (node (node (lf 352267) (lf 8412724189696705167388) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 8855464081656258527296) (lf 16040452263) (lf 16040452263)) (node (lf 136354006204568) (lf 891813892698193962) (lf 136354006204568) (lf 136354006204568)) (lf 3539321)) (node (node (lf 83418980840616371454885892) (lf 8855446056262632734764) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 532525) (lf 8855464099248444571744) (lf 532525) (lf 532525)) (node (lf 131407143297191) (lf 7969930296323065118788) (lf 131407143297191) (lf 131407143297191)) (lf 12214951990)) (node (node (lf 2080595991) (lf 105565330604086) (lf 2080595991) (lf 2080595991)) (node (lf 5436383241) (lf 104462731952136) (lf 5436383241) (lf 5436383241)) (lf 8523800631) (lf 9150359763266782461976)) (node (node (lf 15369347237) (lf 13691240524) (lf 15369347237) (lf 15369347237)) (node (lf 1080987069898670224) (lf 7674728321559367811092) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3522869) (lf 6641602571436743295004))) (node (node (node (lf 1187979) (lf 8043591158634331406380) (lf 1187979) (lf 1187979)) (node (lf 12148170899) (lf 1026932873683042380) (lf 12148170899) (lf 12148170899)) (node (lf 69825498701915) (lf 12752191550) (lf 69825498701915) (lf 69825498701915)) (lf 10201686040)) (node (node (lf 7822122132367603810436) (lf 819754096684089396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953575601) (lf 1117019159881777254) (lf 12953575601) (lf 12953575601)) (node (lf 1876141) (lf 118761215164496) (lf 1876141) (lf 1876141)) (lf 868363)) (node (node (lf 15100797085) (lf 864791191127326774) (lf 15100797085) (lf 15100797085)) (node (lf 44535388921869) (lf 118756383326216) (lf 44535388921869) (lf 44535388921869)) (lf 136905708208312) (lf 10201251864)) (node (node (lf 12416508069) (lf 136354072559706) (lf 12416508069) (lf 12416508069)) (node (lf 1531270608053633044) (lf 891813891356016662) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3490125) (lf 7527082315773431414812))))))
set_option maxRecDepth 524288 in
private def p18832 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x209417089be9bab12ac260442987ca10a41fd4dd388ae16026e8c4811ad612746e7c6230ce1373616a85809b9703ac14a4dc983b60a4a6e3c0eb059a0a52082c0f305920a52080c105001e04026e2c5090b0d370e308861f09390cee2fd863886670ccc009833a9b830fbc2064dbf8c0618a425f853b07f136f61f784109b770b2414c4db983c60a62279c50909e536de30184811b6b187c24d43e187c215ca6d9c6550ae536c61f784709b5f06340bf809a9b5b03e414b4dab81da10326d3c63d0bfe369a6d4c1e30525369e1e383869b43018402f8da09b4b195c31c4da384de0c0a6d0c4ad09e916ae03185aa853f00f403c4033806601e2086c161053e04326cfc0c302ce055c0a44d9d82d606726cdc1750221136e1d7849289ab135426d854e9b330c54189854e9b2f09ec1494d958b3a0e940034d93861234826c8c09d005201226c7c09907b5363605b853107b9357e059805a818b03fc08280c5052534a6060811695630c3419c466987720d32332c4fd0671198e18483468cc305d408a41b3836607aa01bc03700b5196601080c9052a07aa327c60d0a81192e1848338861b0c3c186854e8c8f188c24d463b848a027c017823b0c6118d605c83da856b173402642ad855a151c15a463180ba357a2d1c05d0b4518ae01a805a8b63015c558422180ba16c20f8c24b044101661b18d288093012402c404d809a07c2039c05d00e501be02e806e8687013c1a1410f8096043a086c04b02190db6030836c80e30174038436f80c20dba312c6590c61182e32c860a8bcb19642f245bf8cb216fa2fdc6590c5517ae33285fa800f1984003458b8cc2162a2efc5eb0bbd188e31286228c2f189430b460d8c4a1832303c6250c0d17fe31285fe8be718942f946338c8e18ea316c6470c6517c632385f08c37191c316458f8cd2163a30cc6690c6917a62f4861a8b8f18642e3458d8cc616322e2c6630b89150632785408b1f192c2a040098b1e00222c6c58d0011162e2c580089b170964115465182d6194269cc0671a71088e03382229a43015c690437380d20dca03dc06300f50dd6034837483fb01540fe422b80ce08aa112c0670449089e03382268453019c114411780a6045a03cc06300f101de03180768223014c088414b80ca052a0a4c06502910536032814c8697015c1a5434d80ae0d326c4c5670af10ece18883b29b0f00e40cf4d678182044e02981128147028c6b34d8589fa0b1c0f54d5d82d2045602981148ba335742e84d51806601446a84d83894e06621a7c057069d12560b684949b0302e41ef4d7f894635f60b684929af734ac24945f78bd217da6adc05d013e08ec017806e95b3008c007833883e701340f94ad38162016e028805a956302ec1d6809a8b47168c039464d901e0bac41045f595b22b4c2408ab08bdb17b433185f486ef01a41bb45cf816e065a1bcc06906f116e60e682dd04cd000614f80008b6300a403945ab8156026a03ec5b100f9001e2d5807c8007199432685408003012400086190b9e07c400380031ab5000602485a10b7200022e9c6190ba5168e2d1807c8b5b16b403e425780ce095a236c3e908fa11b210fc05f043d35e616e89109aef0b744e54d758ba618642d44257836e095c11545978b2e181a6b9c3e10939184633286108caf196432b45af8b5e01f26b8c60d0c4a19c2301c6650c0535be16083029adb0b8c4884d6b8aba12042c44d538156354a328c13705fa02c40ca45cd8ca217326b3c04d1acd35a604b82f69acf00ac02c45a58cc616926b0cd130c4d088602f804d0352358411085cb0cc617426b2c04d1ac1168e2d586610b45358e25383da9ac306a40f94d27806a349a000c059000204326afc06f04ce16946aec6630bad176e1d5809a8b2316442ed4d5380c6056c6a945b78cc216da2e4c6610b91356e08680590b6e19842ce45b58cc616d26acc5910b9d355e33586378cca18da2eac26700fa175433085aa9aab05ac17b4d53807601da322c083010a0bda2cac5950c893546054805a9a2f154c2cd85868bcf078c696414f80ca053a2ccc5531a2d0bce2a9857085e30bcc04a82f0837716642f341b9837206ec2a7466785aa15ea2cbc5970cb9166e2cd86668bbb19942ee459b8b36194c2b942c38ad20b0c2bd4d4f8ac20d0420f4d4d84f60a526a5c099092535262a985729a8f157c2c445e18cd217826a2c6030cca187a6a1c10b054517062cb85c08b27164c2f282a29a83107c69fc6010c1319a43044d3d8aca10d469dc10b0841088e12c82229a73095c1124d378b0a149433386690c7d34d62b7849b07c3195c32c862087b30f6404383e09a6710ac698c3e507f134be0078023066934b616382929a57021c04b81969a530d5c5b8434780ae0d1a693c051016204ac02d41b5811a024c01341b3836606d42a743b380ae0ecc1a3457f8ace15fa0cfc0b100a204e402d4199833e020c0cc4d25875e0f7a691c0b704e91246034830b1a450d2602b83090691123624880970919348e1c683ab06e534861d683469a3f07a40ec80269a3b156422585729a3715c42608d198caa18a6332862888df0dac2374d178ae2161c68ac6531a2719a43334d118ab215ca687c9cd05c220c2686c3f107e6009a685c47d07d211aa684c431078a341a520c437088e290253ac3c7079629d2683c34106c9) (ReplayFast.packedGroup 6 0xf046f180710daa33fa1e0c0710daa2fa21cac05717c909a6275854309cd088e047808118b1057e5eb8223025e057a111c07104461b5464f422385ea383a110cca906b6325a0afc2f500ae057c231419b88b2057e204810d99160d5464b40dd86aa321a038c2f500ae01446a7848f16920d8c39a8c9300e22f44204845880e3123c02b8d4f00a22d241b18c930e6a32540298bff00aa312c1e083c5079a0f2c17a808f019e046c01580bd0b2e16742cf85a10b6e16942da8591021a31e40388ba902be066c0a880dd07ee11620afc05300ae2ffc02a8c4b0102011c0058c69048a09a4116807b00ee0e546478061000e057c0ac8c2880e3014402b8b490056033c0478053002e01c41108151045a088c0cd8c5f046631a22cbc05100ae2d24015805317fe046c024448f9a9e3834247813b06c6015c67a448f9c2638341af83631a9e0bd4049808f00ae014c230872918322f8c247811b1b821a5434586890aea165c6994e139c1a0d8c6a782f500ae04b42308cf49c23154c2c24e0d85ea3834707c44708621caa706cd4f00a2015c5b6813b00ae353c0288b6d05ea1182705c2f508b1353e1ac82f500a2353c5a94de58032002c27c84f7066d378e09a840908c5353e028835906ae2dfc09d846098b304ec0ce4bd5826a11825b7c30706d92cb627c83748e7b1cd45a4470f80a22d4a341c2c50dd10bd6047873d01021c3c17a467780a6014459742f585ea0b6439e8683059e19da39ec2d505e91a4e25584be8d0f1a3c34983c509f21a1a39ac35906be320a17ac2f500a21b8c6a7872f86b22e02394c05700a22df41ac8cf28d271a3c1e586928e431c8421c84490e451c8634784310d151bae02b805300a22df4596841916dd0bd617a82d50dd51c3e08c819c8dd70bd4047808105b2067217ac0510dc62d4417a86e300ae329c1ad8c9485eb0bd4371c093011e124a356c11b18010bd617a8119011e02043568ca10dab024c04083df09f20f6a356c2d5033919ee5a88c0502362f5217ac67b05b20bd230ecde30c390bd622a84270dd21ccc17a86e30dd50bd639986e9011e024c24984270122353c35682f518fa1b542b183410e511b5638782eb0e791ab604780930926353c22a84270af6151c2a885670e520d0439a87210936187c3018187025e10a43568de501b61b52394c08f0126124c02a872f0e461ca424d861d1a2616142668c589a9f015c64a45898b12191e32386708dd315a42bd46e78016005c27e850103d519de16e86768d37382c19c46758d3619d2348c69106821a2a371c6e90dce353c3714e0b80ae01546dac4b709d134b66968db49a9f0f946a7849b0c12187242fc8570866217a0cdc0b705fe066c0ca84a3027d01be121806e9c1302ac0ac80769c0f0c642a7484d80820cda366c0cb022d1a8e35186cd0e8e036442646cd81a6036c3d646a38ece200c06a89368ceb19d434480db0ced1a6e366869b01b21a8a366c0d501a61b32702c6550c5212fa701c3f1066d37fe1928dfb895a12fa6e1c2bd1a99355e19184be8e6311fc398853b0a6e13bc6ab85848e6311fc30a87309a5b10f45e2c3251b7d2ef62ff862e972b09fc07482968e6311fc23547078a0e12c4277470188a6370237ec30304c6149a37acc8d16aa0d5464c46438bf6190a0dfc421037e022c044826f17310a2606782888de71084031806704de1b7e0ed82408d6b076c14c46a188aa15f233fc31d081d108621087050dbe15642b886b505ce1a840c786f70cba188c22386f50cfe1bca37ac18f093a1bda23ccc61175e08cc6354421837e10842bd808d0116159c23c848d0de61bf438387310e0214842888cac8de31444604467f88f611f45ca86f488431b7c6e1806900360034032818f0d421bcc696845108ae1bc407f867f07ca03540858421177a2f1423d846708ea1bd2696c1bf0b0119960348063003e0034332839e9a3b03546fe4c15878e14925ccc2f706052e56034806508e91ce639c8b9906fa2e5239cc37f07023052399c5670af51cc639c873109021cca39cc47d090e1ce223cc08d011201a40328545092611e2364cd130b0d197e2a083f98c0e0fe22efc1e30a9634b20dfcdff0d6a0b5438286df0bbe1a8416381be8bbf063c6fd86f70382380406782910d9209e414485df0cbe3474169867e9c03018c032815c9bff0b1c17186c898772edc11b8c42974708dc1178ba297372e6c1198c3a87cf0f9c1fd4d438aca350a6fec3e5085e0fea210c565021610bc06a84211a7e0fea6fdc06300ce0c041204df98c3612fa6fbc4ad098106ee2ac81ba8b27164c33641bb854615cc0dd865e9b87006c0448116837f0b9436441bd837a06fc2a745ed88fa370a1b7c05f048616ba1a1c3a7060e0d0c2f6836e9beb0b24077c0ef05312ece1be8383176537ce2ad85869be305ac04d4def82da026a6f6c3bb0699238616f88e09bd712b468d4de9898a379e68c85709b4b12b42614b8586fe0df45c24d759b4a13c247dc5270a73165432d42a791f60b744bf42a1854214e4153406f846601bc6ba821e84b3019c12c809a8c2f010c01345d18486099c2e8821e857f15a415f857c8c2b185c33886150c66142427785350b09094e12982f69bcb0b4414a4de39a2616126f0c2dd122d377e48b82e3116d37764858ddb85c622aa6e9c2d71ba5376622a85809baf)) (q (ReplayFast.packedGroup 6 0xe402d40158aaa12ac7028570801716842b8400180a6000400580150cee0d6c61040158016000433b872100a60d6460f400b8002005c1aa83590016338c3908014802f000400a800b00a21c842c8400b802e0054038800b023601443908b7a8017028c00a8001005a002c2288054801700ac00a802d0aee028c00080190016011a016c0a3002a117c0518695002e0054213802d0d1e023c0af40558e3e0bd2023c69b0d2100b60518015084e000402b8055013a1a4420d841d04d2141434c859b0b09005e00b800106b20144016839d162900b6000835900a200640058337162a020400584ff00f5005e00080a3002a01c405e802b005a024c08484a3002e0d640288b770e5e0dfc20d8714802f128c050805d07460d64048805500a2011c00b8501044a2cf45bb8b410e5e0c1c125813502c616b2084c0190016005c11183010d0e054c19b837b0a023614050835900aa01440238b3d1686042459d415381420d6402a8051008e131c59e8b7716862cec1bf81088127024c00c839306e904260d182450e520cfc2d38109056904366ac81f2814b087c2e9836e8147005409d802a802b00042508597002a123c000408f8cba188c24f401580e2005408e8001083200ac345808f0322062438582e10d49023e391844705b21caa00ac0010942029400080710daa02f4047808100a200540058497094a2df40b183a90836028c34585bb031217a4352848b08ca052c599815308ce2c4c5ba839100f10296028802b000201c4067808f010204640528b6706a22de4086819d094a104c5be841b0e3a0c84192871509fa1c92086c0cf0daa104c33a40a58002165c250402b80e2014401580a5021a046c08e8b4e821b0294000805300a22c9c1ad8c02814b01c401580510002014c0528b2706b21c8435640a5805601c408d870e813b114c345407388a60652015c05116a60004049808100ae0d64015809d021a08846518baf0736358a015c07100560124000835900e200ac04980910102015c02a8053008e005c2cf85a5021a08846268c071946129c05e83db06f60e341cd8c9d175e0c1c0398135045a089463040a382c6106c087400180ae325c00083c10799000603883cd0e4204ec3718b11023619cc00082fd0446128c08d805700aa011c62a8cf118e233dc12280a50146058c6ca40019622015c02a8c5519e231c465e8245014a0002588c05700a6306a33ac191031e0b1c33a46e38602015c1e087210dc61cde66c835f19e11b8e04880810032002c6f282750a0213fc19b43c180ae1b8c1ca413580be06a42c6407180e21b541e0813500ae01445b8859196d20d445bd4071826a0f04038805700a22dc40288b69094e0d442c846eb8a72149209ac6eb06be04d403880570e4233c2394c23b00e51c8625386d48dd704d41e0805719b11b9e32d8574826b0d641aa83c119c601c425386eb06b20d541e080710e422f8436a8135188a0a44373472180ae043238fc41b0d151bae1ac8355078201c404980811ac6338a1e0c07107821bac2cb8be88dd71bac028835916451bae02b8be5078201c2368c50d099d13ae28682eb1be506b6275836482c3155c2b9407180e206b40b084a100ae014423d805316d62db45958499082e12a439141618d4e05820d6c1ad0da206b402b86e38b2e168a0d6c05116fe165c0d644a180a21a9c25045a399b20d8467a448f86aa0d6c6724071891e168c03886a70da30d6c1aa859719c91a9e1ad835919fd168e038848f00ae0e5403880570b4633d2344c24b1ac9168e247836100ae33642cbc09301020e642cb416180ae0e52000c1610001123e038805700a2123c5b8805109432dfc028835716f5123e038848f0942168c0d645b58b8a175a2d1c0810126165e6f283dc8337066c5b844a180a22dfa247c07100a2123c5bf433f848a068c11d85a300e60cfc2d385cd03e5123e1cc81ad80ae01445b8805103370d4c5b4407180e201440cd81ad09422e020d6c1ad0336123c2cb835100a22da41e0c4090781165e0cd859180a22dea273cb7307022c42247c19b079b014402b8b70833701c40cd835506be015c1e684a119ed0f3602b84a319dd066e0d680710946006400583cd06b2066c2538ce0879b015c00c800b19ae066e204819a87830064005819b867213f419a4071835a0f34038819b05ea01445ea8b5283370bd402b83590782066a038c3cd091e01c4049808f0e46124c37543cd80e20bd439b8057079a1c7c2208e0b19e90f362c884e700ae33641af83cc8b2306b42c882f500ae01445ea8b488b23015c2c844e780e20bd439b85970e3e110422c84e68b2f06b402b84090b2333d403882f50e6e06b4226868f01da03cc35382e50da10e56678836319e906b61ca81ad06b20d6c5f58be917da128436a41ad80a22c842c881ad05ea1c842308b1e835b01442cb41ab835a06ac2c745a18b1e194a2cbc4a3094a2c7c1ab8b1c8b2301445908053162e2c64038813b163e0d5c20c8b1d094a1c8a038c49700e1057e2ba869480e3057c36a807089d717cc32e407180a201c45bd4135826a023c040805518a6088c0cb830102b631bc17c81510c762ee2247c35b0dc6340a1e0c2f51bc6123c1aa83c089cf024c0478057092633ca0afc07102be123e02b83cd8daa33c20afc07106aa057c1e0c6d519c5057e1ad82f502be) (ReplayFast.packedGroup 6 0x18a431b8df7046a2c7a052c24301491be62ac86f88d9315bc68c8df6867718a43018df706760fea2a0c56504f2150231fc6c90c7d1cee33586031bf91b6e39d86da8bf317e45408aec8c5f10f446a45f38be618ba076c1530a8a03b23e6c7cd12992cce07c82948677033c0e08296847312b4293823104720cec58f483d85ba20f2595c31d0985231646289248c3b187424e4b238aba157c47a40ed81da1154206448f891e2c7e25684f0918b0b8c46248d5879634b2361c2df11a91ace35986c291c70b7c4714b1d819e100258ac30d066d184e21e86c083530fa423e861308d901be0d4806e96270c8466f8cdb06fe2eea588c2790cbf15841f2865e911b155c446487990f211da55cc09707b51c3e3878d0a9543078c26447618a121d8254fcdb71a652a7622d8580953714242cb46498c46192254cc3e908fa34f2543c5470af52a0e13285269503141c5744a3b810e124a491c3b506e924761908d3291cf07dc27448dd896e132246dc3c9118f142429248bd9aea15c23a8c3cb0ea116662848598913f111c51d488d8962141c2b94887911a10f422388868033223421e84470f6a0064548488d913e1104446489f950e10dc54a488d88562aea443c431152122062a985590aaa26c243cc3b50925213627484e303f21472375c3c70dd511ae1b5846a907b222416f8924907701fc044819c900f113421b87ba900715642ab89768e531ca420547fd86160dd23f3c5091c21057e1b5815e8fcb1bac6a447df8ad607ec25b84e48f9b0b8c46e476f87c6102a3b0c8fb05e51d4628685248c2b13a427283bb068d11ae1f484870c2a11aa39fc4870b091cee17182dd1179184e309860b1a791cde08582d518091c3e30586128d670b7435946b78e1e1adc403473185ce21f2397c2eb1ad501de05680768e57121c23f8aba8e53104407684608e4b0f1424d472385c62302390c2e30fdd1c7e68c856e8e3b0c2c426471b85c61f9a039c07309511c5e021803f08211c566f38dfa8d871b0c44346c1864a1afe6ff83f987f218ba357c6af05ba0b9436046b985ca1ae2357c6af0d7d1c3e17182e50fe11c2e49082df11091bfe17282e711191b6e36d891c8df309e40018db28ddf0c9c6df46e385c6239a36dc2df11011b6636c82dd05c6231a36cc88d05be249a36bc89f11b6042c3b046d581aa1dba356c6ad0c5d1b4e24085848da30b9c4014573868210dc2b9865b0c5a133a2b1c2790ac6163a365c27106051b1e04a81948d8b0b7440146c385be248a360c2e30fc91afe3ef82df0ff91af621687ea8d770c5c70346af85c21aba35cc2e30fd91ade17388868d670b8c46146af85ce21e2356c60708011a9e16e883a8d4b1ffc17089188d430c9c698469f85ca1a7a34dcd7712211a662b78d490aae15644cf4695888e11343e643e187c21272348c2c105591a3e06180fc8d17008c00981028b431684482468785ba270a33bc55f05d6161a33ac17b013519ce29a856e801712c42aa800a8cb3181c317463d900a0b8449046398a1a345a1e0c6550ae90dbe1b783c08c67190429246318ab614342c245ff8bfe2a8230cc56709c517fe2868a988bf314242888ae68bd314242888a9a8b77036c06c87508b5b142428889548b4f121c55c45a385ba273a2d0c2dd137d166e04a819c8b2f141c54f45918682133a29cc481093910a606d84288a370c9469945198722244227ac5091a2d12862798509091f18cc3378586891714346f9441d82ce026a19dc33b09810f361928da4860b0e1c18243c1900e0b8449143a992160e8e172882a874324141cac2e510490e4e4aa851112b50e46172882e870f0b74172882086df0b74172883c867f096c28e43078aa6156447f430592020b843fd43018182196217ec09f0c610bd62ad86d080df027c03742d197462e6a15ac0b50c5502762ab809c81230efc048424b805e1ca2111c48f0b45057e284873080a70e84029415385ae1a8209ac2c71b7101860758dc280bf0ddc1ba83ef0616104202ec05f026a0b8c111815300c2017412586c509ee057c360424b82a6018402e84ff09f6057c39d42238e7e13ec361405f826a1bfc171805f09fe1aca02fc15300c2017402f82231b4e13d2111c4ad0df1054e0a984ff09fa092a0a9c1530e2e140417186c082a7054c11182b509f20b8c36242b58446092e17186b8844713ec280871a844303646fe415385c61bbc28086c31b4212b431c863d0cae17ec3118dff097e0b7435d831d0d6e054c36382d50496109c22886bf036f0f2c24f41538ae2155c35e4135826a06dc35781530d9613f436982230dad054e030805d04421b641e383870bf218640a986d6836f018402e84ff0a0206da125c40b0a8a15f2111cda1095a18e411c85fb0981054e11086d900c2017c0a9422180c20174110413580c2017409a86d9044313e427b81b78dae1b2c369815f9b4218f42ff8323071104d6030805f0dae04d40a9c4f30db504d636b86370c82149c28486da8213159c33340a98a9613a2051c5290a7215d2050c3271b49027621683e50845024e6ea84c1095a2a02048c3590e6d01660408b7b00b22dfa040c6a7072901ee54e8327150500ce054803280e30fbc23940558976009a029c30506fa0db2028c1b71a71011e168857a805b06bc0fe402b8a32026428d4019885e10d421d8a94802f))) (q (q (ReplayFast.packedGroup 6 0x2e741178ba092b321c4069895895a334042918c74955f2abc2408ad0855b0ab4102830296332d3c58c8bbf02422c9a58cc11f023a2c625c1cc231706046c5f74b6d96ce0d7c5b646438956190a61ec5070a4930e621686a097e705e42494b7983ce03ec14b4779804e34345a047718a96150c157452f84c237c226ec7710f1a0bac3bc423789ba317411b8c3c89bb08ec1198c3884eb0954297827489b31364270854e89af135c26e4617867a09a21d5c01300b5032e01c8ad281930324065430d861a185a1c6c38d07552d9e5bc8b6706b2337a5bcc35106aa2de207fc2931a9a00fc07f49d19bc227425f3cb8505be24024b4c9c705d625a24b5c9c905d625aa5efc8a119c222da5c8c02d043525c64b88a26971b12ac2694b89971208dc1178b9097132e341198bf2970f16ec3db44df89be37b25c2c2dd05c62282579c77905ba1d8a406cb8517bd1d263a48be707022e223a4c38306fa2e1a03dc07b15e51b563a4884f01b220122ddc5bb0daa2032715c2eb12cd38a61ac835116d1389e651835119153896138821a9c4703e47004e2183f6086270fc0eb1c012f3e1e4849e8ba3029c2e84bcb846e08cc5e54b3f859e1cca59cc20304812c2e2a3854b09c52c2608d8bce8113022403f8194960f2c2459c8b07045e2c2a59cc233046e2ce2054c54701512cde03f800d00b52c265848b3704762cfa70ec02500460a02595c3e30a762cac2084e1b83b631520a4c477029211c270cc71f1bf502b605680789c2f0c9c6fd4e15816200da5dec38b177a1312709c24503e50e6e1cd829e9c2312ac2b1485390a6036440548bd8962141c45e4e0f82ce173a649c2c70d951c1e16a8da2874b141c1d2870682eb0abc159817519260442706cdbf1b65382e05881969c0f37fc220871e9c0b01042054d419a620f946a045d98a1213c22e6c5d1163d16e62e585cd0b8a17642dc4d978576365a12dc25b0455379e1d6834c8c170b042f2c1fb04250a8e2f2860b054614fe29f84228b8f11442bc45a98b8e16a26f2c2610a39378e00f8336829711940a542438466090c1334dd58106025c1ee43ab87561ff20b7c00f02dd05260b981489b7305dc08a45d1834a08bc2e8416f80460cda063c0c702dd36de058819c9b4f04540898083001e016a2c2cd510421143e16986ca8907143c24185849b2b180c1104d8581e60a626bbc2e510f535d602181ea9acb0b3c0f18d63950e0a4a5d1cc59004e038414a4b3d81f2353237ec50d0df9190e2928643097d1756284871517460e961be852482cb0e940b28b3c835b06b42b742f58b2a12fc17a83510a490bb60b282ed0ba91bf66ea8d610c520ba432086fc9ac3122c6b08dd49ab30ae46a64d478572365a2eac0a7074a1752087c043021d13362668c968b27157c2c98d468bb7059c03280b90bb5058e0b38148817b058c20b80bc8bdf180c2f741ef83de134220fc3e5083d353e1aa8ce29a9310fc1f04d3d84ee163a69dc1bd04550af615e82948497027c1254d2f808234bc07f4117822e34e613f82949a67114c206481b90360b844bf4b4f97a62d3c08d8c029a5b0214043851c9a33025404b851c9a2f000401342b784462dfa158c2b103fe0ada685c2db1951137626e854e99e715ac2744cef88b2221c65443db86620f6a66bc3ef07e6053a62fc0850b352b5e0b3814e82070104081472b8e56317c56b4c5b83d2335a5f0c44117c130de19583f108212e7e63b8c890b063232168c2d118b62e7c11d8c36821f01a40874ce185d6223a5f6c0eb03392ae61d98268828f051c5f6424f849e089a55ac083157105be0b78110836306c41144a73956a29cc565410f8616009a05ec0bd021d312e20884130a8a15341f98d0d08a606bc1598d9b055d050e0a1816901990fd61fa81471896248c23b4c4b88e211cc1ba8147036905160a2847297b7312c5ed4cdb85be274266bcd1f18b2335a4b8c971139d335e0728294993b0c2462c4807888e201a649c2b30197032c2a74c7181ca009a62cc27d04fe009a1edc32b18b10ebe1d783da98df14842994c5981f23162634c3c5093d317e2408ab498b32e5414b827d004d292e07c82988f3b292c3ce417b82ba05ec0a74c5581d60a624b2c2eb12c9227e220889e9897312c6064c53878e341a625c11b16b5311623e87c092e30bac4b843d78aa60f5a33ac087012e06720c2c1850ce9306613c8966947f0f1451f4bed87ea11ca5f1c3c5126128fe190843d19bd1e763ce8a3e9497292c2168a4b088a1e4a5eac43b0f65292e51c843b0f2110ae5ea844308551e76525842f0f39166617585988f6311043d847ab888211343d54a8d886e11343ac47b1951a10ec3d84be1886e28e25eaca9108721ed2215c42b0f7d2eee4bf87990216291a5dcc4ad1aad26e62a9855913712ea6184834a974712b42774b9b843200dc1094a7386d629ca473c48711cd2df6440856e918b042c601483d907a23125bacb3b05252dce28488fb1a91239e1f48d3a8b23141c2c846338c5218ca1ebc55d0abe267211cc50704710f4e1eb83d30135015625c8054897712ec473476f863a1dba5a1c43715792d0619484108dcf142411c44c18dce130259ec247014e175259dc1d503c2009a050c3270d5a0282576c5570ab22662540c2dd11ed253605385d08dcf186c37348d583c20a5a11cc2390c82) (ReplayFast.packedGroup 6 0x2eb464d8381190d2b5e56b815c998703e447d8413081a010c7014c71842e357c109441d9c3a32fa000c00108391ce600087389677000459d41d38002074a071c00101c519ce00086728a5f00042974171800205c2611c00118450ed600083b480ab000402a430d80020c32087c001021d1de600087788bb700042ed4ba380022e8a0c2c0010309312e0008c4a98b7000462d4c59800231621edc00107b50f4e00083d28b5700042d54c2f800236ba60ec0011a3d026e000809a981f0004686465784f632fa1fcc3270cae14d429b83f9097d1bbe3778db2878311141e04c0d831e116a5fac1db04de0b1c14c8d2704350f0637783c09797339c66e8467185d2dd60008b748c93192462e4bbd8652102a5b1c00101ea31c2375c6eb0add03260648110961b2d8c5864591896216425cbcb97052d2dc607c8b971b5923ee07c88fb1b592a0e14b88fb8a9a1032444c0f90821220e2e384510a8a10323f9c50715050dce23283728e3f076c6d64703887634a236ec0f9082515562aa850711f5105e20b8c0e82c310cc0b046d18c0a12ac6fc462181f217f620885fb8a9a0a52285c41718190f8635c86d1110506fe3f982e5111105ee0488b7b1a9e33c20a9c48107c104165498cd0804f0644082854d01e6009c2084091812238a45b8406d878a0f2c4ed4027859203cc35a80f31b76010c1648d4d037e041413f850b004e345c195818700d722b4173882c804f03cc6dd8043063a2f2c1648d4d037e04142a38153038209fc2a6850b00d622d438180271682061c4ee8833078a01b41c585fd0bf63694510406b859203cc6dd850b1a9a04142a6827f037e010c18e81c1088e1b740878027168230741e2862117ea2ef423d8db100d605ea36ec71f0db930764b0871f8ab21c7a5fac4470e3e2f562ac888f05ce203a5e5c2c901e635340df81050a8e054c6dd81c104fe1534285800112ce282c5e58559063a010c013832b14062f5438f88ab084e36ac173882a97ab03cc16486b4979703cc0828b978a9a1042285c27d02090f0e28583c30a492e36283893797961492496ccd1198613b4633441d80ca107245ec937064224b2369cce519ea0d4467f44198aae1b4a20bc4190836105c65c44199976106466447398a922e32278c73917ea2e5c1c18c1c845f15c432a863711f608bc27848378aaa22f2352c6a505ba20da4a8c2e512a12c265848b4494ef10b45ea4375876e0dd2536ca6d064a29da669c083012e0f7a326c64d10692f2e1be84ee8cef344468a8676887b110421e476b8af6117a266ccaf099a31323a6cb4f0e9a036c3b54afb85ca1faa4cec2e711491dde17387448eeb2bec4ce8777085a1dd24cec42f088a267257dc773131e10ec4cb48d197962e2a21ec43d11a12a4e57d8a92967715341f883f3167636b220ac415082e302a648c5470a9613925f3c4ab1aad2f061e48528970f0ec41ef493d801a378a429cb1b023e2f023bec063048116ee2dd8b8710aa034c49f41d383a607740134281837213640fd82808edb1db43be87628edb034c06a89048e9f1d3c42980d501a624f23a7c7b50e9e036c3b64b9185d623ba5c6c0cd00a925664ac87da83e331440f88c6696df274c21f89d68efb1df441280d90e851df606d80d30ef92dae12b8240906f0b9441b4afd893e351457e496992d2285a5b3c9c705c220b25b2c5470a9a34ea56dc54b0a8e15340de825704b613924cfc90705ca209a369c5590aa6267a1ebc3d70aca26ea078c72b15b5038e07180f1004d14be05c852e84871574369409f813e090a315c55517190fd601083f4874f0e9c5b74133826618aa1cdc22d17cd09d605d827482b70b3470d40bd823a02f201dc15b007502be057839a96c3155c2b943f5801e0fd2473c55d11cd0c06007830088571eac215429f86120c4c208425997220862055c0ab053d04c609882b482e305c412c4aff95fe2d9c1ad835706a62d9257fcaff16c20d841ae8b6a96c3334c1b18b6095ff2bfc66a473d8e7a3242339c0f701ce015232bc327087e3832310c4470e4a187c31086290cae19cc6ab45f38be634222c4c4810b1134a608585c082c335cc0b04ced8aae35220b6c16d1af51b363668d2908192fc62298daa91f723ec2b84b0186a22c0258ec31d16391a460fd8690971f03f419b4b6d89fe1aca297c3b10a5d231621d88c4960711446e64b018956133a57fcb6d19d92bf606d840095f72bec57e851116012bee284850d15f52a4e57f8b050a0e2c0a2dcc1a30476027c01785b88f832a4c22287c08c6714243198dfa8c7f18fc29246438a1a190a3d5c4370f551a2e204868a97132fc45c48b8e9bc309740fe4c9d8526151c2be4c1388a2160221ec43d0862233a410c7e305be208202bc05719392d8e5b2837f16c52fd639c8c128d170104345833897e301ac5c48bf104762fd265fcd99068d1b1e04286c6963f0104558476987060e0465f46d58daa2c7c06a80db0ed12c7e3d780d3127101e62848b1e807702ac01d80789b2f2a1c14a4ce19b320d2a30ec47f0c39337e3958aee8e3f1c7c2624c7582660ad262ac2cd18a931761e485249847316414b4bef864e12fa5d2c32f08212e866a3803f1ab117062ba81230b8219725cec1db1b2d03f6011801301f92d3e5a780d501b220225a7c85101a624ea1dac069076a37ba11bc237174a)) (q (ReplayFast.packedGroup 6 0x312447c99d104920be6b38d390225204640882e70e86203c462882690231d4c45388c5111d08d603088110de608d2408c2c70ad609ec0fd8d4d055e0acc07482ee846b1edc35884190ade195431482350382078c6fb806a846b018441887b7058e0a4c14c82770a8e152c13e8ce7037a08d4035832b154108d620c87b70d62018416384cb046a1b22358c8b105ce20ba11ac6b1046a3182358c4190ade195431b8653116238642568da10062000c44786b10ea607cc45347b797ea01823d8c26f058e37240ed85011bf11d6616386b501f609bc5b282570eb101860728061084e1ec44108dc70a9a36ac22087748f630b340ed815b1b0a1e762208dd68f2722844e0406181ca1e4c410859917e2018462a88ad1bc607042ac86c88f27039416684ff03b6056c6c28a371bae2d9c29bce070a6e1b023bac9bf05be229219ec81105ce224219dc4ad0675039619e88210b320394437877481cb15ac13d81fb0576353415782b301ca366a3bac821083215bc32a86030eea22b425b81e315420c741ed8793137e34c44e0479385be229469888a687b7388c1ed4775883215bc32986551042386436484ad063a07045b88775137e0cec4e047759042106470c831d0d9207045b884ad0ade194c32a82df114a229c19dc3e51a7a0cea2ccc9cb05be22c229ec44d0f250cf627d8b9d09fe0cf42cc85010a79166653b85990f6114f620c856f0ca6344c29e87751562386229ec4190ade195430189d913ca2f1448e8ac0867b14f45ce841903b613fc525871f161a388c5b88c37084e0c742b886531a260cf438a8775942625a46e28a16867b106427f8a1f13b20cf4508453d973a106427f8b67146e14f47038dd68b3315b43db87750b321e7229ec4fb0a0214f251bc841139514f629e886f889a10dc3bf484185c220ba29ecd0f09fe2d9c5ce841903b614f414b8b97063a386419e88408a7b2e7420c856f0caa18a427f80cf10de14f2420c84114650cf62b7865b0b2a0c8c60a83c7035a141419e8b0a90df343c27f8b67173a2ee44208a37174625ca420c2e1104514f620c856f0ca6178432a8629108214f440d484190ca0b8452e453d8a7a1e645dd85c08a7b0b84420874b10de21646ab82eb0a7a350a108c1f904d6084261bc54d051a30da5b2cdc903b608446a8805b0dbe02145b24e05803232a212dc25b04d1380e19283230f412de61d9817a8eb3076c3ac86de962b2de458a4df984362b6c01986de9b5b10ac58fc45f1951135e0cb80b10172135c10c46cb8d9609c46d64ab1864a0c8c4e94793886e1e4a4b1c9eb137e0bac4b148d5963e2354558424f849e084a6fac56d0322221a6f8c3df073d36ee0f08041053134a62a68c3796822e9a0f9c3ed03e52e9e13e8ce7174a31625d1c5590ade196c2ca86550c6e1b24256850916e62e9c2ec453f821614fc6a14021859a31640104831858e15341f983f116e91c8e48282e311491c2e69487230e1512ce41882e711650fae170885a83e717840858d43054a068c12681f30b96163425983eb0b1d19de284867680432e8c0108b7483d303e45b8841103d230da1c9c39312210e260f08df482ab05541c44a7794ee2a3c22287bc9a2b36ec3fd46a785ca216a31ec63d05ca1a9a5a2c5450a92213208fcbfd023e2d1267accf514912eb61d8851c943b00fc20949c985ba2722362cbad0d8925ae4b58a1c955f34544e445a7955e11fc2d3402d84e2086c10c802d04ba0c0a5b1c0f503c207545b1443d85be10f207ac293053203d462c4b6396c6316414a4def9b4a24326f1c95f05be223a5c2cb85073621da6ddc2e710ed36d66a7890e986f07646074c1d81f230dc47d840d07e6307246bc8d705ce216a5f8c1e318a9273609a85e70eef0cac13e8ce68eb3354410d44938eee1d620b9c173092520264e682df116506fe0df8bf110111f8e6d9887705ca1f8a6d9c2e705c61fea6d7c8ef05c6223a28bc517192529ee1908a7a9b5b0bdc4e3c08503f22e6a456c9c71159145e178819103020bdc04c85171675271e16f89c691370b7c44d4da585c622b23b8c05509c903263b880c89af707ec6b9c8dd096e36d4184861497e30a0c17181be8e532fc43944d4f85c622ba5c3cb87122520261738808970f0b8c45942bd84f603cc15e40979a5a2e1a039c097077a01ca425c441109522fe3f688be9a93321c4e34d2985ba1c2a3f6c2e105be1fb242fc2e110bd347e17088568cb3018441044c38cb2130a68ac2df115d28ee16e895681870fbc0a480c308ed020e0418a3a91430b8441344d789ae14ca410c82105c20b9c4504d0d85be22aa673c0fb19cd038e1f88c0f01c60cbc20947c19c0a10323dbc7c1085a10ec3db48bf90720b9c45f42b985722cf2676c48119d934264e682dd122533d616e894499cf03a468b4cdd85c2219a5d5c2e512a520b65d5882c99ab2eb441c42ef85de0442643c2dd12191b163628838975b0b84172891e97570b94486495192a2219a431c2e110c52e9e2e88524967709c429984f90c692c3e7118b3a961b03e47118b0c8b27042c24385928e0303cc3804b0d967610320dec1bd04510e0e5c4811f160d03360668ba51a2d079e2088b9707e60fc40f381d71a2d0e067138c9686ff021c04b819486fb0e041c1837f06fa2e9a1c1cc8507062eaa273cb0d09ce0df41c18b0e8703) (q (ReplayFast.packedGroup 6 0x7ce12881fc83df0b7c453409d951e2a2c25887f3119e140453584ff171a37ec54440618f5e1ecc25887f30eae14043d084ff171a37ec3d6401585c20b7c3f4400b900600242b6856f0caa18a422f800b12ea37fc4bd801512ee200c2b7865b0c5a09344be400b801215b422f800b002b0184685400b801215b4401856f0caa117c32d85950c5a18a40058a39148a37fc521809d0506078c27b8a49002a312204ec56d1a15002e00488030ade194c304865b0c5a07bc3c8879707ca12c4005834109a60a7404e41ef801215b422f81cf8216357461040158962005441b85070aaa30f40d2822f014e099c2da81ce83cf0b8440740d185c20b7c3f040bf961e222200ac4b10a2607ba004c015001222042b7865b0c5a079c0f98245017e03444bb824d806213dc4c040d1802a07cc1228009110215bc32d862d03ce02fc16e88f5006213dc47e40bf81a202fc47740d1896222042b7865501a2093416e85730a222612126c62913322ee4280898681a318a447b8bb901a1091600a81e7054d07ce00a81e7001223e416e897c83cf07cc00488810ade196c31686550c522c3c07c81ab08220c744b68dfb12f60f5c27d889a802b079c0f98009110200541528b850ade19543148b0f01f206ac208831d1bf6296c52184b10ae614445304015802a079c5c24015802a091425881e703e60024440856f0caa18a458780f90356104418e8dfb0d862d842888a16848b00540f381f3001222042b7870b0caa18a458780f90356104418e8dfb11c100560f381f300121acc58780f908220c7450c80150357078c0d54015802a238a0f3c4fb0ada0024440856f03e6098c15281e705b6194c304865b0c5a093413c82a300160f8c122803106820fa43cd8a4f0216109423d8471028a051c1d9811117fd0916524850104890a8e00488810ade196c31681f304c60a940f389c90499079e32d862d0caa18a471180f903b613ec0f381ab063a37ec15142a5910215bc32986090bc21e645dd8a4714c60d0429f8423084a14ec2b9858314d1098e27d836f0ada0024440856f0caa18a432d862d0b2a07cc13182a505b60e4c28083da87270b74258865b0c5a00c41c98b6087b733d4122c4b10ade196c2ca862d0a0e30f412284cf0dd607040ef83511bd229c21b7c009110215bc32a86290cb618b42ca81f304c60a9416e890e854b388c58780f90e3e076c27d84110d6a06ac18e8c371bf6283c152803114250a965618a710a0e3052131c4fb03e60024440856f1af2196c2f880091c462c3c07c871f03b6104435a81ab063a30dc50c801514f22b046298af6849b246c4908031124907ce41084fb03e5091625888370a0e155410e84d104c609040f6858483e713fc00488810ade196c31681f3048a093443282e5122109162b6800903e60b6c440856f0cb618b432a862906de37dc0e082450c7a33d41a0862b192e07b41a5801318e109162b786550c5237ec32d85950c5a091431e41f3801222042b7865b0c5a07cc15283d7935a26a44d5803113310a96440856f0cb6165431686550c5225b46fd8bb90a02262c122898883e700240f982a485df0d2c189840a854b22042b7865b0c5a2844126c24d0547296c52f803114850936440856f0cb618b468f8cdd0062218a0f9c1db001222042b7865b0c5a195431481f31bf62ee418e8b97019e14041268a2b146a00c4518424d8ade19543148bb9049a0fac38187a6849b15bc32a86291bf6196c2ca862d0cee091456487030fad09162838b01187907ce440856f0caa18a44208a6317ce140451941e98a9a2e9a0e5c43f07f106ee2ab83d683570f6c0d3ce2303d1049e7118c1c821b008c1fa40ff87e22d0207ac2450b71037e13d80fe8097159415140318ac21642010cc5b01e90026004802109f62e12004c021006213fc004804b017f0b741718890809715b416d84fd09fe20f416e82e30eaa22ec45c810b078e301c6518dd5022900260108307006213f427f8009024e20f437585090db100c600480210aea0bbc26580311a920b7440186550c6e18a432984ad1bee2ee46d081cb170a0a14280800312e61e3c515870903e500c62ba8307009600c46a4404b809623dc3b387031285012e2ba86550c522ee45c280d10a0224ac38187648063033c32986090caa18dc31483f702a212b46fd8df71b420c7c18e803108220f8c2c781a7017e037c2d9858b0096013c21186ce81a31404478400980422db401089110aea194c2f086550c52132c16e8803177629743cc897f063e09e415285c1019e0a1c06b8b2b035615d432985e110062eec3cc897f0e261c440dd82a501a20024126810c863f0c7c25784be871315b416d8b1e85df0084357802106de15d432a862909fe1b14159cbb90a021a92093c931123223c433b8932804301841638235004215ac13d81fb1a9a049c15942af909610fc2198848804300840308235004e37d2010c23500c2061c11a806107121bcc01084b9004e0abc5ea86b1111e15bc29b865500d6180c5508b1d02690abe3d88060846b08d413d856b00c20b1c060c1fb0566353406082ef055d08d60308235084e1edc163882f102222960c78806846b018416382350ada2c7a11ac23500c215b407c8e2310621034450c18f08c108d63db8061046a0314035888f0a6e1ac2062c2c7096e078c55081350082) (ReplayFast.packedGroup 6 0x73e06a81ce834f0f943608782812f0b0c04b81a710b61ef406a8d651586073e19286ad1bfd069e1618097059620bc0d381cf103a042c084887300561bc443541cf8586025c0d38d1d0c0a186c1658d650af6151c14981c1079a284a0d3c3e51aca1b043e94097951e2a9c3d982cb105e26540858109005617a4604408383220b240d3808308b2221c0e78a9515762bbc1f285090d8232ac5708097193e13f453a41cf8106116444383cb193e0f6404b8cab0a1213f45548acf039e2be2041c459110e2c145758871159a120465380831a4a327c1e28a850a020b9c47541cf87ca184a0d3c2c9034e16020e5c73506a22d1a0dbc0991ad1069e164812f1b2d05e60bc8bf302c3026417b40e595260392068c0d11395054e6958d8081e70b2c2c040d197ea1ac2026c44d086e1a32004c33101ee36f2001c0090006206c010c24d0012000c4cd89a50866155c0a989b480130084001800903120342010c021000614046f140218006034402681cf00410136001804d12bd03460f3895e804303cc0018161004203420b0c16105c2205c4098819039620520b0c97912e625ec0e5897480430a9c01040f38006378c004815b00430084001804d85ba23ba010c00312e625ec4bc8977100610cc1918e188007000c2cc8003146e00240ad8021000635e2010c0030012291c0c4800314aa29a42ac843302a5005668689c48007002402681610042109c00180f3036e069c5f88014834f109c0db815b0f3903ce004804d02c2008400181a701e606241708dd7085a209a079c1a7084e15640798413063a1c5414e8427081a0fcc2a6854508262a0c0eb830d086e1c9a0d3c4270ada069c44381b781e60cb420941a7834e140421e41a7884e156407982668007013401081ef0012000c0c481a6802b0b8416f86bd0029069e17082df086e1faa001c1ef0042013421e80030042109c0b0812704c5000e0f78021084e05842ac804d0ae219540048003036e062400a862905c20a92001c43d084e15642b8865501e6069c42f84ad0006346a0d3c4270ab2069c15788fa83df13fc0b08021084e156402685710caa18a400481ef056a06dc1708825054b10b4152883e836f03cc54181b7055f07046f542a59c2e215a0f7c02102c2013400482b505c20a941574021804205840f7826316ce15642b886530caa375c19d879283df05840048bf1001201340b0802102b615642b886530caa1dd4456833b03dd0a760c487ec836f03cc699854d0a8a114c20981b7162a1fb20dbc453198500860048161036e098c010813b024d06de0db8161001203cc14e8820856b00240ad8160836f00242ac8161036e056c45641b79c3206dc36442b3888e10dc4a04161970a13fc0b0426788260c7438a81a7886e111c55b4161809a2e142ac85710caa140431482dd190e05565dc8902809b069c131804c81c7142460a404d834e20842ac85710caa038c280804c81c7099c0b081a70012114c079840d08261c042ac831d07e20f8c07985710e2a19543868839149a055419780e3117e075c61141558c2217ac517836b02aa11ba133c1a704cd0a8e25684bf0ede163a133c6af0ab215c432a8629056633520b0c1a7104213fc0b0426389fe20820b0c55914820a8c2b786550c5205845218dff147105860d382a304ce156452082b514a2098c0b042b58ade194c32a833b1bad0a8e2ac8267034e00240798a41054e0a8c45f42a780120a96079829c854712b438a84c1063a07045cb429d859a1ad2001c003038209dc14b4267834e0e1c480426389022982001c4ad0c52000c6fd83e30cfd069e0d3824d83120022026cbe10099069e00481a717e2069c27f8b84839f2fc400441a78ab2069c44f81cf0ade1954026c603009a28f4521891d145d013631485370099073e44f856f0ca619542808b85115a1dd419d89c0834f29040d341c983d20a520dbc1c1063a2dc20d3c0090ab206dc0e481a709ee28b452b86eb0a1229620d3c32d034e140436d41c9839229420dbc1cf09ee13f40db41cf801215642b7865d0c460724521853914c106de2ac856f0cba188c63481b7146907262ac856f0caa18a42b684ad0d921c545dc81c1063a1ca45b883e3170a1be42808918801309340e481cf00120b84122424d8a7a0022122c4370e89073e2b68009084e073c586842a839f2bcc0e4c44d001100863108e2306560082068c0d1067905962848b7309ea1f9c0b2852483871d345a787b2820f0f1c1c540e5805632aa04ec9bd05be228a030c50718b901365dc8a2880170ad41aa8b5280130024005896c8013002c4f98009001615b422f81cf0f0d002e0308de309fe002c12280e5110215bc32d862d0caa18a40308009013a13ec0268dff11350136440856f0ca6182432d862d0caa18a43b986e10dca263c4c88993112a1b24256831f16c20d040e481c30a26134c02685cb0b1a0fb40838422813b22041eb8e07131e264c446899480c3002c04e824501ca0184688865b0c5a0b7c0f78809006222ba030c4ff048a039404e80611a22196c3168559001215b422f8e07049a1404456424d8666093453d8ce4849b0ccc672832114da00c4538409d89ee13ec03085591c0e22b2030c00b1a22196c2ca86550c6e18a4004856d08be0914072824d013a073c03042518d8e16aa126c4fb00121dd2122c0090711))))) (q (q (q (ReplayFast.packedGroup 6 0xd414c41279a760902079cb0917f901fe54b832114f1018e031806900fe02346f840e1866605ea068c4091a5d025e2338b768107066c15b4047808e2cba026c749101a2f72021c09700860d841ae8b7a80872da41b18ce2807f3854070402780860b1c013803f0532061c70a40439a4e009e01f818f007e009c0c382cb0086116c0268620804f010c01f818f08b2009c230404381e6020c27e80d1025e010c01f8083058e049c71180f9039104be04184fd01a20b1c6dd803f11f6020c093c33906120e6402c408381a200fc074812701060b1c0c78dbb0619043e0f9821a81d32c3419940df805e08ec6ad85a903a1034601f818f007e1b740c3842b012e00fc36e81870856020c6c083ad056d025e6728cff06be2dfa041c097007e061c04180d1181a0b2c0264083812e00fc27b80df01f223ec041840c81bf13dc04b84f90665025e04b803f030e0344165862118190346450803e812f025c01f82c7031e068c1d6852b1675025e01f82c7030e03cc310812e807f0b1c01f408387e2010c27c8336808f307c1af8c16807f00fc0138047016207ba040cd55060501362bd85810a8e102414a4047807e09840268d4705260a64210827d01f6025c02383290eee38942814047807e0134149829901f6152c1308047043609c42648076808f00fc023804d05261534131404d807e011c0138081009a09c404182188183046c5ff40838306324c0ea86cb1bc10136040803f1ab22e8413d804d080e13e427b8337192609c4187854f05560862026cd59007e03a413d8ba1004e020c20582bf0a8a15240ba81af009a20c2041c081008e00fc01382710182129c2998ded02f50206130803f0102010c068842103b209840688421007e02040218083039e140a068c081098e00fc0408d59080e03a413080470086020c0ea810f0292140c1cc8329095206d424a40838812356414a842118b207a41958502810300fc13080810816020c21088308107102c2a2857d0a9217f414780e901f6009c0ba81af181e013615382b7009a0932040c03f0bfa09846a9808103c605ec1d9839f0a050206253804784c200fc01380471a8e0a4c14c827d084203ec04b808109f20344204830901060162068c047052600fc2a6840b007e009c06f8460808f00fc0138081008e118427c81e103aa324c695816b0c6a065c03f809705b600fc0408027192605ac0cb807f1062011c23084f91a5618d41388161051e135c1a68afe808f011c04040839a5618d2040c03f004e04d406880830302075c1058b7f1752020203bcb7900ed04d601f802701a215fc0c08235026907660ec832b012d098601f80270eb1034601f802708c2020e01f82f901060342105c181063d025e62c80968303201c0f341618bf6103a09ac2f9026a0342097c42b056d045e1ee8dd50b620ec4134406b94ea2a145528a3f15d500fe01f806b058e0386693829881bf0b2c6b1403f807e3854035c2c701c200fc0358c9304e2086412e80df0a66137c02c40df82d602e40cb83d501360bdc00d80de81c300fc035845f0596011e39982c3005900fe03582c9007e0ac4164820b025606441818d4d03021bcc023853304c20bda023c52f02c22cea01fc2c900d63894035804701c20b2401f828f0bce0644287827103aa04bc10c8581110e045c14e82ab054a235415b4117859209c47108516808f0b2414a8547008e06040c884591a9a045a09fc1b7069901ae5fa806b0d61045e08b813e80d701ac2b682af0856117c1638ca8863f33945bf82b706be379c67f430d866a0f6416dc30900b10ad60428095032d0ac60958298855f0b24035856d032233ba153cd99036a32fa152c27b0cae36640da429d8432088e6f083028337088c0cd42678ebe10e446c424d8d2e10e4396413580d6020c163813480ef140c03b839e83970a44208829f0a8a15241a581ff0c29068e6518b5306be322a09ac1a3004e064c0f781350396093469083f104c7129c205424d894e0ada0e5c0270eb20e641ee8503011a273209ac027032607bc3ac80e5076604d40e5839f0a06177c5504135804e1d641848347011a0ee4254840903d204d428141ef806e016c07d829883771efc3ee81bb0a1218fa0e5c0631062354c20840dd8e7a072c06e8b4c83d310240e4c3290391068e01381a303cf079c22484310f7d079e3e784391575075e1ec81cf00fe02341ef41cf9062102c206832901d207a45ba41a3858e009c2308ca881eb068c07a8e12816f3414639852319fd020e05b8082834f106c64c40b788a203ca041c2cb0b0202dc04140e596a6328c1ac8c96816f0424015802705960b0c41781091a560d342bd854705260a540f08409033e075a041c0270eb2235c0138109059603941818d2b016e0d340cb81690106351c13d85690561039608482cb0586009c41781b7069a020e0418788818b152c18d409799ce0a52041c96f02162ffc1a08a1a80d7020c035842701e610aa035c2c700d6117c07280c5012e030613d856b0181025e4178c03034e025c548810b132d069e0d387b4812f073c0858096839f207c0e789ae812f21740e78ac480d701ac04b41d78dea301c283850915921f5c08589b0834f069c3bf406b859604246b2802b17ea07bc0f3806b195e075c2838abe83df00ac54d8cae80d70f94360806a83cf069c24941d7904e) (ReplayFast.packedGroup 6 0xbe015800305e200ba03fc12f0fb101ae05981f0803f19344b1801f039d00de4b082eb137900662318019199500be4b88104803f035426e4015803e13e40138015005e01fc0f181db031205d4041806b182615ec2a382950382033c01b406b85e20084035408380fe078c0ed8015005e06240ba802705e2008459f806b92e201ac07c86211986361c079878a80ff009c178802f002a007c01081890526292c2a384f909ee15ec4b8806b8666117c21581ba803f0054017818900d6365c0358d65004e007c01780cf01f201fc14981c1006f00dc1788c7e80ff2a1c035c01f005600bc013802105e202aa01bc96312d20c94041401f804e2cfc017802112e2007c14a80f91b9600da01fc2df139d00de17880258856117c665401f802a00bc0c48b3f005e009c00f8b63011a022c010851d0035007e13f8113167e009c00f8037053e10ac22f8025007e2c6200fc013003e0054017828f006e0d1463881f9185d00de58580a904be00bc59f8bad1a5a00dc013802112e20bc401d402585e21374665401b80d2019c178874112e224b200ac02f004e00540788b62802b005427d8027005e0054035801b004225c401282f1045202741858309061e028403f8cd08143008c1348b0b09c60a4c6e5819b0402079c089811f02c61f62035c57b00d6151c599409d804e0084178862109ee01ac4b88a15110e116404e8cb280d716042bd806b08b5027619289e880ff2abc2cc851119b623b203dc6751afd005600d80150a0201ec03f802705e20284640407f804e00bc00a802112e23594280807b12d225ac5ef88090472166203dc01b005e009c01082f1167e25c403d83090c42221c22c8cca80f72c2c6e581e708c2332a035c5471b950056035807b062a0c24550802f0c42009c0758313004a006c00a812b05e208a465a8cd1125a01fc19285ff01dd005601380150d6a056c067809c80d701ec184802f0c42009c17883d900422cfc443845900d502764b184dd0886043a00ac96312d202742388809002a11ec31740a1901216642838aae813b2f7c66d82df101200542cc809d02be270a035c97100d63312041c963024e1374217818480f7009c178802f0042006c041807b035635945f889711526052203dc02f02e601ea041cb0b1b523724281407b81d2006c01780270c4203146e48293052a07040f180cf010601ec050857d0a8a150c18d40a1884e0282041c4b90c32020a03dc02700422a4c4b882f1018a32dc149807b144628540e08d61144d05ce19980f90d6a140a062c54d018905262318019199903a600d831901d218646b2802f062e0094281812b9b92076c0ad8547032e0722087c96912c625ac19286ad021d03a6185802f0c420f6422c80ac81071164095401b805e009c0418b63003a003400d802101d22cfc38240f19c3e20ea041c08301e20eec59f834c81e300bc04183090c420c4c075802705e200844b8817301e103ae034831116c5020e04184f901d62cfc01540eb804e0bc40d7802f010600840158d2d1a3225c40a4839d033a372c075854d0a8e152c13f8ad708e20ef4426419d804e06720a4c02f0292372c075854d0a96380418d8b62829300bc310845d029106be04184f9005e009c0348b6306e2008c6968d19072e2fb456b4083804e00bc0418d650b0215ec21385471b920a4c14a81c1019e03e4050417388e211dc1de8172830b25a44b1896b024e0f9425584c307f903a65b181b50116148205ac085010e147a041c02705e200bc0418bf1004225c405a80e9035d02d6013802f010602d4010897105e2009c6e5827d00422fc40d7893d0a5a04e410c825f03fa14540c241af8c4206bc65a412b87b203a405640b5805e020c0ad8bf10a05020e017846102562c3427b8333010602d4056412b88c20f6402c8d2d006d028645687750b32028404e412793ee25944e040ef954e165c55140ad8da602b4671835719b102b61ae835319e100be0b084ff005d00ee5af8cc706b232f2017c1611b92151c2bd81610a02058427d81610d6a033c01d81db1b0a009c1788333039e000c0d7802f152600ac674402f9b9209f42a3854d0d6a076c07781190506132c056802f188102b605681d1024d02b60958210805f08b413580ad04562ec4631802f034a07342e185c50b92167c3448d91189e08145ab41d18066086a078c459110e12340788cc8839f25a44b88963039e0c9420086050c0e186c32e856f0a6a12fa0e7c9710882258a077c1e101dd072610d81f3042d06ee65981af835e278c190832514f906be191832514dd047e08f8c7a8293006463d40b398ce31b41198bb6811326dc0858acc807700ec01b8d51010a02cc0b08dc903b615342a38126807700ec01380888077009c178803b029205840ed8c9d035e10ac63d41af800625c20b1ccc118ca13b46664149807605846e485470ed5043e2558ab1097d02ae4b88a93190100ee01381611b92076c35a854d0a8e09f407d8ce70076102c5de8057021e08441bf80ab024e363402c403b82c21ad46e4827f0a9a009c0d7845108120dfc2538163094611cc280803b00060ddc0a441af804e066205ac0b5006d066e2b38460832f00dc6a880b3010a049a0bac301022505860138820821f043c638414986fa277209ac87908e504be0dd87da81e31cac66f80f108fa2b3a01bc03700b6)) (q (ReplayFast.packedGroup 6 0x19543298629016e10642b886531a26196c2ca80fb021e041417182f9017d041617289b9108615c432a810510d9043e00a810d860e15c432a862902aa2442083c87d05ce2002082c629177100660c88015001220b408282e500d6041c1ca80191045041600a89030ec60f0448240b7884e02dc0828df6820f0e5422280ba820b0a1415140bf85ca02fc34f83910d3a0592081c2e510e503ee27d806c81f310343e08b8f081503de16c8dd881e3005414040ef8aca14fa075c0151225037e00a81b2819b15742c440c582a21db2061c65d0c462f3a05fc2e5106902ee1728742816f1d2c21d88588167142449b40ab97ce02aa057cbab10d102ae2238725078a0c8c5dc847f09020e141a1836481530c9c26240a39c3a1aea004c4ff0012028204ec2e5104500c61f78dbd1b3e04d2004c0310012061c452403189fe002404e88070062002204ec009002a064403b4061888e2d0a027c00f01ee2b5a004c04f04de0024051806081130274488406180c20222051c56b1af50226027826f00db00543f1404f8012013c03685e4809f13fc0278061831e0182027c4ff00da005427b804e80c313dc00a85750cb616540308b8680db0b04004404f837e013c68a402982ee01c2004c4ff0012008600a8dae801313fc04480090ab200542b8865b0b2a13dc0108b8705c6376c45888a91146057c6ef402189ee005448980ab1bbd002604480290042108417c855902a2005425e810d09ee02a40048b870ae2195432d85eb0b2a018446e831d06560f6468b81a103ee02bc1718ddb00da228c22380a30716311c31d8c56815f242c48183cb020e2f0406f8c46815313dc0448559002a02a446e8b870ae2196c2ca8061815e0b8c6ed8d4f1162018445140af9222242c4818061121d02ae488890b11b6240a054c015011200a401084f7021a15b41ec888708b233fc6248ca905a6040c5f58b87050e0f2c48540a1802a2e1204ec2e31161023600a8b86811300a40c7802080d70b94407404f8d6e0b9417183030fee0ba427a402989fe13dc014806b002a01dc018c03103221134122403185ce06445464029802a06fc03582f9002a00c446e831d0d32106432a865b0ca617ac2f885951a26017404686eb078e0e2c0d6852906d208f4014804f04920bf417286ff02ca2442018c06b05f200545be865b0b2a18b432a863711020234044809d01420b8c3f587ef00621fc2050c911074a201204ec2e705ca24441d28884811b023438d87fe811b0b9c6bb40898ade196c2ca85f10caa17ac37583c706d214a41c58029049208f417e82e5122230f4442407f85ca211a03bc447075101ce093834112d501ae00a8304807f159401f40578a961ce201fc64f153100be3248bce802b00bc16786e9002900be0178027007e0052005cc971916002c1c0403f973a00fa017c027005e2e74001403591a22f22017c02f006a02ca026c45d1c0900be026802f0ada36b201ac02f0069013605980270cb100d659e8160805f009c15d8002803315643774015803200541678027000613ec01f4025941a38ac4e24019804e006400a82cf09fe000c01f401f84ae096a00dc04d09ce046c2784019802a0b3c013802f0032005416682cf004e006c107820d040e007c0108025052e06342a3854b00b6004c30a40259aa200d409880f900b634b41348ab90c9610ac22f839f016e2a145898aa4803f009c00a82cd00360834103801f052e324468c8d2d0329007e693801b802a0b3c013801b003e00940ed80731c020a5c17885470a9600844b88adb00d6015c585884d076200ea035c01300ea2ce430a4025803e006c00a82cd059e009c0398e01004a2c3c01082f112e2022403b81d503c208240ff828b0a0606c470083290ef2050c08a80cd0076132c26a83b31c1201aa03bc2971a52140a012c01b004e0054167802112e20bc4166802480e7006c00a82cd059e009c07c845f0856008417889711995007e00d8027004202fc00a82cd059e0bc44b880248037005400d8077015e007c03f81db00e501fe36f8399040602ec135893d022d01ce12b823f0429007e00d801f003201cc03f84a7081902261cc850280ff01dc00d80b3003e364c00a82cf015e0e341df8027059a0a442048d67015607dc10181f9175a0bc44b88a21014201fa03bc01b0032007c13180738a8a15241f88d21168a0ec4271401b804e00541668019003e01dc0ed801b01120a5c2a3854b018a2c2c4268d2d00e5022607d840900b20c2428083368037007c03b81db172e03ec00a828d059a359c5ca80b3059e009c021817b080a0ecc17889710186135426c801b0ee21544044892d1441022610e8501008e0274044808d14e6042c054898280ef02cc00a82cd059e009c03b82f112e2031401d4077802a007c0bd81cb172e007c00a817b0396010c14680fb080a136403b821481d32e2408d8b06818b0c241bf83468167009c001401f804e005416782cd05e2007c01240ab842a09d413440a985c2207a044c09d011a022425089b302162b2a046c7d9011a123c3ea409d959e02743ee40a18452058c1c18266813b042c4dd408d8fb21f6c28487dc8033005416782cd0032023404e406b925a01aa04ec027002a0b340cc4019802a0b3c01382cd05e206640108971003102362308b0c807f00fc45a408b9876319a041c1690d99) (q (ReplayFast.packedGroup 6 0x161c17d87e70a4a126405284970186022428080b2814b1e5434080a4828b005427f80c2821f0054061410d8796055207bc6070a8103c60b381be81af02e40d3409b89c203c2027c04f181d011e255850d0cd619b433786290c4a0bd2018c4a7018d00a6018801501ae00a46e682d501362a72014c0290063282c07b80151216057c0ef8dda80531a0c0868015121603dc50489671832011c2b38109021e13fc27e89c50f0222ac4eb83d904ca0f1c4f68031021600a45fd8209040635ca086c4f701ef005407b890b05c6140445540f7802a242c07b8a0b021a03dc3418a0a81ef280c4eb8323141a154c38a8a06808f03dc4f68a0512ce0d0402340f781ee1e0209ac6930c5219043138d130a1a122c321863109d60bb4293410d821a0b546e6809b0062116a086c9c5002a01be16e890a80631e04037803081af242c16e89c4805327b43c0896700522834012859313f1026e4f6845513c2009c48582d705861ccc4b38a050136180428d891d140613f44eb409b93da27841f285630962281a018c119013605b404d848d12ce27b408581191b722ff4012817d006235f408684db0772055c6008bff1b82361c1ac8b26813727b44b3810b02320e8c50689ed013627e42438d5d1809026e01480711b622ff460283b3004a160c09a83b7060609540cd406f98321e044b389ed02161bdc17486611a86178c6ca82e513c220ac0bc8c05141a19140db848713f20fbc038814502ae05c404d8253177e2fdc12e8bf902b2035c626806f172501ae3a7806b0d4506fe0ac82508377142408941a58e1e2a62061c76305c61d4a052c5530ade194c68984830caa18dc3148df7035a01e43f38b730dce0f440d28485014902ce2ba86531a26196c2ca86550c6e18a417c84ad1bf637dc6d081c11a8e1d8c17181bb0166030c3e841bb8d0a05943d441b58a2224420d9c10915e500ee1788127007506c600a88f4835f1c5448841ad8a121f920d5c16b1c15069e25283ae834711941bc41a188ca12420cec37b0031056e160815a8337062c000419789ca13a41dd833e832b159c22f4143886a050a0c9c55d0a121cfa09accad034e3022090c1210a15044e24086470485011e0858119026a021c5d4834b1bce008c0898046826b04646ae8c1a81d303a401ac13500690636232848c830b0ba4383400983be002209ccdcd027200b20c1c183021f0b6408741838a8a171c0cc83f307de2b5a0c0c673082105de3b48bb3176905d65a58b5108ce2cc20b9c41d068d058e33a80b50b36147a090c415082d047633a863481932f6c4298121023a2ca2063c6751b0102160428d8e810f0d341a580870755023e0d8824e80170b0401c82c302c605cc27b815b0016117c215818f0202023c36a85bb038618e417480c880170b040b1803902e6056c0af81e5031e131c62580c70015058e01c84ff02c503266d187e2811f1eac5e94039819200e40fd817305820bfc0c98b9a807303240b982c103260bfc5cd817303260b0c160808f1a4e016c01c8013069605d4209842b195105d61608111894e0e02047c1f5019205cc17f818f05860b040888ca90856086c0bb81dd0a02023a088c0c905560aa40b982c1094e338407240c982e60b040c180c902e6060c0c982c102ea016c0078111055905d60b981830582368c6b7826d04e205d41e9850282ef32a4215821b03d635d450e40c98ad607ec064869082eb2d4c6518359192e2ea40d141738586060423082c119510026280800882d3168c48a41638d06046a0b0cd3f07cd057e27e800882b712dc3ef81fb19e60eec0ad826d0a39056e0fd84b70fbe33cc1dd8de506050556240849b1b9e18c20a4c50d1a6d050e2f6846c826b2e2c468823b179903f63fa80d30ebd031e07e834a8053031c014810c825f0c94494412b864617cc5f340e189f2038208fc91505ca20ca08dc91505c622d2087c4550afd04361f7813480eb16b4488404f80ea013a047cc0f01f1019e033877c8113000c030c01500c2140417c8089011e377c086810e822b14246ef408f89f2018608a808f00c2023c4ef811b011e28942ba865d0c462f3c08a808f141902fe0f68616811f047c047811b13b60bcc32a811f0cba188c32d85f1017d047e08a89d7023604545048a0705e6196c2ca86550c6e154c2ea411b89f6377c08a82f30cba188c32d85f10caa17ac314811b05c622c45dc88a28237242c08bc0ab120504560c7806b80da1404035408f888e0f2c04782f2821f0bcc32a86291bee12b432d85950c6e22cc43b85090ec217640e2894d0a49043617986550c520b8c48884ad1bee244c2a98509045d01ae00a810d013a01ac172801903820c1c087406b8032070408a806b0ab2043a08ac7f90ab200640e0810f8ae2041632a86290646131200cc01500320c12019c32707fd006600480fb003200cc0364019802a006408283a9089602ee05d8762820b00542ba85190caa12b43148d57013a240a07dc015105900ce169826f0436084c0198b6a817f17ac31480aa816f1e9419087ac8033064400c80b70032351c3f140b7858209bc6d18193043609bc019805b048200446c540af84e2182a00cc191002a03ec17c800900320f844a88aed045a15c432d86530b2a344c05b82e50e8e1aac354885710ca10ec0b280ae816f005448640198032043c17284190ae2) (ReplayFast.packedGroup 6 0x16541168019031e2dbc4ec89db0dda01444ef40a5801a017432a8629038237dc4ec409f813e00344e9409f80ba196c2ca8079002a279c04f85a1031e27844f588db13c9027e00a83a080f313ec005400d8a02002e00588b1002a35b4005c00b013e003445b400b8142018402e86550c5237dc0e08d4700f20b04005809f001a1f8c0c380a50eb9027e03c80a100ba19543148df7038213e40c7801880f3027c459809f1162027c02e865b0b2a01e42928509116d029e238800880f3028404f805d0caa18dc31482f9116e22c46fb80790ba21d8204fc2e3013e029c00a81151221029e17180ea813f0b8c07580a1002a017432d85950a4e1494053865505c618dc31482f91222173403e407180e20022046c29b006e277a040cc89190a119c613406b8a020cca015c0c5104a03643fd4021928e034c42e4003810200ac27f8003030e027c00a8003011a00844888763089a377c2ba865b0b2a01ac00a88c7031e05c2010c08d002a027c01085590ae20b8c32d85951bbe228c07188b0811b01ac046409f89fa00aa047cddf1bba2e1c3a88db4810300ac00a84ff0fc501ae27b802b811200aa023c71701bd00ae0af8061008e36940154047804e01ac0408061030e1a54023802909f6023c1e58a12811f154c69a848113dd02060c780fa808f018450b402b804e018448640098012027c4e140098156023c08c8009008e35740158027015e2684555810b01020f1c08b8ad48103023c023802b06f6002401382d5022e0202057ca01008e1234047802b06f6009c00483c5015e032c24082d5022e0f6465040cb8012011c015837b155a13dc1ec82d5194502be01583c51402023c0048027064602bc084811713e2190c55940af805600245008047091a02ac240812b015e04244d140af8156023c08c80091aba1cda047c17d030e1ee401580470f860dec0048dcd084e04243e3812b0f8a032c500402b8056011e0c7817c805700ac0048dcd02fa061c22d402b8012275427e810905aa13e428089fb015e00ac50080271212023c4fe80470c61023e500817d015600240768d5d0bea169c28386fd1812071c04740f787ca03dc11040cb89ee1f0c3dc87cb0f460f240dd87c881571a0c004409f85ba032a047c8990eb6042c4694009802a2424343800913f605f40c789ff0012005404f808f0311027e4ff805d0cba188c32d85f10caa17ac3148a010a0200a405589d4801327fc0048015013d062643f800d129505f600a882905ca24220bcca2714461424510417181fa242a0b2c1870071057e00a8d4882a3005448182dd137905263688d30828b33f46818467186903ee03080fa826b00546f7412f964a2c6c2c18b20822f0b54005410f8a9a09dc144841080a301440b240fd87962f8a068c323025d032e00a8908815f00543e6409f9212023e17188a881030f646004039802a00e203bc0510269017603b857480a3005402e404d802a1682006c015009a0144047800d00c208b415c8ddd01020bcc32e86230cb617c432a85eb0c520b8c08b408f845a01b2040c0151b66003403082e300a20ae427c80eb0dce2442028c22d002a01441718ddd0e4633b44834051802a01361168dde801b00541cd400b8232002c006804d1c2a02ba026c00b04e204644e38080801b002c13882191c4207e4040400b89f609c4026821b005a08640fa800b001a13dc0f5400b809a00b408c800a809b046470a81191aa213ec028808f04e20be427b8213009a04646358baf18c211e404f85d70b4a30fc06588e50496356c445837b02a2034c1918bd701a2322a065cc3f0496356c0a8819c811f09c408c86830e6613ec0168da7011e032c0858c068197046402888a71aa211e2047cd51010e0144065808f08f2225a065cd5108f22272047c341192d0146028808e80d70184416404d840201346a38b370015013607e8d27040e00541008dcd01962374209804d031e01aa026c4131b9a0132083c1ab060501ae0358bd681fb03f40088ad281fb0814103822280b303f4445403397de14ec019404380b22ea402140f187320f6202dcd2701622e9402d40c38482095c10a40bb841214ca03bc07710de064405d807710de000c15e84370312267a05dc4370176110442480c3004e0e5449a40c385c22f8205dc077031221ba059c10705c62bea03bc01510de02cc0c380768167005415982dd148100fe0d481a508d200fa03ecdf71221014e2fc8ae4809303c40ac837e800f001c3c280490ef601f427c878880931e143c680490a221e1a024c04900520f1402480290f1a014c21381130efd01f602480290f1a01f43c680490052156c1e5814880fb12043bf4053802a2bcc6e680048093030c00a818f0175001e00a81b3000b02cc3298d130cb616542f8810f0f121dfc3c5878d0aa619f433c84370f0e1f9c6e280e30786064c0d68b7309120f3c123800700fa16742fb8145074e014c1b68367000a01220a2c67d0166196c2ca810f0f121e1c1e1878d0ca6344c3c585531b8a1dfc21b8b73048e1f9c2448679035a0f3c2d785d30a12195431b84ef09e612d4118821e821f13dc3c187870166195431484f917721dea061c01515e502ce3c682f30f15029605284fb021d02960a2801505e6196c2ca878911b6030c05285010f4902960a28789002a0bcc32d85950ca6344c3b085530a12)))) (q (q (ReplayFast.packedGroup 6 0x254538850101350256027807f006601b46e68427012a2b7404d81851ba10256027807f1b9a109c086808480ff013c6e68033084e01fc05580c1019602dc190832514fe140404a40cb80662af40168ac6816f34c405b8604818300cc0368ae9005a2bd205bc5f10c361a4c68383cb15c502ae029805f020600e2047c04f0072373421383cb15fa023a03fc4ff00a600cc02f803900fe0c841728861011e21ca04dc05f0d7200e204ac0390dc601fe02f803909fa01fa049c04f00a6009c036805f1b9a109c4288855109e0434424408f80be00541e580b3009e01b402f80391b9a109c04d8720810b017c01983a30071000e001805f0072009c4f080db105502062ad855d13e1017e027818f030e009c22d8dcc80b70b0c0274039809e005401380391ba6242c029805b126a2514016894309fe1cc40c3880080b7013c00a80391ba6242c02f805301fa04240138dcd084e020402d8929013624ba029c053009d016e02780150072374c48580810212009c6e6842700b624ec4aa856106823504240895a80b7013c01c8dd3002a242c1e28081010a013c08480150072374c485802700b624fa042c04f002a00e46e9890b010204240138dcd084e12040aa849b018224e2040c04f0212005401c8dd31216009c02f8dcd084e020427b80fd1222021419089391276055449f4085809e0054485805f1b9a109c49881bb1265020602f8015004e034445e405f8072061c02f406d8212013a02fc50100d9016e0278dcd084e00544a4895b12ae0f2c04d40538d0602aa01cc04f003b009c00e8dcc805b013c1e58dcd084e0c946df861f093d007600e845a804f013c16a804f1b9a00e406a8ba9081200b422a8b03004e13ec029850109fe05bc6d18d2b1b0e05b40b5805f01a6052c0474053809e373422a802d1606054a013c02d004e1f8a01cc04f0cce151416a8109005a373422a8b031a560d3404285cf04e2334c06e82b51a56147c0b68e0f00e2173c669834d1abe081402d801306e60204266803914360f2c0294085809e373422a802d16060ad408482d50586041c12c407987660d1c02c8023019500b602782d5005901660028bcb06be0162016c04f00f200b42bd8545082237345818d27012a06340494079809e0b0c581807909f214c40428ab5173101e602787331b9a379c016857b0a8a104463a8b0307b2334c1c784db01a6055c03c4081991a32941a88c9880f301e4040409381ba0ecc0ab8093016d00b602782d50059039e07f877900aa06e430a402d809e2c0c6e682c30e6611540c58017005a03c4071cba901c90356399804e80fb01f462287d080fb121c03e40a1814203545ac8361197103561a9835516b502866598b5706b632c204fc4dd12c619345ef80d5006902760ab819880f305d41aa807880fb11fc3dd405d8b02013e04f8033013a013c014807d00ba0f2c05040958016055c0c58071015e02541da40a18142041204ec0150139034e00580a6812b02546a540cf885e058447340c19a8a34c204dcd310bde341a028c41100a2039c585809b192102de20281570072029a04bc35901822f42049c08106be05d2047c03902ea0d6403ccc951852119c647406781c62d4a030c0af1246002202ccc331a02119c67d4039821e326a019c191003b063c00e8015012500ae5e18b1706b22f1a010ce03016d00760c78b0305aa0054001810117ad000e0c780150006064400cc02b000d000e0c8818f00062c0c00e40059702025c59a4003804e00e45818191000a063c069800305c60162001c18f03222c0c04780cf000a008401980030a0201e2001cb03003211ac1e3800b09fe1044001831d0c65007600280270072034c00e40399606018200ec0271606007458184fb00cd00ce01c80d30065019e1718066821f32842338c2a820b10c408940fb809619b2076c015147503ae005840c81c70d6465140df88be06542bd40cd88ca053a065c465029900262398008818b11d400440af88ee0022055c2d3021204e2054c1330822116422d813d0af5027627d809c813f005404f40a585d60332001c0031429028600181788043000c01040598006016204fc00302d10276001811a8127000c08f408f80062562044c003089d01f600189f480f3000c422406780061fd2030c003122901760018a26809f000c511403980062572019c00310e90076001880a8033000c510400d828e0022005c3ef0011000e00584ff00060282005c00d0007002c00180190269000e001801d00ba196c2ca801909ee056c00a808e803b063c03680198006006427f80150016061c416401989fe002c37d8038801b057c005c00d001612f401980190112013c02e86550c52005400e8bb90d3500ce00e81c1020a017200ec033001a002c25e807900c2017432a86290bba027415c801d009e07042628df7012601f418e87190ad6043c028404f84de019c0b2401d803a027403c805d0caa18a4019800d00160fc41f783f304de027c033804e813f07040e98df70e31007603c8061013a12f400e8164813b003404e8015001a240a028c1810a9d00ce044805d0caa18a4301809f00a200cc61c80a90782033c14380071b86241a028c05100f300340a84051813e017432a86030c520144019832717de02a40678535050e35640d7405180f2003400580a505f201743298d130cb6) (ReplayFast.packedGroup 6 0x14c0ab815900360e7c65a8503004205dc29980bb040601143b8800d0116016a00dc39f027a006c01b40118012007c005803102fe045c09d84a70946042409580231aa2081c107820d033e0e7c008800f002608a430a8549014e03345e58009004e00e400a8133004205dc168805a803f00240058027007200c408b84a7021204ac011813b076605c40bd801f1aa2083c106804f0266331c1a88cbc809f00e411b81391969011e0328069166e014a018c00b021204ac011806b02e9002e00481170276002c08e845b0236009c0118d7d0062361c3fe816f0cc6100c053803b02f2011c0b380cc808f019c68040318012045c09d845b0236009c00a8109009205cc0bd8d270162013c054400b89f2002408b813b0062116c08d8169021214746be804700c6012402b800b00a10126004813b0092354402c817a80af00240138015073e028c0d140478012045c09d811b1afa05a428e80270062116c6ae8023021210246c3866308060cbc0b28501073a213401d8047037a039c0a98057001a05040bc800702862e0c0748ad111bd016e44988cd1196232407180ce807f03ac02d8070806701b4004c03300120174094803e80cf00141ac805f99d633dc2338c3080b30ecc331805380b2031201fcd5d00130024011c01509fe057a004c01501aa00fc0048053004604144f8815b13de0b7416f832503621b3c03b4023804600fc029800901aa020400a805f00de017c02e84270902019c08683411a82107c192860d135a19c4397406780ba109c0338af113520f2c052406780ba109c00a8325153e0b740be405f80ba109c033805f016e03041928a9e80bf1204086834100be040a033c10700fa03fa029c00901aa00fc02e80810046109c029810500ce021408380ff013612ac1928b10810b1204042832501820d0420f860d0ce2052c6b5408589023504171834109f602aa033c05d084e005448580db01a212041a0805f864a3502029c00901aa00fc0408023002a014c19282dd1216241c02e8427002a12046a082df068213ec4424053802a2a0400480d5007e01740408023084e005416e890b129e250c1a084810e5e35c420f4009803a035402e802300fe046c1a6805300ce0024651805f1b0e04f40c1405f80ba01fc03380230012035408d834d01c9002601180530236017402f8169017202cc00085450011019e02e807f007e035401180150236014c1a6808500ce1a2c69380dc80cf328c02e807f02360d3402f8169012e019c0b180871b0e06145cf40878cf603cc2c18b5480cf01741a6807f016631bc2a2827308220c7400b80670301021602e807f0046047427c80c6807f00fc16e808501aa008c02e8427002a254c47f80870ec601fc49f894907ca0c9435f8910810f00544a481190682042c5ff811b0699021601f80d501d900fe08280d500ba109c00a803f012a023c065809301e209e4255807f003a0c9432f407d80ba109c1928148807f025406a8023002a042c04780850196024c13c84ab007e03dc00e800b068202345ff4023802a017403d8023022a040400c8bd6804701740438023094e01f2011c08700ba129c651817f0946037c05980910a8a0ecc1a5808d0046033402c408780ba361c02e811501be021c08840df80ba01ec08a80de830b0d4464b418398ee0d4463c40e390f60364464407d80ba01ec08a80df01c50026004813d00fa31f205bc0b70796041a0c0cc83002e2d220bec90b07962552029c64500a502361d98669014d01360268916806f023401b898c82f311f42438a0c82eb00540af4171821212ea099c133064a052a0b6c3b9013f0d3c1a483f10815000e001809e811b000c0464073800601ca08ec003023905ae0018d8282d3000c62f4031800600c2024c003009100ee001803a809f013c0018182818f000c06341638006058a0b2c003107500960018024824f000c0934037800600da0b0c0031a11057e0018b8482b7000c67a415580060dfa0a9c0031a450546441804e829f000c363414d8d06013a0a5c00312d1051e001896a827b000c26e413980062f7a09ac00313a104ce00189628257171c027411f800636da08dc0030ce9045e6c4804e822b115c02741138af2013a087c577009d04262b3804e820f000c529410580062702081c00314bd03fe0018a5081fb000c0cc40f180061e7a06dc00312410346001891e8197000c49340c18006296a05bc00314c902ce2bd804e8157000c460409d8006230a04dc00312f1025600189848127000c530408f8006299a042c00314b101fe22a804e80f7114402740798006257a036c2d9009d017e001807a80b7000c04e405380063672026c0031722240201cc00305e100ce374804e805f2ea4177402d8cc60ecc1a380130626067c03c80a6804f0b14027401d809a000e027801d004e00cc01c800313c20b940494003805a017c00a800309fe02ca016c04f005a000c27f807f00da00e46e68427010a0f2c08681bb05c623a2016c00309fe017c02984b28007014c02f8039005a1a9c027802d00fe014c02f80391b9a109c1f280030902127430f86031a6210a419288668007013c02d803300da00e46e6842700062b7c4d38ae707f63844300402d8066017c01c802f012a00b41d1402f810a013c03f806d13e2143404d8dcd084e023c016802f0a0229c204dc321064a)) (q (ReplayFast.packedGroup 5 0x4e0008013029a23ca009c9110aba004c6e2814d11f9004e217866b0c0614040a688f10d4213fc47b4009800200240a680151222013409a8b23002623f447988f50e763712009c001003a00540a680091222013409a8b23002610bc0858dfd0c02344c2f086090b0e0a840778505017e16b2009c0150012241a007c14d009900362658011068230946f68c1a80130b74004814d00f1002e0a68dae8013000416e801d001204140858d950b7a048a004c00108860072002c0d9003900060a68039000a125c00180010066046c0b48d7d069a0024667848108fe01c406981670bb6047c01d40018006001409381470ac20024008800100fe002c07584310c39000600181470012004400281270902158424b8015023605a409e8d7d086a187401f807101a6003400083b301462cb403980b519f1002600a8134800b000c004802500f600bc08981510a8a001420540098072005c00c800307ee01ec041802f002602e4252800901d6104c20681a1003e008400780c9003500866608cc908ce30b200fc16719ad006e044860f0b6e006c1ad8cbb181602f45ec401b96ba2ca405e8b1a8013000c0178005001100664f68017802e00a401c801880130024050401980f6000c252808302420eb404f40178052004e03d8003095205b40a880050159003e0078016802300540da82dd05c60a0c288850d02c213ec04e400982620022007c137001100360878008801704b4004400580820054006800b065a0cac69384070006018402180d703420012006c009025a055c347400b8006349c02183990012349c00a8407025a1c7407c8157015e002c06b8005828a00141ad805e8017349c02180038012009c08b813b0016053c07e8d5502d60424095802300060ccc3328ad91b0e0554251802d02e2357400780e1109a003401e8054801b0054006806b1ae9003e0048109022e04ec00580fd0256008c001833302d60554251802d029e080c13484f90a3900360048027002a038428e80c30202089400c803517d200ac36b812f06b22f92001c0090212045c09d800b01fa05ac0aa84a3005a05c400a812b0202053c01384cb009205ec103820f041a1944134851d045613ec001801a8017002408b813b0212002c006850109f600446a88d27040e083c106819f0482004c0cb8549001e0ecc1ba8268801f002409d8d5102ba067c00784a302fe0334053401b98a22edc62180f518d9004600481170276002c25184a70062009c6ae817b0766014c0ab81590072006c65a8cc706be2d7a006c009022e04ec084800b0946129c0188047004e35740958015004600e400f801102f605cc1dd8099044e) (q (ReplayFast.packedGroup 2 0xc00689571292042c1a08c11027e306a006c00b0006004403a80010abe000c2c3866b0cda180c2df800d127227c4085804b1a620d54092400d8abe046414d8d5d001a041416f887d0a0218fc1e3892a801b042c006401192b625544a280110682042c07d8df28017002c00b8013029a23d200bc14d11fd) (ReplayFast.packedGroup 1 0x1502be13ec0198007002a000400180050011000e00780030002110c21c893480070464005829b1aba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18832 : (runProg 6 (evenMask 217) (s18832,get4 s18832 0) p18832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h36 h52 h64 h80 h84 h93 h100 h107 h116 h117 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have good : Claims4 f s18832 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4943 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z999 84),(R (R (R Z5565 u29 29) u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7252 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3707⟩,⟨⟨(R u71 Z319 71),Z5201,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1282 u93 93),(R Z5743 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2407,(R Z7740 u28 28),Z2407,Z2407⟩,Z3997⟩,⟨⟨Z489,(R (R Z5327 u29 29) u93 93),Z489,Z489⟩,⟨(R u80 Z1649 80),(R Z5869 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 (R u118 Z2818 118) 126),(R (R Z7846 u52 52) u116 116),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩,⟨⟨(R u80 Z790 80),Z5440,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1931,(R (R Z6881 u52 52) u116 116),Z1931,Z1931⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z4819 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4966 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1046,Z1046⟩,⟨Z2212,(R (R Z7288 u52 52) u116 116),Z2212,Z2212⟩,Z3760⟩,⟨⟨(R u7 Z338 7),(R (R Z5222 u29 29) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1362 u28 28),(R Z5783 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2485,(R Z7760 u28 28),Z2485,Z2485⟩,(R (R Z4068 u29 29) u93 93)⟩,⟨⟨Z561,Z5347,Z561,Z561⟩,⟨(R u36 Z1723 36),Z6745,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2877 u117 117) u127 127),Z4570⟩,⟨⟨Z811,Z5481,Z811,Z811⟩,⟨(R u7 Z1981 7),(R (R Z6980 u52 52) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3357,Z4849⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5008 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R Z5618 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2256 36),Z7531,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3827⟩,⟨⟨(R u65 Z415 65),Z5242,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1425 84),(R (R Z5803 u107 107) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7783,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4231⟩,⟨⟨Z599,(R Z5383 u107 107),Z599,Z599⟩,⟨(R u36 Z1773 36),(R (R Z6827 u52 52) u116 116),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4716 u117 117)⟩,⟨⟨Z864,(R (R (R Z5512 u29 29) u93 93) u107 107),Z864,Z864⟩,⟨(R u36 Z2035 36),Z7044,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3437,(R (R Z4875 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5041 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5642 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R (R Z7650 u28 28) u52 52) u116 116),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3866⟩,⟨⟨Z469,Z5298,Z469,Z469⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5841,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2659,Z7809,Z2659,Z2659⟩,Z4329⟩,⟨⟨(R u7 Z722 7),(R (R Z5420 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1833 36),Z6856,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u57 Z3032 57),(R Z4783 u127 127)⟩,⟨⟨(R u84 Z904 84),(R (R Z5544 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z2082 u100 100),(R (R Z7150 u52 52) u116 116),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3572,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4949,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1007 84),(R (R Z5569 u29 29) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2177,(R Z7256 u28 28),Z2177,Z2177⟩,Z3716⟩,⟨⟨(R u71 Z324 71),Z5205,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5755 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2420,(R Z7745 u28 28),Z2420,Z2420⟩,Z4010⟩,⟨⟨Z499,(R (R Z5332 u29 29) u93 93),Z499,Z499⟩,⟨(R u65 Z1689 65),Z6719,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2827,Z4425⟩,⟨⟨(R u80 Z797 80),Z5459,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6896,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4823 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4971 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5598,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2243,(R Z7355 u28 28),Z2243,Z2243⟩,Z3776⟩,⟨⟨(R u71 Z361 71),(R (R Z5227 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1378,(R Z5788 u127 127),Z1378,Z1378⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R (R Z7764 u28 28) u52 52) u116 116),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z4097⟩,⟨⟨(R u80 Z579 80),Z5363,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1743,Z6755,Z1743,Z1743⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4602 u107 107)⟩,⟨⟨(R u1 Z823 1),Z5494,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),(R Z6994 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3378,(R Z4858 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5012 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5622 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2260 36),(R (R Z7562 u52 52) u116 116),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3831⟩,⟨⟨(R u65 Z427 65),Z5258,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1432,(R (R Z5810 u107 107) u127 127),Z1432,Z1432⟩,⟨(R (R Z2610 u116 116) u122 122),Z7791,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R (R Z4260 u29 29) u93 93)⟩,⟨⟨(R Z646 u93 93),(R (R Z5389 u107 107) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1814 u100 100),(R Z6841 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2961 121),Z4746⟩,⟨⟨Z883,(R (R Z5516 u29 29) u93 93),Z883,Z883⟩,⟨Z2044,Z7083,Z2044,Z2044⟩,Z3498,(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5046 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z5649 u117 117) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2313,(R Z7690 u28 28),Z2313,Z2313⟩,Z3881⟩,⟨⟨Z476,(R Z5303 u117 117),Z476,Z476⟩,⟨Z1553,(R Z5846 u127 127),Z1553,Z1553⟩,⟨(R Z2663 u116 116),(R (R Z7817 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4342⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z5425 u29 29) u93 93),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z6861 u52 52) u116 116),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R u121 Z3048 121),Z4794⟩,⟨⟨Z910,(R (R Z5549 u29 29) u93 93),Z910,Z910⟩,⟨(R u57 Z2095 57),(R (R Z7165 u52 52) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3613,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4953,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z7263 u52 52) u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3735⟩,⟨⟨(R u71 Z328 71),Z5209,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1328,(R Z5759 u107 107),Z1328,Z1328⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7749 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z4030⟩,⟨⟨(R Z541 u107 107),(R (R (R Z5336 u29 29) u93 93) u117 117),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u65 Z1698 65),Z6726,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2836,(R Z4453 u117 117)⟩,⟨⟨(R u80 Z803 80),Z5467,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1954,Z6906,Z1954,Z1954⟩,Z3326,Z4828⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4976 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1078 30),Z5603,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u36 Z2247 36),(R (R Z7381 u52 52) u116 116),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3787⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1390,(R (R Z5792 u107 107) u117 117),Z1390,Z1390⟩,⟨(R u57 Z2518 57),Z7769,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4197 u29 29) u93 93)⟩,⟨⟨Z586,Z5370,Z586,Z586⟩,⟨Z1758,(R Z6769 u28 28),Z1758,Z1758⟩,(R u118 Z2920 118),Z4624⟩,⟨⟨(R u65 Z843 65),(R Z5502 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2013 71),Z7001,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3390,(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5018,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),Z5632,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2280,(R (R Z7603 u52 52) u116 116),Z2280,Z2280⟩,Z3854⟩,⟨⟨Z443,Z5270,Z443,Z443⟩,⟨Z1436,Z5818,Z1436,Z1436⟩,⟨(R Z2635 u52 52),(R (R Z7796 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4286⟩,⟨⟨Z652,Z5405,Z652,Z652⟩,⟨(R u36 Z1819 36),(R Z6845 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z3018,(R Z4750 u127 127)⟩,⟨⟨Z889,(R (R (R Z5520 u29 29) u93 93) u127 127),Z889,Z889⟩,⟨Z2050,(R Z7130 u28 28),Z2050,Z2050⟩,Z3519,(R Z4888 u127 127)⟩⟩,⟨⟨⟨Z269,Z5054,Z269,Z269⟩,⟨(R u84 Z1226 84),(R Z5719 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7716 u52 52) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3885⟩,⟨⟨Z481,Z5316,Z481,Z481⟩,⟨(R (R Z1601 u93 93) u127 127),Z5854,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7825 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4384 u29 29) u93 93)⟩,⟨⟨(R u71 Z745 71),(R (R Z5429 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1902,(R (R Z6867 u52 52) u116 116),Z1902,Z1902⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4799 u29 29) u93 93)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5554 u29 29) u93 93) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2117 121),Z7203,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3656,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4960,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5577 u29 29) u93 93) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2198,Z7274,Z2198,Z2198⟩,Z3756⟩,⟨⟨(R u71 Z332 71),Z5214,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5779 u117 117),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2459,(R Z7753 u28 28),Z2459,Z2459⟩,(R Z4046 u127 127)⟩,⟨⟨Z546,Z5341,Z546,Z546⟩,⟨(R u65 Z1704 65),(R Z6738 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2872 u117 117) u127 127),(R Z4540 u117 117)⟩,⟨⟨(R u80 Z807 80),(R Z5475 u107 107),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u118 Z1962 118),Z6912,(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3339,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4985,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1087 30),(R Z5608 u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u36 Z2251 36),(R (R Z7510 u52 52) u116 116),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3805⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5236,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1421,(R Z5797 u107 107),Z1421,Z1421⟩,⟨(R u121 Z2547 121),Z7778,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4211⟩,⟨⟨(R u80 Z590 80),Z5377,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R Z1762 u100 100),Z6795,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z2941 57),(R Z4672 u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z5507 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2021 71),Z7011,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3428,(R Z4868 u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5025 u107 107) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1169 71),(R Z5637 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z7630 u52 52) u116 116),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3861⟩,⟨⟨Z456,(R Z5283 u107 107),Z456,Z456⟩,⟨(R u84 Z1440 84),(R (R Z5834 u117 117) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2655,(R (R Z7801 u52 52) u116 116),Z2655,Z2655⟩,Z4303⟩,⟨⟨(R u80 Z680 80),Z5415,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u36 Z1825 36),Z6849,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z3022 57),(R Z4775 u107 107)⟩,⟨⟨Z899,(R (R (R Z5538 u29 29) u93 93) u117 117),Z899,Z899⟩,⟨(R Z2077 u100 100),Z7138,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3547,(R Z4899 u117 117)⟩⟩,⟨⟨⟨Z295,Z5195,Z295,Z295⟩,⟨(R u57 Z1239 57),(R Z5739 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2347 u125 125),(R Z7734 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R (R Z3993 u29 29) u93 93)⟩,⟨⟨Z485,Z5322,Z485,Z485⟩,⟨Z1606,(R Z5862 u127 127),Z1606,Z1606⟩,⟨(R u126 (R u118 Z2812 118) 126),Z7831,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R u71 Z751 71),Z5436,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1923 u117 117),Z6874,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4813 u29 29) u93 93)⟩,⟨⟨(R u84 Z950 84),(R (R Z5559 u29 29) u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7238 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3671,Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4946,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1001 84),(R (R Z5566 u29 29) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2164,(R Z7253 u28 28),Z2164,Z2164⟩,Z3708⟩,⟨⟨(R u71 Z320 71),Z5202,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1288,Z5745,Z1288,Z1288⟩,⟨Z2409,(R Z7741 u28 28),Z2409,Z2409⟩,Z3998⟩,⟨⟨Z490,(R (R Z5329 u29 29) u93 93),Z490,Z490⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5871 u117 117) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u118 (R Z2821 u117 117) 118),(R (R Z7849 u52 52) u116 116),(R u118 (R Z2821 u117 117) 118),(R u118 (R Z2821 u117 117) 118)⟩,(R (R Z4414 u29 29) u93 93)⟩,⟨⟨(R u80 Z794 80),Z5441,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1937,Z6882,Z1937,Z1937⟩,Z3231,(R (R Z4820 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4968 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u93 93),(R (R Z5584 u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2213,Z7291,Z2213,Z2213⟩,Z3762⟩,⟨⟨(R u7 Z340 7),(R (R Z5224 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R Z5785 u117 117) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u80 Z2487 80),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z4082⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5348 u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u36 Z1724 36),(R (R Z6746 u52 52) u116 116),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2888,(R Z4594 u107 107)⟩,⟨⟨(R u1 Z814 1),Z5483,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),Z6983,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3372,Z4851⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5009,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),(R Z5619 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2257 36),(R (R Z7537 u52 52) u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3828⟩,⟨⟨(R u65 Z418 65),(R Z5243 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,(R Z5804 u107 107),Z1427,Z1427⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7785 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4239 u117 117)⟩,⟨⟨Z626,(R Z5384 u107 107),Z626,Z626⟩,⟨Z1791,(R (R Z6837 u52 52) u116 116),Z1791,Z1791⟩,(R u121 Z2955 121),(R (R Z4737 u29 29) u93 93)⟩,⟨⟨Z871,(R (R Z5513 u29 29) u93 93),Z871,Z871⟩,⟨(R u36 Z2036 36),Z7046,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3488,Z4876⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5042,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z5643 u117 117),Z1182,Z1182⟩,⟨(R Z2294 u100 100),Z7652,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3868⟩,⟨⟨Z470,(R Z5299 u117 117),Z470,Z470⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5842 u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2660 u116 116),(R (R Z7810 u52 52) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4330⟩,⟨⟨(R u7 Z723 7),(R (R Z5421 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1836 36),Z6857,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u57 Z3033 57),(R (R Z4785 u29 29) u93 93)⟩,⟨⟨(R u84 Z905 84),(R (R Z5545 u29 29) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2083,Z7154,Z2083,Z2083⟩,Z3574,(R (R Z4923 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4950,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1008 84),(R (R Z5570 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7258,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3719⟩,⟨⟨(R u71 Z325 71),Z5206,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1316,(R Z5756 u107 107),Z1316,Z1316⟩,⟨Z2423,(R (R (R Z7746 u28 28) u52 52) u116 116),Z2423,Z2423⟩,(R Z4014 u107 107)⟩,⟨⟨Z503,(R (R Z5333 u29 29) u93 93),Z503,Z503⟩,⟨(R u65 Z1692 65),Z6720,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2828,(R Z4434 u107 107)⟩,⟨⟨(R u80 Z798 80),Z5461,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6899 u52 52) u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3317,(R (R Z4824 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4972 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5599 u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u36 Z2244 36),(R Z7357 u28 28),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3778⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5228 u29 29) u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1385,(R Z5789 u107 107),Z1385,Z1385⟩,⟨(R u57 Z2509 57),(R Z7765 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4099⟩,⟨⟨(R u80 Z583 80),(R Z5364 u107 107),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1746,Z6757,Z1746,Z1746⟩,(R u118 Z2907 118),(R Z4614 u107 107)⟩,⟨⟨(R u1 Z825 1),(R Z5495 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2007 71),(R Z6995 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3382,(R Z4859 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5014,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5623 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,(R Z7590 u28 28),Z2261,Z2261⟩,Z3833⟩,⟨⟨(R u65 Z428 65),(R Z5259 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1433,(R (R Z5812 u107 107) u117 117),Z1433,Z1433⟩,⟨Z2613,(R (R Z7792 u52 52) u116 116),Z2613,Z2613⟩,Z4271⟩,⟨⟨Z647,Z5391,Z647,Z647⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6842 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u121 Z2962 121),(R Z4747 u117 117)⟩,⟨⟨Z884,(R (R (R Z5517 u29 29) u93 93) u117 117),Z884,Z884⟩,⟨(R u36 Z2047 36),Z7084,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3500,Z4880⟩⟩,⟨⟨⟨Z247,Z5048,Z247,Z247⟩,⟨(R u84 Z1209 84),(R Z5708 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3882⟩,⟨⟨Z478,Z5310,Z478,Z478⟩,⟨Z1560,Z5850,Z1560,Z1560⟩,⟨(R Z2664 u116 116),(R (R Z7821 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4350⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5426 u29 29) u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1879,Z6864,Z1879,Z1879⟩,(R u121 Z3059 121),Z4796⟩,⟨⟨Z915,(R (R (R Z5550 u29 29) u93 93) u127 127),Z915,Z915⟩,⟨(R u57 Z2097 57),(R (R Z7168 u52 52) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3620,(R Z4928 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4955,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5574 u29 29) u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7266,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3737⟩,⟨⟨(R u71 Z329 71),Z5211,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5760 u107 107) u127 127),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7750 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4038⟩,⟨⟨(R Z543 u107 107),(R (R Z5337 u29 29) u93 93),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u65 Z1700 65),Z6727,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2838,(R Z4455 u117 117)⟩,⟨⟨(R u80 Z804 80),Z5468,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u118 Z1956 118),(R Z6907 u28 28),(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3333,(R Z4829 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4977 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z5604 u117 117),Z1079,Z1079⟩,⟨Z2248,(R (R Z7390 u52 52) u116 116),Z2248,Z2248⟩,Z3789⟩,⟨⟨(R u71 Z366 71),(R (R Z5232 u29 29) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,(R Z5793 u107 107),Z1391,Z1391⟩,⟨(R u57 Z2524 57),Z7772,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨Z587,(R Z5372 u127 127),Z587,Z587⟩,⟨(R Z1759 u100 100),Z6775,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2929 u116 116) u128 128),(R Z4648 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5504 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2016 71),Z7003,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3412,Z4865⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5019,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),Z5633,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2281,Z7607,Z2281,Z2281⟩,Z3858⟩,⟨⟨Z452,(R Z5277 u107 107),Z452,Z452⟩,⟨(R u84 Z1437 84),(R Z5819 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2637 u52 52),Z7798,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4291⟩,⟨⟨Z657,(R Z5407 u127 127),Z657,Z657⟩,⟨(R u36 Z1820 36),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u57 Z3019 57),(R (R Z4770 u29 29) u93 93)⟩,⟨⟨(R u84 Z891 84),(R (R Z5532 u29 29) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2058,(R Z7133 u28 28),Z2058,Z2058⟩,Z3524,Z4891⟩⟩,⟨⟨⟨Z270,(R Z5055 u127 127),Z270,Z270⟩,⟨(R u84 Z1227 84),(R Z5723 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7728 u52 52) u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3895⟩,⟨⟨Z482,Z5317,Z482,Z482⟩,⟨(R (R Z1602 u93 93) u127 127),Z5855,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7827,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R (R Z4388 u29 29) u93 93) u107 107)⟩,⟨⟨(R u71 Z746 71),Z5432,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1919,Z6869,Z1919,Z1919⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4803⟩,⟨⟨(R Z940 u20 20),(R (R (R (R Z5555 u29 29) u93 93) u107 107) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2119 121),Z7204,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3658,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4962 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5578 u29 29) u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2207,(R (R Z7276 u52 52) u116 116),Z2207,Z2207⟩,Z3757⟩,⟨⟨(R u71 Z333 71),Z5216,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,Z5780,Z1341,Z1341⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7754 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z4058⟩,⟨⟨Z548,(R Z5343 u107 107),Z548,Z548⟩,⟨Z1706,Z6739,Z1706,Z1706⟩,(R (R Z2873 u117 117) u127 127),Z4543⟩,⟨⟨(R u80 Z808 80),(R (R Z5477 u107 107) u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1963,Z6950,Z1963,Z1963⟩,Z3341,Z4835⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4986,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,Z5610,Z1088,Z1088⟩,⟨Z2252,Z7513,Z2252,Z2252⟩,Z3806⟩,⟨⟨(R u71 Z370 71),(R Z5238 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1422 84),(R Z5800 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2548 121),Z7779,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4215⟩,⟨⟨(R u80 Z591 80),Z5379,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R Z1764 u100 100),(R (R Z6804 u52 52) u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z2945 57),Z4683⟩,⟨⟨(R u65 Z853 65),(R Z5508 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2022 71),Z7012,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3430,(R Z4869 u107 107)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5026 u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1171 71),Z5638,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2290 u100 100) u107 107),Z7634,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3862⟩,⟨⟨Z459,(R (R Z5284 u107 107) u127 127),Z459,Z459⟩,⟨Z1443,(R Z5837 u127 127),Z1443,Z1443⟩,⟨Z2656,Z7804,Z2656,Z2656⟩,(R Z4311 u127 127)⟩,⟨⟨(R u80 Z689 80),(R Z5416 u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u36 Z1827 36),Z6852,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u57 Z3029 57),Z4776⟩,⟨⟨(R u84 Z901 84),(R (R Z5539 u29 29) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z2078 u100 100),Z7141,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3550,Z4901⟩⟩,⟨⟨⟨Z296,Z5197,Z296,Z296⟩,⟨(R u121 Z1265 121),Z5740,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2401,(R Z7737 u28 28),Z2401,Z2401⟩,(R (R Z3994 u29 29) u93 93)⟩,⟨⟨Z486,(R Z5323 u117 117),Z486,Z486⟩,⟨(R u30 Z1608 30),(R Z5864 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u126 (R u118 Z2813 118) 126),(R (R Z7835 u52 52) u116 116),(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩,(R (R Z4400 u29 29) u93 93)⟩,⟨⟨(R u80 Z785 80),Z5437,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1924,(R (R Z6876 u52 52) u116 116),Z1924,Z1924⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z4815 u29 29) u93 93)⟩,⟨⟨(R u84 Z952 84),(R (R Z5560 u29 29) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7243,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3672,(R (R Z4938 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4947,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1002 84),(R (R Z5567 u29 29) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2166,(R Z7254 u28 28),Z2166,Z2166⟩,Z3712⟩,⟨⟨(R u71 Z321 71),Z5203,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1293 30),Z5750,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2411,(R Z7742 u28 28),Z2411,Z2411⟩,Z4005⟩,⟨⟨Z492,(R (R Z5330 u29 29) u93 93),Z492,Z492⟩,⟨(R u1 Z1666 1),(R Z5872 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,(R (R Z7851 u52 52) u116 116),Z2825,Z2825⟩,(R (R Z4416 u29 29) u93 93)⟩,⟨⟨(R u80 Z795 80),(R Z5442 u127 127),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6893,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4821 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4969 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5585 u29 29) u93 93) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2214,(R (R Z7292 u52 52) u116 116),Z2214,Z2214⟩,Z3763⟩,⟨⟨(R u7 Z341 7),(R (R Z5225 u29 29) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),Z5786,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u80 Z2489 80),(R Z7762 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,(R Z4086 u107 107)⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z5349,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u36 Z1726 36),Z6747,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4598 u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z5490 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),(R (R Z6990 u52 52) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3373,Z4853⟩⟩,⟨⟨⟨Z87,Z5010,Z87,Z87⟩,⟨(R u7 Z1135 7),(R Z5620 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2258,Z7541,Z2258,Z2258⟩,Z3829⟩,⟨⟨(R u65 Z421 65),Z5244,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1429 84),(R Z5805 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7787,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4243⟩,⟨⟨Z629,(R Z5387 u107 107),Z629,Z629⟩,⟨Z1803,(R Z6839 u28 28),Z1803,Z1803⟩,(R u121 Z2956 121),(R Z4742 u107 107)⟩,⟨⟨Z873,(R (R Z5514 u29 29) u93 93),Z873,Z873⟩,⟨(R u36 Z2041 36),Z7047,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3489,Z4877⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5043 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1197,Z5644,Z1197,Z1197⟩,⟨Z2295,Z7656,Z2295,Z2295⟩,Z3875⟩,⟨⟨Z472,Z5301,Z472,Z472⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5843 u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2661 u116 116),(R (R Z7813 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4331⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5422 u29 29) u93 93) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6858,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R u57 Z3034 57),Z4788⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u57 Z2086 57),(R (R Z7156 u52 52) u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3575,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4951 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1010 84),(R (R (R Z5571 u29 29) u93 93) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7261,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3722⟩,⟨⟨(R u71 Z326 71),(R Z5207 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1317,(R (R Z5757 u107 107) u117 117),Z1317,Z1317⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7747 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,(R Z4016 u107 107)⟩,⟨⟨Z514,(R (R Z5334 u29 29) u93 93),Z514,Z514⟩,⟨(R u65 Z1694 65),Z6723,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2830,Z4448⟩,⟨⟨(R u80 Z799 80),(R Z5463 u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1951,Z6903,Z1951,Z1951⟩,Z3319,(R (R (R Z4825 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4973 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,Z5601,Z1076,Z1076⟩,⟨Z2245,Z7366,Z2245,Z2245⟩,Z3780⟩,⟨⟨(R u71 Z363 71),(R (R Z5229 u29 29) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,(R Z5790 u107 107),Z1388,Z1388⟩,⟨(R u57 Z2512 57),(R Z7767 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4102⟩,⟨⟨(R u80 Z584 80),Z5367,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1755,Z6761,Z1755,Z1755⟩,(R u118 Z2908 118),(R Z4616 u107 107)⟩,⟨⟨(R u1 Z827 1),Z5496,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2010 71),(R Z6996 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3384,Z4862⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5015,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z5626,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2262 36),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3835⟩,⟨⟨Z436,(R Z5267 u127 127),Z436,Z436⟩,⟨(R u84 Z1434 84),(R Z5814 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2632,Z7793,Z2632,Z2632⟩,Z4274⟩,⟨⟨(R Z650 u93 93),Z5394,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6843 u28 28),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u121 Z2963 121),Z4748⟩,⟨⟨(R Z885 u20 20),(R (R Z5518 u29 29) u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z2048 36),Z7107,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3501,Z4883⟩⟩,⟨⟨⟨Z267,(R Z5051 u117 117),Z267,Z267⟩,⟨(R u84 Z1213 84),Z5712,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7703 u52 52) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3883⟩,⟨⟨Z479,(R Z5312 u127 127),Z479,Z479⟩,⟨Z1571,(R Z5851 u127 127),Z1571,Z1571⟩,⟨Z2735,Z7823,Z2735,Z2735⟩,(R (R Z4377 u29 29) u93 93)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1893,Z6865,Z1893,Z1893⟩,Z3071,Z4797⟩,⟨⟨Z917,(R (R (R Z5552 u29 29) u93 93) u107 107),Z917,Z917⟩,⟨(R u57 Z2099 57),(R (R Z7170 u52 52) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3644,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4956,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5575 u29 29) u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2194,Z7267,Z2194,Z2194⟩,Z3738⟩,⟨⟨(R u71 Z330 71),Z5212,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5772,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7751 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4042⟩,⟨⟨(R Z544 u107 107),(R (R Z5338 u29 29) u93 93),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u65 Z1701 65),(R (R Z6729 u52 52) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2857,(R Z4518 u107 107)⟩,⟨⟨(R u80 Z805 80),Z5470,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1957,Z6909,Z1957,Z1957⟩,Z3335,Z4832⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4978 u29 29) u93 93) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u30 Z1081 30),Z5605,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2249,(R (R Z7393 u52 52) u116 116),Z2249,Z2249⟩,Z3801⟩,⟨⟨(R u71 Z367 71),(R (R Z5233 u29 29) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1392,(R Z5794 u107 107),Z1392,Z1392⟩,⟨(R u57 Z2525 57),(R (R Z7774 u52 52) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R (R Z4200 u29 29) u93 93)⟩,⟨⟨Z588,(R Z5373 u107 107),Z588,Z588⟩,⟨(R Z1760 u100 100),(R (R Z6777 u52 52) u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z2939 57),Z4654⟩,⟨⟨(R u65 Z847 65),(R (R Z5505 u117 117) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),Z7004,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3413,Z4866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5020 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5634 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2284,(R (R Z7616 u52 52) u116 116),Z2284,Z2284⟩,Z3859⟩,⟨⟨Z453,(R Z5279 u107 107),Z453,Z453⟩,⟨(R u84 Z1438 84),Z5820,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2651,Z7799,Z2651,Z2651⟩,Z4294⟩,⟨⟨(R u30 Z660 30),Z5409,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u36 Z1822 36),(R Z6847 u28 28),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u57 Z3020 57),Z4771⟩,⟨⟨(R u84 Z892 84),(R (R Z5534 u29 29) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2064,(R Z7134 u28 28),Z2064,Z2064⟩,Z3545,Z4892⟩⟩,⟨⟨⟨Z290,(R Z5056 u127 127),Z290,Z290⟩,⟨Z1232,Z5736,Z1232,Z1232⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7730 u52 52) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3974⟩,⟨⟨Z483,(R Z5318 u107 107),Z483,Z483⟩,⟨(R Z1604 u127 127),(R Z5856 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7828 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4392 u29 29) u93 93)⟩,⟨⟨(R u71 Z748 71),Z5433,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1920 u117 117),Z6870,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4804 u107 107)⟩,⟨⟨(R u84 Z945 84),(R (R (R Z5557 u29 29) u93 93) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2128 121),Z7227,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3663,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4963,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R (R Z5580 u29 29) u93 93) u127 127),Z1023,Z1023⟩,⟨Z2209,Z7278,Z2209,Z2209⟩,Z3758⟩,⟨⟨(R u7 Z335 7),Z5217,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1355,Z5781,Z1355,Z1355⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z7757 u28 28) u52 52) u116 116),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,(R (R Z4065 u29 29) u93 93)⟩,⟨⟨Z550,Z5345,Z550,Z550⟩,⟨Z1712,Z6743,Z1712,Z1712⟩,(R (R Z2875 u117 117) u127 127),(R Z4554 u107 107)⟩,⟨⟨(R u80 Z809 80),(R Z5479 u107 107),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u118 Z1969 118),(R (R Z6957 u52 52) u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3351,Z4836⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4987 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1090 30),Z5611,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u36 Z2253 36),(R (R Z7520 u52 52) u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3808⟩,⟨⟨(R u1 Z389 1),Z5240,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1423,(R (R Z5801 u107 107) u127 127),Z1423,Z1423⟩,⟨Z2560,(R (R Z7780 u52 52) u116 116),Z2560,Z2560⟩,(R Z4219 u107 107)⟩,⟨⟨Z592,Z5380,Z592,Z592⟩,⟨Z1765,(R (R Z6816 u52 52) u116 116),Z1765,Z1765⟩,(R u57 Z2946 57),(R Z4706 u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z5510 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2023 71),Z7037,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3433,(R Z4873 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5639 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2291 u107 107),(R (R Z7641 u52 52) u116 116),(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3863⟩,⟨⟨Z462,Z5289,Z462,Z462⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5838,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2657,(R (R Z7806 u52 52) u116 116),Z2657,Z2657⟩,(R (R Z4314 u29 29) u93 93)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5417 u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u36 Z1829 36),Z6853,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u57 Z3030 57),Z4777⟩,⟨⟨(R u84 Z902 84),(R (R Z5540 u29 29) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z2079 u100 100),Z7146,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3564,(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5199 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1270 121),Z5741,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2402,(R Z7738 u28 28),Z2402,Z2402⟩,(R (R Z3995 u29 29) u93 93)⟩,⟨⟨Z487,Z5324,Z487,Z487⟩,⟨(R u80 Z1638 80),Z5866,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 (R u118 Z2815 118) 126),(R (R Z7838 u52 52) u116 116),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,(R (R Z4404 u29 29) u93 93)⟩,⟨⟨(R u80 Z787 80),Z5438,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1925,Z6878,Z1925,Z1925⟩,(R (R Z3120 u122 122) u128 128),(R (R Z4816 u29 29) u93 93)⟩,⟨⟨Z969,(R (R Z5561 u29 29) u93 93),Z969,Z969⟩,⟨(R Z2160 u58 58),(R Z7248 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3674,Z4939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4948 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1004 84),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2171,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2171,Z2171⟩,Z3713⟩,⟨⟨(R u71 Z322 71),(R Z5204 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1305 30),(R Z5754 u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2413,(R Z7743 u28 28),Z2413,Z2413⟩,Z4006⟩,⟨⟨Z497,(R (R (R Z5331 u29 29) u93 93) u107 107),Z497,Z497⟩,⟨(R u1 Z1672 1),Z6717,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2826,(R (R (R Z4420 u29 29) u93 93) u127 127)⟩,⟨⟨(R u80 Z796 80),(R Z5455 u107 107),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6895,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4822 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4970 u29 29) u93 93) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5586 u29 29) u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2242,(R Z7354 u28 28),Z2242,Z2242⟩,Z3775⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1366 u28 28),(R Z5787 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u80 Z2498 80),(R Z7763 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z4094⟩,⟨⟨(R u80 Z573 80),(R Z5351 u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1729,(R Z6754 u28 28),Z1729,Z1729⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4600 u107 107)⟩,⟨⟨(R u1 Z819 1),Z5491,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1990 7),(R Z6993 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3375,Z4856⟩⟩,⟨⟨⟨Z88,(R Z5011 u127 127),Z88,Z88⟩,⟨(R u7 Z1137 7),(R (R Z5621 u107 107) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2259 36),(R (R Z7559 u52 52) u116 116),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3830⟩,⟨⟨(R u65 Z424 65),(R Z5246 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1431 84),(R (R Z5806 u107 107) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u118 Z2605 118),(R (R Z7789 u52 52) u116 116),(R u118 Z2605 118),(R u118 Z2605 118)⟩,Z4247⟩,⟨⟨Z632,(R Z5388 u107 107),Z632,Z632⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6840 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u121 Z2957 121),Z4745⟩,⟨⟨Z882,(R (R Z5515 u29 29) u93 93),Z882,Z882⟩,⟨(R u36 Z2042 36),Z7048,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3495,Z4878⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5044,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1203 u20 20),(R Z5646 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,(R (R Z7658 u52 52) u116 116),Z2310,Z2310⟩,Z3880⟩,⟨⟨Z473,(R Z5302 u127 127),Z473,Z473⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5844,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2662 u116 116),(R (R Z7815 u52 52) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4334 u107 107)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5424 u29 29) u93 93),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6859,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R u121 Z3046 121),Z4793⟩,⟨⟨Z907,(R (R Z5548 u29 29) u93 93),Z907,Z907⟩,⟨(R u57 Z2089 57),Z7158,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3579,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4952 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1013 84),(R (R Z5572 u29 29) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2186 u122 122),Z7262,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3725⟩,⟨⟨(R u71 Z327 71),(R (R Z5208 u29 29) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1322,(R Z5758 u107 107),Z1322,Z1322⟩,⟨(R Z2449 u107 107),(R Z7748 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4022⟩,⟨⟨Z515,(R (R Z5335 u29 29) u93 93),Z515,Z515⟩,⟨(R u65 Z1695 65),Z6725,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2833,Z4450⟩,⟨⟨(R u80 Z800 80),(R Z5464 u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u118 Z1953 118),Z6905,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3325,Z4827⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4975 u29 29) u93 93) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,Z5602,Z1077,Z1077⟩,⟨Z2246,(R (R Z7375 u52 52) u116 116),Z2246,Z2246⟩,Z3782⟩,⟨⟨(R u71 Z364 71),(R (R Z5230 u29 29) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1389,(R Z5791 u107 107),Z1389,Z1389⟩,⟨(R u57 Z2515 57),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4191⟩,⟨⟨(R u80 Z585 80),Z5368,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1756,(R (R Z6762 u52 52) u116 116),Z1756,Z1756⟩,Z2914,(R (R Z4618 u107 107) u127 127)⟩,⟨⟨(R u65 Z840 65),Z5497,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2012 71),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3388,Z4863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5016,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z5629,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2265,Z7597,Z2265,Z2265⟩,Z3840⟩,⟨⟨Z440,(R Z5268 u107 107),Z440,Z440⟩,⟨(R u84 Z1435 84),(R (R Z5816 u107 107) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2634 u52 52),(R (R Z7794 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4277 u107 107)⟩,⟨⟨(R Z651 u93 93),Z5403,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1817 u107 107),(R Z6844 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4749⟩,⟨⟨(R Z886 u20 20),(R (R Z5519 u29 29) u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u36 Z2049 36),(R Z7128 u28 28),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3505,Z4887⟩⟩,⟨⟨⟨Z268,(R (R Z5053 u117 117) u127 127),Z268,Z268⟩,⟨(R u84 Z1219 84),Z5715,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7707,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3884⟩,⟨⟨Z480,(R (R Z5313 u29 29) u93 93),Z480,Z480⟩,⟨Z1585,(R Z5852 u127 127),Z1585,Z1585⟩,⟨(R (R Z2740 u54 54) u61 61),Z7824,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4379 u29 29) u93 93)⟩,⟨⟨(R u71 Z742 71),(R (R Z5428 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,Z6866,Z1897,Z1897⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4798 u127 127)⟩,⟨⟨Z935,(R (R (R Z5553 u29 29) u93 93) u107 107),Z935,Z935⟩,⟨(R u121 Z2115 121),Z7171,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3653,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4959,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5576 u29 29) u93 93) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2196,(R (R Z7270 u52 52) u116 116),Z2196,Z2196⟩,Z3739⟩,⟨⟨(R u71 Z331 71),(R Z5213 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5775 u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2454,(R (R (R Z7752 u28 28) u52 52) u116 116),Z2454,Z2454⟩,Z4044⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5339 u29 29) u93 93) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1703 65),Z6731,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2858,Z4531⟩,⟨⟨(R u80 Z806 80),Z5471,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u118 Z1960 118),Z6911,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3337,Z4833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4980,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z5607 u127 127),Z1082,Z1082⟩,⟨(R u36 Z2250 36),Z7503,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3803⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5234 u29 29) u93 93) u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1393,(R Z5796 u107 107),Z1393,Z1393⟩,⟨(R u121 Z2535 121),Z7775,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4203⟩,⟨⟨(R u80 Z589 80),Z5376,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1761 u100 100),Z6794,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z2940 57),Z4666⟩,⟨⟨(R u65 Z849 65),Z5506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),(R (R Z7007 u52 52) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3422,(R Z4867 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5023 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z5635,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2287,(R (R Z7625 u52 52) u116 116),Z2287,Z2287⟩,Z3860⟩,⟨⟨Z454,(R Z5282 u107 107),Z454,Z454⟩,⟨Z1439,Z5821,Z1439,Z1439⟩,⟨Z2652,Z7800,Z2652,Z2652⟩,(R Z4299 u117 117)⟩,⟨⟨(R u80 Z679 80),(R Z5411 u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u36 Z1823 36),Z6848,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u57 Z3021 57),Z4774⟩,⟨⟨Z895,(R (R Z5535 u29 29) u93 93),Z895,Z895⟩,⟨Z2071,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2071,Z2071⟩,Z3546,(R Z4897 u127 127)⟩⟩,⟨⟨⟨Z294,(R (R Z5194 u29 29) u93 93),Z294,Z294⟩,⟨Z1235,Z5738,Z1235,Z1235⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7733 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3986⟩,⟨⟨Z484,Z5321,Z484,Z484⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5857 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 (R u118 Z2809 118) 126),(R (R Z7830 u52 52) u116 116),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩,(R (R Z4396 u29 29) u93 93)⟩,⟨⟨(R u71 Z749 71),(R Z5434 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1921 u117 117),(R (R Z6872 u52 52) u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3107,Z4811⟩,⟨⟨(R u84 Z947 84),(R (R (R (R Z5558 u29 29) u93 93) u107 107) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2136,(R Z7228 u28 28),Z2136,Z2136⟩,Z3670,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4964,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u29 29),(R (R (R Z5581 u29 29) u93 93) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2210,(R (R Z7285 u52 52) u116 116),Z2210,Z2210⟩,Z3759⟩,⟨⟨(R u7 Z337 7),(R Z5221 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z5782 u127 127),Z1358,Z1358⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7759 u28 28),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,(R (R Z4067 u29 29) u93 93)⟩,⟨⟨Z555,Z5346,Z555,Z555⟩,⟨(R u36 Z1715 36),Z6744,(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R Z2876 u127 127),Z4562⟩,⟨⟨(R u80 Z810 80),(R (R Z5480 u107 107) u127 127),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1972 u110 110),Z6973,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3352,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5003 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u118 Z1106 118),Z5615,(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨Z2254,(R (R (R Z7529 u28 28) u52 52) u116 116),Z2254,Z2254⟩,Z3826⟩,⟨⟨(R u1 Z395 1),Z5241,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1424,(R Z5802 u107 107),Z1424,Z1424⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7782,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4227⟩,⟨⟨Z596,(R Z5381 u127 127),Z596,Z596⟩,⟨(R u36 Z1771 36),Z6818,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u57 Z2947 57),(R Z4711 u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R Z5511 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,(R Z7043 u28 28),Z2030,Z2030⟩,Z3434,(R Z4874 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5036,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),Z5640,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z7645 u28 28),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3864⟩,⟨⟨Z465,Z5295,Z465,Z465⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5840,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2658,Z7808,Z2658,Z2658⟩,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R u7 Z716 7),(R (R Z5418 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1831 36),(R (R Z6854 u52 52) u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z3031 57),Z4782⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5541 u29 29) u93 93) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z2081 u100 100),Z7147,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3570,Z4921⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5200,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1271 121),(R Z5742 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2404,(R (R (R Z7739 u28 28) u52 52) u116 116),Z2404,Z2404⟩,(R (R Z3996 u29 29) u93 93)⟩,⟨⟨Z488,(R Z5326 u127 127),Z488,Z488⟩,⟨(R u80 Z1640 80),(R Z5868 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 (R u118 Z2816 118) 126),(R (R Z7844 u52 52) u116 116),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩,⟨⟨(R u80 Z788 80),(R Z5439 u117 117),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1928,(R (R Z6879 u52 52) u116 116),Z1928,Z1928⟩,(R (R Z3121 u116 116) u122 122),(R (R (R Z4817 u29 29) u93 93) u107 107)⟩,⟨⟨(R u84 Z998 84),(R (R Z5564 u29 29) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7250 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3677,Z4941⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18832 ok18832)
