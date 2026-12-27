import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s21471 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452897726564) (lf 90117) (lf 90117)) (node (lf 26940786663461) (lf 1035927976699265078) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695947) (lf 5903633720499123699724) (lf 1695947) (lf 1695947)) (lf 3359067)) (node (node (lf 352267) (lf 8486421093999130017820) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8486484164185122619456) (lf 3154468903) (lf 3154468903)) (node (lf 23623114784) (lf 6272631660065350516762) (lf 23623114784) (lf 23623114784)) (lf 85766739034123)) (node (node (lf 1812127763) (lf 92365688209448) (lf 1812127763) (lf 1812127763)) (node (lf 450601) (lf 131948912230484) (lf 450601) (lf 450601)) (lf 202317723467824) (lf 100064618512438)) (node (node (lf 990879889489084556) (lf 1080958476085690412) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13222035588) (lf 7674476113383164837896) (lf 13222035588) (lf 13222035588)) (lf 3277089) (lf 6711476235))) (node (node (node (lf 1204359) (lf 7084306414808068325404) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 102261292859450) (lf 97318121808009) (lf 97318121808009)) (node (lf 132505178595533) (lf 7453223273088327909388) (lf 132505178595533) (lf 132505178595533)) (lf 3424613)) (node (node (lf 112711552966797) (lf 1080949679992897564) (lf 112711552966797) (lf 112711552966797)) (node (lf 91882494582086001678942224) (lf 112156629106760) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1603336999258325028) (lf 7674584212968361459744) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 837761898996252712)) (node (node (lf 1237015) (lf 981877083784003624) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 6711672918) (lf 4094124061) (lf 4094124061)) (lf 15168323762) (lf 102263910105146)) (node (node (lf 10805813393) (lf 8855473077860397006892) (lf 10805813393) (lf 10805813393)) (node (lf 1477224663142154308) (lf 5903651732698609958920) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3211569) (lf 112159246549068))) (node (node (node (lf 2483134469) (lf 819740898920677404) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022243) (lf 102261293056058) (lf 129205167022243) (lf 129205167022243)) (node (lf 119860928987282) (lf 6493929535256949604372) (lf 119860928987282) (lf 119860928987282)) (lf 3342703)) (node (node (lf 1187979) (lf 7527091329569755938856) (lf 1187979) (lf 1187979)) (node (lf 8855301943827497320616) (lf 128649974693960) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1974441) (lf 7305676355290286866468) (lf 1974441) (lf 1974441)) (lf 1080956277062172683)) (node (node (lf 1269787) (lf 1053934678895788072) (lf 1269787) (lf 1269787)) (node (lf 4362575905) (lf 8855491117547673960538) (lf 4362575905) (lf 4362575905)) (lf 3416479) (lf 105562176553024)) (node (node (lf 12013887651) (lf 100061195862070) (lf 12013887651) (lf 12013887651)) (node (lf 8634058124478159274122) (lf 7674584199774221926408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3522881) (lf 9328951380))) (node (node (node (lf 581639) (lf 864776896805077020) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 918839883811356736) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832853203) (lf 7674566193072293806102) (lf 14832853203) (lf 14832853203)) (lf 3391869)) (node (node (lf 5436088337) (lf 8855274917277769089064) (lf 5436088337) (lf 5436088337)) (node (lf 417813) (lf 1080992560946430024) (lf 417813) (lf 417813)) (node (lf 15906726061) (lf 7674728336952530599984) (lf 15906726061) (lf 15906726061)) (lf 94567328907308)) (node (node (lf 33537051025429) (lf 864785692092792876) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161600707) (lf 792723702625468452) (lf 14161600707) (lf 14161600707)) (lf 3293455) (lf 1080969472745799744)) (node (node (lf 92370051022980) (lf 1035927976699134006) (lf 92370051022980) (lf 92370051022980)) (node (lf 8707854109071898132676) (lf 891787500392595464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3457357) (lf 9328951382)))) (node (node (node (node (lf 155659) (lf 131948912345095) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 8855491097756464660534) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412361) (lf 7674521151578461880332) (lf 53331750412361) (lf 53331750412361)) (lf 3490139)) (node (node (lf 1400971) (lf 1035913683047972892) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1035933474257371200) (lf 11879702695) (lf 11879702695)) (node (lf 6913040483) (lf 6494019610548032061466) (lf 6913040483) (lf 6913040483)) (lf 85767544340491)) (node (node (lf 14161191059) (lf 918826688598081576) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 6711672916) (lf 1531963) (lf 1531963)) (lf 132506990543024) (lf 100064886964278)) (node (node (lf 2214846487) (lf 94564711563308) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 7231790284410349322248) (lf 56630687899719) (lf 56630687899719)) (lf 3260711) (lf 128651921014856))) (node (node (node (lf 1335435) (lf 756690505747988508) (lf 1335435) (lf 1335435)) (node (lf 792726454291169416) (lf 918836584202731578) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080978823360118928) (lf 7231889365801174908940) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3359079)) (node (node (lf 7527046286980976582794) (lf 7084324435803647606824) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030849709) (lf 1080976068271767624) (lf 132503030849709) (lf 132503030849709)) (node (lf 61029808136231) (lf 7305793446681575456800) (lf 61029808136231) (lf 61029808136231)) (lf 92368037117992)) (node (node (lf 10256632915856606773254) (lf 1053934678895673384) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499757) (lf 128649974808662) (lf 499757) (lf 499757)) (lf 1007723) (lf 102263910219834)) (node (node (lf 105563922071696) (lf 837769592691966006) (lf 105563922071696) (lf 105563922071696)) (node (lf 1663051) (lf 6125039683181291503624) (lf 1663051) (lf 1663051)) (lf 3424565) (lf 1053954470104891403))) (node (node (node (lf 10000343173) (lf 819740900531290140) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 1080966172667314234) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1531270608053633044) (lf 7674539170375017906196) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3457393)) (node (node (lf 1433739) (lf 819747497869492264) (lf 1433739) (lf 1433739)) (node (lf 8855301943827363070096) (lf 1035947767908483144) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 58830516477995) (lf 7674638258362913259556) (lf 58830516477995) (lf 58830516477995)) (lf 837764098019508268)) (node (node (lf 102814874558611) (lf 8855491090059883266088) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953460897) (lf 1053968763756265568) (lf 12953460897) (lf 12953460897)) (lf 3211529) (lf 105562445086784)) (node (node (lf 3020202019) (lf 100062269603894) (lf 3020202019) (lf 3020202019)) (node (lf 42336231399437) (lf 7674593206973476683784) (lf 42336231399437) (lf 42336231399437)) (lf 3211591) (lf 128651921014868))) (node (node (node (lf 1630343) (lf 918820090991411228) (lf 1630343) (lf 1630343)) (node (lf 97318390243469) (lf 105559559405632) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569931) (lf 7305793441184017317910) (lf 14698569931) (lf 14698569931)) (lf 3506557)) (node (node (lf 11879456909) (lf 864783493203755048) (lf 11879456909) (lf 11879456909)) (node (lf 303125) (lf 1035940071327039564) (lf 303125) (lf 303125)) (node (lf 1080994218401956012) (lf 936857581526843462) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 1035922481624170540)) (node (node (lf 10478020867438799962124) (lf 864785693166534700) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8338874188302428700867) (lf 936839990213214246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3277079) (lf 9060384840)) (node (node (lf 56628540153895) (lf 100062001283126) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854109071898083468) (lf 5682263784414951669772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3244369) (lf 119853210615819)))) (node (node (node (node (lf 548883) (lf 1053968765702455398) (lf 548883) (lf 548883)) (node (lf 2751766537) (lf 864793389747929146) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192781) (lf 7305604284502109274124) (lf 62128917192781) (lf 62128917192781)) (lf 3408225)) (node (node (lf 80999653353768227677749252) (lf 85768618557468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433767) (lf 1053947873035321408) (lf 1433767) (lf 1433767)) (node (lf 15772475619) (lf 7674611231267590848538) (lf 15772475619) (lf 15772475619)) (lf 85768349646859)) (node (node (lf 12013756563) (lf 8855355982071061905448) (lf 12013756563) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 126450683117652) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1007699) (lf 100064887046198)) (node (node (lf 53330676293663) (lf 94564443144236) (lf 53330676293663) (lf 53330676293663)) (node (lf 1035941177349128326) (lf 5903633718300100444168) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3195179) (lf 131948912115723))) (node (node (node (lf 1597603) (lf 8855193845887406506012) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 102261024522298) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 7674728317161321299980) (lf 1728595) (lf 1728595)) (lf 3391851)) (node (node (lf 385041) (lf 8043555127638289121320) (lf 385041) (lf 385041)) (node (lf 132503030833321) (lf 6711574600) (lf 132503030833321) (lf 132503030833321)) (node (lf 15504007367) (lf 7674755349754201849888) (lf 15504007367) (lf 15504007367)) (lf 92368037216296)) (node (node (lf 100065692762246) (lf 8486484150990983086120) (lf 100065692762246) (lf 100065692762246)) (node (lf 1581243) (lf 119853479100506) (lf 1581243) (lf 1581243)) (lf 25502367804) (lf 102263910301754)) (node (node (lf 2886000675) (lf 864791189650931766) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 7453205256490795139080) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3359035) (lf 9328836692))) (node (node (node (lf 11074117765) (lf 837755297430192156) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 981890277923422272) (lf 26941055131661) (lf 26941055131661)) (node (lf 1540295949585891350) (lf 7453250299084138692628) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3424627)) (node (node (lf 927837190414745734) (lf 7084387486198430908456) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3959873587) (lf 126450683084872) (lf 3959873587) (lf 3959873587)) (node (lf 129207851638955) (lf 7674611237864660615206) (lf 129207851638955) (lf 129207851638955)) (lf 918828887084204043)) (node (node (lf 981870491076804746) (lf 819749696892747820) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 738665113934135304) (lf 5033730115) (lf 5033730115)) (lf 3326217) (lf 105562176749632)) (node (node (lf 6778331173) (lf 918834385179476022) (lf 6778331173) (lf 6778331173)) (node (lf 1495237412451287052) (lf 7305703361494888349704) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3342663) (lf 131948912214027))) (node (node (node (lf 79791760605864921497911300) (lf 85768350007324) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907620) (lf 1080969471202066496) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990912328639266970) (lf 7674755344256643710998) (lf 990912328639266970) (lf 990912328639266970)) (lf 774704907143184412)) (node (node (lf 14026940553) (lf 8486367057400671240232) (lf 14026940553) (lf 14026940553)) (node (lf 3691405351) (lf 1080976068271849548) (lf 3691405351) (lf 3691405351)) (lf 110620845065368920025317422) (lf 1080958477897957420)) (node (node (lf 86322065875085) (lf 918828887084433452) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 936857582399258694) (lf 55530505183301) (lf 55530505183301)) (lf 3391773) (lf 9328836680)) (node (node (lf 88859811120685952419553286) (lf 981884780768084022) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449747535) (lf 6272559594774731063308) (lf 7449747535) (lf 7449747535)) (lf 3424597) (lf 9060515936)))) (node (node (node (node (lf 1138821) (lf 1080990363735162982) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 102260219117626) (lf 11342766245) (lf 11342766245)) (node (lf 62127843385361) (lf 7305631306099873546252) (lf 62127843385361) (lf 62127843385361)) (lf 3514795)) (node (node (lf 112710479126669) (lf 85768618639388) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695672361) (lf 8855491103254022799424) (lf 62125695672361) (lf 62125695672361)) (node (lf 15772442787) (lf 7453376403172240179226) (lf 15772442787) (lf 15772442787)) (lf 1053928081825431563)) (node (node (lf 5704491029) (lf 92365688307752) (lf 5704491029) (lf 5704491029)) (node (lf 102816283967642) (lf 1080992560946430036) (lf 102816283967642) (lf 102816283967642)) (lf 13651140118577370775602) (lf 1080963975187660854)) (node (node (lf 10625756950164884652048) (lf 8634058105779951190060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453701) (lf 7305586267904576503816) (lf 44535120453701) (lf 44535120453701)) (lf 3457325) (lf 112159514869836))) (node (node (node (lf 1409359877) (lf 774704904525938716) (lf 1409359877) (lf 1409359877)) (node (lf 129204361732267) (lf 1080966172667183162) (lf 129204361732267) (lf 129204361732267)) (node (lf 5839151171) (lf 909804097925365772) (lf 5839151171) (lf 5839151171)) (lf 3162479)) (node (node (lf 385055) (lf 8855211866882985787432) (lf 385055) (lf 385055)) (node (lf 106114751733905) (lf 119852807929928) (lf 106114751733905) (lf 106114751733905)) (node (lf 127008761233574) (lf 7305658340891777351716) (lf 127008761233574) (lf 127008761233574)) (lf 1035920282332479528)) (node (node (lf 1319061) (lf 1035920280117837864) (lf 1319061) (lf 1319061)) (node (lf 1532079) (lf 1053962166686482522) (lf 1532079) (lf 1532079)) (lf 3187075) (lf 1035930178205564986)) (node (node (lf 15235063971) (lf 864791190724673590) (lf 15235063971) (lf 15235063971)) (node (lf 129207314784459) (lf 6493992579054663139336) (lf 129207314784459) (lf 129207314784459)) (lf 3506491) (lf 6443139083))) (node (node (node (lf 13221798021) (lf 8855274910680699322396) (lf 13221798021) (lf 13221798021)) (node (lf 11068316686594672508964) (lf 1053947873035092032) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1558312547387064394) (lf 7674755343157132083220) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3449251)) (node (node (lf 2214731785) (lf 837761896110571560) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 128649974808648) (lf 12550824099) (lf 12550824099)) (node (lf 1062978719843958954) (lf 7674737338654227218470) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 94567328809004)) (node (node (lf 18143888236565) (lf 837764094328520748) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 693631316683603980) (lf 13624713411) (lf 13624713411)) (lf 3162383) (lf 105562445217856)) (node (node (lf 95119098552453) (lf 100061330178102) (lf 95119098552453) (lf 95119098552453)) (node (lf 121510062301325) (lf 7674728314962298044424) (lf 121510062301325) (lf 121510062301325)) (lf 3162443) (lf 9060483158))) (node (node (node (lf 756683911430455428) (lf 1080949679992668188) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 1035933474257289280) (lf 1433647) (lf 1433647)) (node (lf 121510666272924) (lf 7305631313796454940698) (lf 121510666272924) (lf 121510666272924)) (lf 837755296490422283)) (node (node (lf 7674638256168252833928) (lf 92364614467624) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617327796375) (lf 1080976068271964236) (lf 100617327796375) (lf 100617327796375)) (lf 1974385) (lf 100064618414134)) (node (node (lf 121506840682637) (lf 94564443029548) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926090784102505085681668) (lf 5903588682303826657288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3522845) (lf 6443040779)) (node (node (lf 8486285992611741450374) (lf 100062269800502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027448523) (lf 7453151215494289850380) (lf 14027448523) (lf 14027448523)) (lf 3359063) (lf 126450683084811))))) (node (node (node (node (node (lf 155653) (lf 126450683117579) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 1053942375477182518) (lf 2751782949) (lf 2751782949)) (node (lf 1695943) (lf 7231799293808627335180) (lf 1695943) (lf 1695943)) (lf 3391835)) (node (node (lf 614411) (lf 981870486714220572) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 8634058116775067467840) (lf 7449468971) (lf 7449468971)) (node (lf 193520556703776) (lf 7453223280784909303834) (lf 193520556703776) (lf 193520556703776)) (lf 85771235688476)) (node (node (lf 10134659219) (lf 1035920280117641256) (lf 10134659219) (lf 10134659219)) (node (lf 4362526761) (lf 119853479051348) (lf 4362526761) (lf 4362526761)) (lf 16175177937) (lf 100061195714571)) (node (node (lf 990878240020267148) (lf 8855355984270085161004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112163408068740) (lf 630578722004631560) (lf 112163408068740) (lf 112163408068740)) (lf 3162407) (lf 9328951368))) (node (node (node (lf 1335431) (lf 756690504137375772) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 1035930175722291258) (lf 11879653541) (lf 11879653541)) (node (lf 132505178579089) (lf 7231871351402665394188) (lf 132505178579089) (lf 132505178579089)) (lf 3457381)) (node (node (lf 6346382602072256233604) (lf 8855473069064303984668) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 112156897542216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 195719848296484) (lf 7305658338692754096160) (lf 195719848296484) (lf 195719848296484)) (lf 864783491727163403)) (node (node (lf 47830836371475) (lf 92365419888680) (lf 47830836371475) (lf 47830836371475)) (node (lf 532541) (lf 126450683084886) (lf 532541) (lf 532541)) (lf 7986798679) (lf 102260219002891)) (node (node (lf 12953329821) (lf 8855491092258906521644) (lf 12953329821) (lf 12953329821)) (node (lf 1477220814650114056) (lf 6272586614173472079880) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3244337) (lf 112156897542155))) (node (node (node (lf 4630618117) (lf 7527091322972686172188) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 1035930175722487866) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 6125012668180596998164) (lf 46734814781461) (lf 46734814781461)) (lf 3375473)) (node (node (lf 1187975) (lf 819747496795750440) (lf 1187975) (lf 1187975)) (node (lf 8855234388183685070992) (lf 131948912230472) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16108011688) (lf 7453250307880231714852) (lf 16108011688) (lf 16108011688)) (lf 1080956278874701864)) (node (node (lf 50031738724379) (lf 1080956277062664232) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738221944865) (lf 126450683117664) (lf 35738221944865) (lf 35738221944865)) (lf 3482023) (lf 918839882200645643)) (node (node (lf 15235113123) (lf 100061330079798) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 6494001586253917896712) (lf 1679437) (lf 1679437)) (lf 3547567) (lf 126452897726548))) (node (node (node (lf 1122439) (lf 864776897073512476) (lf 1122439) (lf 1122439)) (node (lf 97318390292621) (lf 8633995066380284166208) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832853195) (lf 7305649325995941199894) (lf 14832853195) (lf 14832853195)) (lf 3416479)) (node (node (lf 5436219409) (lf 864783492264230952) (lf 5436219409) (lf 5436219409)) (node (lf 3422855189) (lf 112155958083660) (lf 3422855189) (lf 3422855189)) (node (lf 16175177933) (lf 7674737344151785357360) (lf 16175177933) (lf 16175177933)) (lf 94564711235595)) (node (node (lf 18143888187405) (lf 864785692227010604) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 891802894427799588) (lf 15235342531) (lf 15235342531)) (lf 3326223) (lf 112159246352456)) (node (node (lf 94569074278532) (lf 1053942375477051446) (lf 94569074278532) (lf 94569074278532)) (node (lf 8117504253868195217548) (lf 7674755336560062316552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3490125) (lf 126452897726550)))) (node (node (node (node (lf 286731) (lf 131950455947364) (lf 286731) (lf 286731)) (node (lf 2751782921) (lf 864793387868880954) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192783) (lf 6125012663782550487052) (lf 62128917192783) (lf 62128917192783)) (lf 3539291)) (node (node (lf 1663115) (lf 1080949679992766492) (lf 1663115) (lf 1663115)) (node (lf 1450159) (lf 1053947873035288640) (lf 1450159) (lf 1450159)) (node (lf 7181475939) (lf 7231889373497756303386) (lf 7181475939) (lf 7181475939)) (lf 85771235786780)) (node (node (lf 10403111059) (lf 918826689403387944) (lf 10403111059) (lf 10403111059)) (node (lf 11585104750433446281258) (lf 126450683084884) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 974947) (lf 981884780365135883)) (node (node (lf 2080595991) (lf 1035922479140995116) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 7305577260705321746440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3309863) (lf 128649974579211))) (node (node (node (lf 1597579) (lf 756690506016423964) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 8855355991966666555450) (lf 1400875) (lf 1400875)) (node (lf 1080978823360118928) (lf 7453250294686092181516) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3408231)) (node (node (lf 7527046286980775231620) (lf 774711499716657192) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783081) (lf 5772050504) (lf 106114751783081) (lf 106114751783081)) (node (lf 13208400242012121219142) (lf 7674728328156437577760) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 92368305553448)) (node (node (lf 10256777031044682629126) (lf 1080956277062549544) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499741) (lf 131948912345174) (lf 499741) (lf 499741)) (lf 1007707) (lf 981886979388424203)) (node (node (lf 1335331) (lf 837769592960401462) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 6272613635771236352008) (lf 58829979623499) (lf 58829979623499)) (lf 3473717) (lf 1080976069815566412))) (node (node (node (lf 11074084997) (lf 819740900799725596) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 918839882200711232) (lf 1417261) (lf 1417261)) (node (lf 1531270608053633044) (lf 7231844334202947633172) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3482023)) (node (node (lf 1695883) (lf 8486322021404397453352) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 1053962166686400584) (lf 1466419) (lf 1466419)) (node (lf 13355992209000575549482) (lf 7305793448880598712356) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 864785690750451723)) (node (node (lf 120407060603027) (lf 819749695013699628) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953452704) (lf 1080990361923141732) (lf 12953452704) (lf 12953452704)) (lf 3227913) (lf 105562176667712)) (node (node (lf 6778298403) (lf 1035927976699035702) (lf 6778298403) (lf 6778298403)) (node (lf 44535388872717) (lf 7453250292487068925960) (lf 44535388872717) (lf 44535388872717)) (lf 3227975) (lf 128649974677515))) (node (node (node (lf 1122313) (lf 85767544700956) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 105559827841088) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698569883) (lf 7453367393773962166294) (lf 14698569883) (lf 14698569883)) (lf 3539325)) (node (node (lf 14026940557) (lf 8043645199630836695080) (lf 14026940557) (lf 14026940557)) (node (lf 4093943829) (lf 1080976068271833164) (lf 4093943829) (lf 4093943829)) (lf 62129856929895) (lf 1053936877918584843)) (node (node (lf 10478020865789331144716) (lf 8486367059599694495788) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1613893) (lf 909820591472197674) (lf 1613893) (lf 1613893)) (lf 3293463) (lf 5637734411)) (node (node (lf 88858040197222780681601030) (lf 100062269718582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 5903624713299868942348) (lf 1695823) (lf 1695823)) (lf 3342673) (lf 119853479051275)))) (node (node (node (node (lf 548899) (lf 1053968763756265483) (lf 548899) (lf 548899)) (node (lf 3288670217) (lf 8486367067296275890234) (lf 3288670217) (lf 3288670217)) (node (lf 62127843418129) (lf 7453178237092054122508) (lf 62127843418129) (lf 62127843418129)) (lf 3440993)) (node (node (lf 81000833945388945089052676) (lf 1035913683047989276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1080969471202197568) (lf 1450033) (lf 1450033)) (node (lf 15504007363) (lf 765696606430642202) (lf 15504007363) (lf 15504007363)) (lf 85771235885084)) (node (node (lf 14161240211) (lf 92364748783656) (lf 14161240211) (lf 14161240211)) (node (lf 12550824107) (lf 128649974808660) (lf 12550824107) (lf 12550824107)) (lf 811091) (lf 100064618643510)) (node (node (lf 35736342732817) (lf 94564711579692) (lf 35736342732817) (lf 35736342732817)) (node (lf 126457193447558) (lf 6051207670890045292552) (lf 126457193447558) (lf 126457193447558)) (lf 3244331) (lf 131950724382792))) (node (node (node (lf 7158066364012550996100) (lf 7084324429206577840156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 102261292957754) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 7453376395475658784780) (lf 5839167571) (lf 5839167571)) (lf 3441003)) (node (node (lf 647185) (lf 774711501327269928) (lf 647185) (lf 647185)) (node (lf 106114751766673) (lf 126450682986568) (lf 106114751766673) (lf 106114751766673)) (node (lf 15504007335) (lf 936836690805915680) (lf 15504007335) (lf 15504007335)) (lf 92368037249064)) (node (node (lf 1237141) (lf 8634058103580927934504) (lf 1237141) (lf 1237141)) (node (lf 1581239) (lf 1035947767908532314) (lf 1581239) (lf 1581239)) (lf 1941725) (lf 102261292744715)) (node (node (lf 11208532131) (lf 864791189785149494) (lf 11208532131) (lf 11208532131)) (node (lf 129206509478091) (lf 7674566185375712411656) (lf 129206509478091) (lf 129206509478091)) (lf 3391803) (lf 119852807913483))) (node (node (node (lf 13221601413) (lf 837755298235498524) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 105559559307328) (lf 33538124898341) (lf 33538124898341)) (node (lf 12618104419007622332438) (lf 7305793440084505690132) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3506547)) (node (node (lf 1187857) (lf 837761894499958824) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 128649974775880) (lf 12550856883) (lf 12550856883)) (node (lf 129758144512202) (lf 7674638259462424887334) (lf 129758144512202) (lf 129758144512202)) (lf 918828891312324652)) (node (node (lf 981886983818403978) (lf 8855256905078282829868) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 5033746499) (lf 747672313188892680) (lf 5033746499) (lf 5033746499)) (lf 3195149) (lf 105559559241739)) (node (node (lf 3020201989) (lf 918834386253217846) (lf 3020201989) (lf 3020201989)) (node (lf 1495239061920055308) (lf 7453277314084833198088) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3408201) (lf 131950724382804))) (node (node (node (lf 9740205152083120300038) (lf 85768618442780) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062946280693907596) (lf 981890277923536960) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832853197) (lf 936831193247776790) (lf 14832853197) (lf 14832853197)) (lf 819740903148535836)) (node (node (lf 11879587985) (lf 8633941009990616088616) (lf 11879587985) (lf 11879587985)) (node (lf 3691307031) (lf 112156897706060) (lf 3691307031) (lf 3691307031)) (lf 13503521126143666798638) (lf 837769590141796363)) (node (node (lf 121506572230805) (lf 94563637723180) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042054213) (lf 5460866824533992112136) (lf 55531042054213) (lf 55531042054213)) (lf 3440925) (lf 119852807815179)) (node (node (lf 127004935774371) (lf 981884781036519478) (lf 127004935774371) (lf 127004935774371)) (node (lf 5302214727) (lf 6493920523659648335884) (lf 5302214727) (lf 5302214727)) (lf 3473749) (lf 6711672843)))) (node (node (node (node (lf 1204357) (lf 1080992560946429963) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 102260353335354) (lf 97318121824393) (lf 97318121824393)) (node (lf 62128917192721) (lf 7674566187574735667212) (lf 62128917192721) (lf 62128917192721)) (lf 3539297)) (node (node (lf 112711552868493) (lf 1035913683048071196) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 112155823800392) (lf 62126769446957) (lf 62126769446957)) (node (lf 1053968771877191842) (lf 7674755346455666966554) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 774711497837576203)) (node (node (lf 10537312403) (lf 1035920280117739560) (lf 10537312403) (lf 10537312403)) (node (lf 4362575931) (lf 119853210615894) (lf 4362575931) (lf 4362575931)) (lf 1859795) (lf 864793387331960843)) (node (node (lf 10625756967207516225564) (lf 94564711661612) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 40136939708425) (lf 7453160220494521352200) (lf 40136939708425) (lf 40136939708425)) (lf 3506477) (lf 981896874993221643))) (node (node (node (lf 2483101701) (lf 8486276978811053899804) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 102261024538682) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151123) (lf 5682272796012252938260) (lf 5839151123) (lf 5839151123)) (lf 3244399)) (node (node (lf 647199) (lf 6863008542915004121128) (lf 647199) (lf 647199)) (node (lf 132504104607913) (lf 6443155528) (lf 132504104607913) (lf 132504104607913)) (node (lf 1974503) (lf 7453232293481722200100) (lf 1974503) (lf 1974503)) (lf 1035920282600914984)) (node (node (lf 1220745) (lf 1053934678895755304) (lf 1220745) (lf 1220745)) (node (lf 1499311) (lf 1080983764853358682) (lf 1499311) (lf 1499311)) (lf 3195139) (lf 1053944574500093963)) (node (node (lf 11476983971) (lf 8633941017687197483062) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 7231862342004387381256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3522875) (lf 9328918612))) (node (node (node (lf 73735) (lf 864776895194464284) (lf 73735) (lf 73735)) (node (lf 11068316686594672508940) (lf 1080969471201968192) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1558312547387064346) (lf 5903651740395191353366) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3187075)) (node (node (lf 3288473609) (lf 837761896379007016) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 131948912345160) (lf 12550824083) (lf 12550824083)) (node (lf 129207784521898) (lf 936839989340799014) (lf 129207784521898) (lf 129207784521898)) (lf 94567328825388)) (node (node (lf 18143888236557) (lf 8855274919476792344620) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 765696607303057434) (lf 14161584323) (lf 14161584323)) (lf 3211535) (lf 1035933476472012864)) (node (node (lf 774711505958748292) (lf 981884780365381686) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130306155323533) (lf 882780301137838088) (lf 130306155323533) (lf 130306155323533)) (lf 3195211) (lf 6443155467))) (node (node (node (lf 1138699) (lf 918820091528314908) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 1053947873035206720) (lf 3288719403) (lf 3288719403)) (node (lf 1794255) (lf 7453205266386399789082) (lf 1794255) (lf 1794255)) (lf 837755301926486044)) (node (node (lf 1204243) (lf 92364748685352) (lf 1204243) (lf 1204243)) (node (lf 12282290327) (lf 6443155540) (lf 12282290327) (lf 12282290327)) (lf 62129856716849) (lf 100060390408203)) (node (node (lf 121506572181645) (lf 94564711465004) (lf 121506572181645) (lf 121506572181645)) (node (lf 13691822274) (lf 6124949611188743929864) (lf 13691822274) (lf 13691822274)) (lf 3178785) (lf 9328918600)) (node (node (lf 8486322024707362447494) (lf 1035927976699232310) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14027448519) (lf 7674512144379207122956) (lf 14027448519) (lf 14027448519)) (lf 3408215) (lf 128649974775819))))) (node (node (node (node (node (lf 286725) (lf 126453166162020) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 1080963973644058678) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 7305586270103599759372) (lf 1712209) (lf 1712209)) (lf 3440987)) (node (node (lf 1155211) (lf 85768350105628) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 8855419045659984740416) (lf 7449468967) (lf 7449468967)) (node (lf 193520556703776) (lf 6272640667264605274138) (lf 193520556703776) (lf 193520556703776)) (lf 918820090991050763)) (node (node (lf 10403094675) (lf 1053934678895558696) (lf 10403094675) (lf 10403094675)) (node (lf 532521) (lf 1035947767908483156) (lf 532521) (lf 532521)) (lf 16175177905) (lf 100064886947894)) (node (node (lf 990879889489035404) (lf 94563772039212) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13691822212) (lf 5682263782215928414216) (lf 13691822212) (lf 13691822212)) (lf 3211559) (lf 126452897726536))) (node (node (node (lf 1597575) (lf 7527028272577902870556) (lf 1597575) (lf 1597575)) (node (lf 11342749833) (lf 1053944574500208698) (lf 11342749833) (lf 11342749833)) (node (lf 131955422773452) (lf 7453232280287582666764) (lf 131955422773452) (lf 131955422773452)) (lf 3506533)) (node (node (lf 7526974222789667537028) (lf 6715389554328785485864) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91882494649641645491159056) (lf 1035940071326974024) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1892455) (lf 7674593220167616217120) (lf 1892455) (lf 1892455)) (lf 92368037019688)) (node (node (lf 47832446984211) (lf 92365688324136) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575917) (lf 128649974775894) (lf 4362575917) (lf 4362575917)) (lf 7986798647) (lf 102263910203450)) (node (node (lf 106113677893777) (lf 837769591081353270) (lf 106113677893777) (lf 106113677893777)) (node (lf 1477224663142154248) (lf 7674539163777948139528) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 3309873) (lf 1035940073541779532))) (node (node (node (lf 4630814725) (lf 819740899725983772) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 1035930175722520634) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 186922681647172) (lf 7231817312605183361044) (lf 186922681647172) (lf 186922681647172)) (lf 3408241)) (node (node (lf 1433745) (lf 819747496929968168) (lf 1433745) (lf 1433745)) (node (lf 8855301943827497320592) (lf 119853210615880) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1925227) (lf 7305703376888051138596) (lf 1925227) (lf 1925227)) (lf 819749699509993516)) (node (node (lf 50031738740763) (lf 8634112146776456478760) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362477601) (lf 128649974808672) (lf 4362477601) (lf 4362477601)) (lf 3383707) (lf 105562176651328)) (node (node (lf 8338730055520019054755) (lf 981884780365283382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921925) (lf 7231871349203642138632) (lf 44535388921925) (lf 44535388921925)) (lf 3178821) (lf 126450682986507))) (node (node (node (lf 1237127) (lf 8486367050803601473564) (lf 1237127) (lf 1237127)) (node (lf 130304007577771) (lf 105558888316992) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832853147) (lf 7674584207470803320854) (lf 14832853147) (lf 14832853147)) (lf 3441021)) (node (node (lf 9731940489) (lf 7527136365566029725736) (lf 9731940489) (lf 9731940489)) (node (lf 499749) (lf 112156629172300) (lf 499749) (lf 499749)) (node (lf 16175177901) (lf 7674737355146901635140) (lf 16175177901) (lf 16175177901)) (lf 94567328940076)) (node (node (lf 33537319477269) (lf 8043645201829859950636) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161633475) (lf 936838890701586468) (lf 14161633475) (lf 14161633475)) (lf 3162391) (lf 112159514787912)) (node (node (lf 94569275629700) (lf 1080963973643927606) (lf 94569275629700) (lf 94569275629700)) (node (lf 8707800064226900869260) (lf 936823496666382344) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3539277) (lf 131950455947350)))) (node (node (node (node (lf 548875) (lf 131948912345099) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 864793388674187322) (lf 3288670245) (lf 3288670245)) (node (lf 53331750395977) (lf 6272586616372495335436) (lf 53331750395977) (lf 53331750395977)) (lf 3318163)) (node (node (lf 1155085) (lf 981870486714236956) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 1080969471202164800) (lf 11745452199) (lf 11745452199)) (node (lf 7181492323) (lf 7305676349792728727578) (lf 7181492323) (lf 7181492323)) (lf 85767678558219)) (node (node (lf 12013723795) (lf 918826689671823400) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446281242) (lf 128649974775892) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 974899) (lf 100064618610742)) (node (node (lf 1318945) (lf 1053936877918912556) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 7674512142180183867400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3326247) (lf 128652189450312))) (node (node (node (lf 1335443) (lf 8486258964412544385052) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 102260353433658) (lf 58827026571307) (lf 58827026571307)) (node (lf 131955422773392) (lf 7674611223571009454092) (lf 131955422773392) (lf 131955422773392)) (lf 3457383)) (node (node (lf 139275) (lf 774711500521963560) (lf 139275) (lf 139275)) (node (lf 132504104607919) (lf 119852807913544) (lf 132504104607919) (lf 132504104607919)) (node (lf 13208400238163494748198) (lf 7674737335355692335136) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 92368037134376)) (node (node (lf 10256777044239291965446) (lf 981877084186689576) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4094009373) (lf 1080990361923141718) (lf 4094009373) (lf 4094009373)) (lf 1007675) (lf 102263641866298)) (node (node (lf 2617548835) (lf 8855274924974350483510) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 7231844327605877866504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3522869) (lf 9060401236))) (node (node (node (lf 13221568645) (lf 8486322014807327686684) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 105558754000960) (lf 26941055131685) (lf 26941055131685)) (node (lf 186922681532436) (lf 7305631310497920057364) (lf 186922681532436) (lf 186922681532436)) (lf 3506545)) (node (node (lf 1695879) (lf 8633895973994342301736) (lf 1695879) (lf 1695879)) (node (lf 450611) (lf 1080983764853276744) (lf 450611) (lf 450611)) (node (lf 13355992207350703931434) (lf 7674728330355460833316) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 94567060275244)) (node (node (lf 120409073885339) (lf 819749695819005996) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 1080992560946430052) (lf 1597507) (lf 1597507)) (lf 3260681) (lf 105558888153099)) (node (node (lf 3020234789) (lf 1053942375476953142) (lf 3020234789) (lf 3020234789)) (node (lf 1495239061920104516) (lf 7674611221371986198536) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3260743) (lf 128652189450324))) (node (node (node (lf 9740061023700435124228) (lf 85767678918684) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577741) (lf 1035933474257272896) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698504347) (lf 7674728322658879438870) (lf 14698504347) (lf 14698504347)) (lf 3383707)) (node (node (lf 10805715081) (lf 864783493874843688) (lf 10805715081) (lf 10805715081)) (node (lf 1387141673934684180) (lf 112156629188684) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 62129856929839) (lf 1080958477629521964)) (node (node (lf 10478020867438799912972) (lf 8633941012189639344172) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 55530236715075) (lf 891820486613844036) (lf 55530236715075) (lf 55530236715075)) (lf 3277083) (lf 9328820296)) (node (node (lf 88859811084653856798556166) (lf 1035927976699150390) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 6051198665889813790732) (lf 5436465227) (lf 5436465227)) (lf 3375445) (lf 1035947767908483083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080990363466727526) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 8855301948771138011194) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192777) (lf 7674539165976971395084) (lf 62128917192777) (lf 62128917192777)) (lf 3473761)) (node (node (lf 81000834017446539126980612) (lf 1080949679992782876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446959) (lf 8634112159970596012096) (lf 62126769446959) (lf 62126769446959)) (node (lf 15504007331) (lf 7453277323980437848090) (lf 15504007331) (lf 15504007331)) (lf 85768618082315)) (node (node (lf 1220629) (lf 981877083783987240) (lf 1220629) (lf 1220629)) (node (lf 12550824091) (lf 131948912345172) (lf 12550824091) (lf 12550824091)) (lf 811059) (lf 100064887078966)) (node (node (lf 53330676293661) (lf 1080958476085805100) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457663250566) (lf 6124994647185017716744) (lf 126457663250566) (lf 126457663250566)) (lf 3309867) (lf 112159246417996))) (node (node (node (lf 1089541) (lf 774704902646890524) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 1035930175722389562) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 7674737324360576057356) (lf 6107603027) (lf 6107603027)) (lf 3457387)) (node (node (lf 253963) (lf 774711501595705384) (lf 253963) (lf 253963)) (node (lf 132504104607917) (lf 128649974677576) (lf 132504104607917) (lf 132504104607917)) (node (lf 15503777959) (lf 6272640672762163413028) (lf 15503777959) (lf 15503777959)) (lf 92365687947275)) (node (node (lf 1319063) (lf 8855419032465845207080) (lf 1319063) (lf 1319063)) (node (lf 1581231) (lf 1080983764853325914) (lf 1581231) (lf 1581231)) (lf 1933532) (lf 102263910334522)) (node (node (lf 11476967587) (lf 8043645207327418089526) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 720650714552205320) (lf 120410282221763) (lf 120410282221763)) (lf 3440955) (lf 6443139079))) (node (node (node (lf 11074183301) (lf 837755299040804892) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 105559827742784) (lf 24741897609229) (lf 24741897609229)) (node (lf 1540295949585793046) (lf 7674728321559367811092) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3539315)) (node (node (lf 1140957193) (lf 837761895305265192) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 131948912312392) (lf 12282388643) (lf 12282388643)) (node (lf 129758144512170) (lf 7305793449980110340134) (lf 129758144512170) (lf 129758144512170)) (lf 94567060373548)) (node (node (lf 981886983751221386) (lf 7084387488397454164012) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 6644359235) (lf 882780302010253320) (lf 6644359235) (lf 6644359235)) (lf 3244301) (lf 105562176782400)) (node (node (lf 6778363941) (lf 8633995060882726027318) (lf 6778363941) (lf 6778363941)) (node (lf 114912724082885) (lf 7674638242969750470664) (lf 114912724082885) (lf 114912724082885)) (lf 3457353) (lf 119852807929867))) (node (node (node (lf 11342520453) (lf 1035913683047874588) (lf 11342520453) (lf 11342520453)) (node (lf 1062944631225090188) (lf 105559559422016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832853149) (lf 6125039693076896153626) (lf 14832853149) (lf 14832853149)) (lf 819740897712504843)) (node (node (lf 14027071633) (lf 8855301938875533361192) (lf 14027071633) (lf 14027071633)) (node (lf 12282388647) (lf 1035940071327170636) (lf 12282388647) (lf 12282388647)) (lf 13503521126143398363182) (lf 837769595577647158)) (node (node (lf 121506572230797) (lf 94563771940908) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530236715013) (lf 5534653800828964536328) (lf 55530236715013) (lf 55530236715013)) (lf 3473693) (lf 6443040775)) (node (node (lf 127005875314855) (lf 8634058111277509328950) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449731147) (lf 7231790286609372577804) (lf 7449731147) (lf 7449731147)) (lf 3490133) (lf 9328951392)))) (node (node (node (node (lf 1335429) (lf 6346436651858344083484) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 981886979388538938) (lf 11879653543) (lf 11879653543)) (node (lf 101553310987325458780586000) (lf 6125057699778824273932) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3375461)) (node (node (lf 95118293049477) (lf 1035913683048103964) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446953) (lf 112155958018120) (lf 62126769446953) (lf 62126769446953)) (node (lf 195719848542276) (lf 909811794506760218) (lf 195719848542276) (lf 195719848542276)) (lf 774711504212951080)) (node (node (lf 10537312389) (lf 1053934678895657000) (lf 10537312389) (lf 10537312389)) (node (lf 499771) (lf 119853479051350) (lf 499771) (lf 499771)) (lf 1859763) (lf 102263641669690)) (node (node (lf 10625756967207516225552) (lf 1035922479141093420) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120453641) (lf 7674521149379438624776) (lf 44535120453641) (lf 44535120453641)) (lf 3522861) (lf 112156629106699))) (node (node (node (lf 4630585349) (lf 8855211860285916020764) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 1080966172667199546) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569923) (lf 5903633724897170210836) (lf 14698569923) (lf 14698569923)) (lf 3285391)) (node (node (lf 647215) (lf 7084369471799921393704) (lf 647215) (lf 647215)) (node (lf 132504104607889) (lf 6711590984) (lf 132504104607889) (lf 132504104607889)) (node (lf 16175128745) (lf 7674593222366639472676) (lf 16175128745) (lf 16175128745)) (lf 1053934681110429736)) (node (node (lf 1319049) (lf 1080956277062631464) (lf 1319049) (lf 1319049)) (node (lf 105565600006318) (lf 8634112174264247173210) (lf 105565600006318) (lf 105565600006318)) (lf 3318163) (lf 1053944576715079738)) (node (node (lf 12013854883) (lf 8855301946572114755638) (lf 12013854883) (lf 12013854883)) (node (lf 8634004080183119200394) (lf 7305649318299359805448) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3350935) (lf 9060515924))) (node (node (node (lf 188423) (lf 864776895999770652) (lf 188423) (lf 188423)) (node (lf 11068316684945203691532) (lf 918839882737614912) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1558312547386998810) (lf 7305604289999667413014) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3219847)) (node (node (lf 5435957257) (lf 8486340035802906968104) (lf 5435957257) (lf 5435957257)) (node (lf 837769598262853778) (lf 1053968763756265544) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16175177963) (lf 7674728333653995716650) (lf 16175177963) (lf 16175177963)) (lf 981879282806915083)) (node (node (lf 33537319477275) (lf 864785691287486508) (lf 33537319477275) (lf 33537319477275)) (node (lf 15235326147) (lf 909811795379175450) (lf 15235326147) (lf 15235326147)) (lf 3244303) (lf 1035933474257109003)) (node (node (lf 94569275629730) (lf 100062001266742) (lf 94569275629730) (lf 94569275629730)) (node (lf 121509793800333) (lf 7453376393276635529224) (lf 121509793800333) (lf 121509793800333)) (lf 3375437) (lf 9328918614))) (node (node (node (lf 106507) (lf 918820091662532636) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1080969471202082880) (lf 3288719399) (lf 3288719399)) (node (lf 1786062) (lf 7674566195271317061658) (lf 1786062) (lf 1786062)) (lf 864776894657298443)) (node (node (lf 1543675923) (lf 981877083783888936) (lf 1543675923) (lf 1543675923)) (node (lf 100617260679318) (lf 6711590996) (lf 100617260679318) (lf 100617260679318)) (lf 202317723713616) (lf 918834388602028086)) (node (node (lf 720662262378037388) (lf 1035922479140896812) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112163408068740) (lf 7231754255613330292744) (lf 112163408068740) (lf 112163408068740)) (lf 3211553) (lf 6711476231)) (node (node (lf 8486322024707295297670) (lf 1053942375477149750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712335) (lf 666609718046916620) (lf 1712335) (lf 1712335)) (lf 3424599) (lf 128652189450336))))) (node (node (node (node (node (lf 548869) (lf 128649974808587) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 8855473083357955145782) (lf 3288670247) (lf 3288670247)) (node (lf 62127843434573) (lf 7453160222693544607756) (lf 62127843434573) (lf 62127843434573)) (lf 3473755)) (node (node (lf 1269899) (lf 85768618541084) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 105559827939392) (lf 11879702699) (lf 11879702699)) (node (lf 1859683) (lf 7453232287984164061210) (lf 1859683) (lf 1859683)) (lf 918820095219302428)) (node (node (lf 12013707411) (lf 1080956277062434856) (lf 12013707411) (lf 12013707411)) (node (lf 171528109342760) (lf 1080983764853276756) (lf 171528109342760) (lf 171528109342760)) (lf 16174948529) (lf 100064618528822)) (node (node (lf 2214846491) (lf 94564443127852) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 5903624711100845686792) (lf 1630279) (lf 1630279)) (lf 3227943) (lf 126450682888203))) (node (node (node (lf 1204363) (lf 756690504942682140) (lf 1204363) (lf 1204363)) (node (lf 11879653513) (lf 1080966172667084858) (lf 11879653513) (lf 11879653513)) (node (lf 114912791199888) (lf 7674593209172499939340) (lf 114912791199888) (lf 114912791199888)) (lf 3539301)) (node (node (lf 7527046280383705464964) (lf 6862963506918730334248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 1053954470104891464) (lf 106114751783085) (lf 106114751783085)) (node (lf 61029808365607) (lf 7305703374689027883040) (lf 61029808365607) (lf 61029808365607)) (lf 92368305455144)) (node (node (lf 47832447049751) (lf 1035920280117755944) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 126450683117654) (lf 4362575901) (lf 4362575901)) (lf 7986667575) (lf 102260353220619)) (node (node (lf 12953329809) (lf 837769591886659638) (lf 12953329809) (lf 12953329809)) (node (lf 1477224663142137864) (lf 6051252706886319079432) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3391797) (lf 1035940071326973963))) (node (node (node (lf 9463472261) (lf 819740899860201500) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695816810634) (lf 1053944574500438074) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 186922681647124) (lf 7305604288900155785236) (lf 186922681647124) (lf 186922681647124)) (lf 3441009)) (node (node (lf 1695889) (lf 819747497601056808) (lf 1695889) (lf 1695889)) (node (lf 8855301943827497287824) (lf 119853479051336) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 61030076604459) (lf 7453277329477995986980) (lf 61030076604459) (lf 61030076604459)) (lf 837764092583575563)) (node (node (lf 85232590831888008332066826) (lf 8855473075661373751336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187618913386528) (lf 131948912345184) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 3178761) (lf 105558753935371)) (node (node (lf 1351717) (lf 100062001168438) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 7305658325498614562824) (lf 44535388921869) (lf 44535388921869)) (lf 3162439) (lf 126453166162004))) (node (node (node (lf 1368199) (lf 8855301932278463594524) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 981890277923520576) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510733373595) (lf 7674593214670058078230) (lf 121510733373595) (lf 121510733373595)) (lf 3473789)) (node (node (lf 10805715085) (lf 864783493069537320) (lf 10805715085) (lf 10805715085)) (node (lf 499733) (lf 112156897607756) (lf 499733) (lf 499733)) (node (lf 15906480301) (lf 7674755370644922777670) (lf 15906480301) (lf 15906480301)) (lf 1035922479140667403)) (node (node (lf 10478020867438799962132) (lf 864785692898099244) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15235375299) (lf 792724802137096230) (lf 15235375299) (lf 15235375299)) (lf 3227927) (lf 5637734407)) (node (node (lf 1368103) (lf 981884780365398070) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 5534689831825006821388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3178833) (lf 131950724382806)))) (node (node (node (node (lf 286739) (lf 131950724382820) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 864793388808405050) (lf 26940786647049) (lf 26940786647049)) (node (lf 62127843418185) (lf 7231817308207136849932) (lf 62127843418185) (lf 62127843418185)) (lf 3375457)) (node (node (lf 42334217805837) (lf 85768350122012) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433771) (lf 1035933474257403968) (lf 1433771) (lf 1433771)) (node (lf 6913024067) (lf 7453250302382673575962) (lf 6913024067) (lf 6913024067)) (lf 85771235803164)) (node (node (lf 14161207443) (lf 8486421100596199784488) (lf 14161207443) (lf 14161207443)) (node (lf 11585104750433446215706) (lf 131948912312404) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1007715) (lf 100062001020939)) (node (node (lf 35736342749213) (lf 1080958476085788716) (lf 35736342749213) (lf 35736342749213)) (node (lf 113263053914246) (lf 5682272789415183171592) (lf 113263053914246) (lf 113263053914246)) (lf 3162411) (lf 131950455947336))) (node (node (node (lf 1597587) (lf 8633832917002489233436) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 981886979388637242) (lf 58827831877675) (lf 58827831877675)) (node (lf 131955422757008) (lf 7453277316283856453644) (lf 131955422757008) (lf 131955422757008)) (lf 3359083)) (node (node (lf 253969) (lf 774711500656181288) (lf 253969) (lf 253969)) (node (lf 106114751766697) (lf 6443139144) (lf 106114751766697) (lf 106114751766697)) (node (lf 13208400242012120989734) (lf 891800694532128800) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 92368305569832)) (node (node (lf 12282159251) (lf 981877084455125032) (lf 12282159251) (lf 12282159251)) (node (lf 12953542839) (lf 1080992560946430038) (lf 12953542839) (lf 12953542839)) (lf 1007677) (lf 102261024309259)) (node (node (lf 2885984291) (lf 864791188845625398) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 7305631303900850290696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3277113) (lf 5772050443))) (node (node (node (lf 10000375941) (lf 8855256896282189807644) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350187) (lf 105558888218688) (lf 33538393350187) (lf 33538393350187)) (node (lf 1540295949585891398) (lf 7674566191972782178324) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3359091)) (node (node (lf 1695919) (lf 8855256902879259574312) (lf 1695919) (lf 1695919)) (node (lf 483379) (lf 6711672904) (lf 483379) (lf 483379)) (node (lf 130307900137643) (lf 7674737337554715590692) (lf 130307900137643) (lf 130307900137643)) (lf 94567328710700)) (node (node (lf 837755303000948874) (lf 819749696624312364) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4765294659) (lf 8855491124144743727206) (lf 4765294659) (lf 4765294659)) (lf 3293449) (lf 981890277923356683)) (node (node (lf 55528357437477) (lf 1080963973643829302) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104460) (lf 7231916385199915925512) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3293511) (lf 131950455947348))) (node (node (node (lf 9740205138888510980100) (lf 981870486714122268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1053947873035190336) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410684874907) (lf 7674737329858134196246) (lf 120410684874907) (lf 120410684874907)) (lf 774704900767711243)) (node (node (lf 11879456905) (lf 864783494143279144) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 112156897624140) (lf 1499191) (lf 1499191)) (lf 62129856897071) (lf 1080958476085461003)) (node (node (lf 121506840682651) (lf 8855301941074556616748) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734412161093) (lf 936856482887630916) (lf 46734412161093) (lf 46734412161093)) (lf 3375389) (lf 9060401224)) (node (node (lf 88859811120682653817520134) (lf 1080963973643943990) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465223) (lf 6124985642184786214924) (lf 5436465223) (lf 5436465223)) (lf 3391829) (lf 1053962166686400523)))) (node (node (node (node (lf 1106053) (lf 1080990361923141643) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 918836583665827898) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750363153) (lf 7231844329804901122060) (lf 53331750363153) (lf 53331750363153)) (lf 3490145)) (node (node (lf 95118293082253) (lf 8486484144393913319452) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416605737) (lf 8855473088855513284672) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772442819) (lf 7674728324857902694426) (lf 15772442819) (lf 15772442819)) (lf 1035913683047514123)) (node (node (lf 5704425491) (lf 92365419872296) (lf 5704425491) (lf 5704425491)) (node (lf 12550758555) (lf 1080990361923141716) (lf 12550758555) (lf 12550758555)) (lf 679987) (lf 1035927978913873974)) (node (node (lf 10625612834976808796176) (lf 981879283209945132) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035941177349128326) (lf 7231799291609604079624) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3440941) (lf 112159514853452))) (node (node (node (lf 872488965) (lf 774704904257503260) (lf 872488965) (lf 872488965)) (node (lf 96218878664867) (lf 1053944574500307002) (lf 96218878664867) (lf 96218878664867)) (node (lf 6107619411) (lf 7674755338759085572108) (lf 6107619411) (lf 6107619411)) (lf 3506539)) (node (node (lf 647179) (lf 8486276985408123666472) (lf 647179) (lf 647179)) (node (lf 132503030833297) (lf 131948912214088) (lf 132503030833297) (lf 132503030833297)) (node (lf 127008828350631) (lf 6494001601647080685604) (lf 127008828350631) (lf 127008828350631)) (lf 92368305684520)) (node (node (lf 1237129) (lf 92365688406056) (lf 1237129) (lf 1237129)) (node (lf 1532087) (lf 1035947767908565082) (lf 1532087) (lf 1532087)) (lf 3162371) (lf 1035930175722176523)) (node (node (lf 12013838499) (lf 864791190456238134) (lf 12013838499) (lf 12013838499)) (node (lf 129206375243971) (lf 6125057697579801018376) (lf 129206375243971) (lf 129206375243971)) (lf 3473723) (lf 9060483156))) (node (node (node (lf 13221666949) (lf 837755299309240348) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350181) (lf 1035933474257174592) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794139) (lf 7674737328758622568468) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 2214731789) (lf 8043618178033072422952) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 126450683117640) (lf 12282388627) (lf 12282388627)) (node (lf 129758144315562) (lf 7674728331454972461094) (lf 129758144315562) (lf 129758144315562)) (lf 94563637493771)) (node (node (lf 1286173) (lf 837764093523214380) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 666609718919331852) (lf 13356277955) (lf 13356277955)) (lf 3260685) (lf 105559827677195)) (node (node (lf 95119098552483) (lf 8855355989767643299894) (lf 95119098552483) (lf 95119098552483)) (node (lf 130305886871693) (lf 7453367386077380771848) (lf 130305886871693) (lf 130305886871693)) (lf 3490121) (lf 119856096297046))) (node (node (node (lf 11342585993) (lf 1053928081825792028) (lf 11342585993) (lf 11342585993)) (node (lf 1062946280693858444) (lf 105559827857472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832738461) (lf 7231844337501482516506) (lf 14832738461) (lf 14832738461)) (lf 819740903416971292)) (node (node (lf 14027202705) (lf 918826688061177896) (lf 14027202705) (lf 14027202705)) (node (lf 12282388631) (lf 1053954470105088076) (lf 12282388631) (lf 12282388631)) (lf 13503516619794991923246) (lf 864791188308672523)) (node (node (lf 121506840682645) (lf 981879282807144492) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 5682227753418909384712) (lf 55531042086981) (lf 55531042086981)) (lf 3490077) (lf 9060483144)) (node (node (lf 6715398561535624495238) (lf 8855419040162426601526) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7449731143) (lf 7305577262904345001996) (lf 7449731143) (lf 7449731143)) (lf 3539285) (lf 126452897726560)))) (node (node (node (node (lf 1597573) (lf 6715371533333206204444) (lf 1597573) (lf 1597573)) (node (lf 11342766217) (lf 102261024423994) (lf 11342766217) (lf 11342766217)) (node (lf 101553901283135817486237712) (lf 7305649320498383061004) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3391845)) (node (node (lf 112711552835717) (lf 1053928081826021404) (lf 112711552835717) (lf 112711552835717)) (node (lf 91880723694654925561987088) (lf 981896874993221704) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 195719848542244) (lf 7305649331493499338784) (lf 195719848542244) (lf 195719848542244)) (lf 819747500218302504)) (node (node (lf 85771907383428) (lf 1080956277062533160) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094124077) (lf 1080983764853276758) (lf 4094124077) (lf 4094124077)) (lf 1728691) (lf 102259413696523)) (node (node (lf 10625756967207516209168) (lf 1080958476085919788) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 44535120437257) (lf 675614718278418440) (lf 44535120437257) (lf 44535120437257)) (lf 3178801) (lf 112159514951756))) (node (node (node (lf 1409392645) (lf 6863008536317934354460) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 8855419042361449857082) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569875) (lf 6272568606372032331796) (lf 14698569875) (lf 14698569875)) (lf 3309935)) (node (node (lf 81605370723245044590002182) (lf 819747495990444072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7084346957107568115856) (lf 126450683002952) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1892521) (lf 7231889378995314442276) (lf 1892521) (lf 1892521)) (lf 1080956278606266408)) (node (node (lf 87970997764232) (lf 1035920280117870632) (lf 87970997764232) (lf 87970997764232)) (node (lf 1581121) (lf 8855473103149164445786) (lf 1581121) (lf 1581121)) (lf 3350935) (lf 1080966174479351866)) (node (node (lf 15235080355) (lf 918834384642572342) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478226456714) (lf 7453223270889304653832) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3408193) (lf 6711574539))) (node (node (node (lf 319495) (lf 864776896133988380) (lf 319495) (lf 319495)) (node (lf 11068316686594672459788) (lf 918839882871832640) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12765696388194831515674) (lf 7305631311597431685142) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3375485)) (node (node (lf 3288604689) (lf 8633913988392851816488) (lf 3288604689) (lf 3288604689)) (node (lf 417829) (lf 1080990361923141704) (lf 417829) (lf 417829)) (node (lf 15906726093) (lf 7305793455477668479024) (lf 15906726093) (lf 15906726093)) (lf 94564442800139)) (node (node (lf 15944730714125) (lf 7527136367765052981292) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 936833393143447578) (lf 13624729795) (lf 13624729795)) (lf 3260687) (lf 1053947873035026443)) (node (node (lf 774711505958748292) (lf 100062269702198) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130305886822541) (lf 7674737322161552801800) (lf 130305886822541) (lf 130305886822541)) (lf 3440973) (lf 9060515926))) (node (node (node (lf 221195) (lf 918820092602056732) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 981890278594658368) (lf 7449485359) (lf 7449485359)) (node (lf 23623114832) (lf 6125057707475405668378) (lf 23623114832) (lf 23623114832)) (lf 85770967253020)) (node (node (lf 1812111379) (lf 92365419773992) (lf 1812111379) (lf 1812111379)) (node (lf 532535) (lf 126450683002964) (lf 532535) (lf 532535)) (lf 202317723713584) (lf 918834384642424843)) (node (node (lf 990879889489084564) (lf 1053936877918814252) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112163408068740) (lf 7453115184498247565320) (lf 112163408068740) (lf 112163408068740)) (lf 3244321) (lf 9060515912)) (node (node (lf 1384489) (lf 1080963973644025910) (lf 1384489) (lf 1384489)) (node (lf 13893198023) (lf 5682272791614206427148) (lf 13893198023) (lf 13893198023)) (lf 3490135) (lf 131950455947360))))))
set_option maxRecDepth 524288 in
private def p21471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188632c86208ae3198c2b846198cb636d22ecc65b0c71170e32d85d88b83170c2e045bb8b8616ea2d6c5c30b5916762e1859c8af3170c2bc46178c32185a304c6190c1117fe30c85fe8beb18642fa45e38c32178a2ebc6190bad15de30c85768c6b192c31a462d8c9618b22f0c64b0bc1175632585d48c47192c311453b8cda14ea317c66d0c5d18a633686288b7b16f432045eb8b7a17aa306c60d0c7d16be31e85ae8b0318f42c040158cba0052298c66b0a61195633485308ca7199c29845198caa1462327c6530a3114ee3278518802b14ec00a4da581b2016c6d24d6580be35926bec10100ba35f26d0c0671b41368e2958da28a6f022429b45c581121712683c0691a0d378e0788d0a9bc303d468b43bb81160eea055c0850155029e04280a683ef019c0fb43bd81160ef20fec06703f907e603381f883f7019c0fd424981120922121c089048509160448244848f02241234cfb811233ea098c0650261029604280a48147021405140a9810a02a267bc08719ed05460438150829f021c0a7439380d20e4a1cac06907290e3e034838e9a3b0d7c68e4ddf81e2344a679c06719e536966d2806c9bbb125c0194ddb89be14d22ccc64b0b31376627382709baf00c40f1439780d20e5a6d9c2091b653756179858a9ba700bc00d838080f3018c03c4d15809634526e8c0310705373e0d981de9b9b100c25c4d7f81ee0fec068465781ee159e1fe80d08abb089c03c45598a0e130a05fc05b017e016c2ac855d0cb6195c2a385671afe01b26e5c4fb083d37262e385468a7b016c041853d1b7901ce02d80729b13362405f4d65850235926e3c0f71b89176e32e85da9b8b022414380d0877f022c1df4dc3856e03426c5c05b1b8504ae05f8d8b0255370e037800707150f0604583c09b83019c14480d0812b00dc04a4dbd87da016c1a98dbc9b7f016c6dec39d071936ee2f3841e9b7303ac13b45638ac602fa6dbc05b025536d62ac80be9acf359c0f64db381b6162a6d8c507058d36be02d8205007601b26c8c54b0b4535d606c820904fa162e02d8d910c1a162c0f5800f000a35d26c8c05b0a9e15ac6c84d899b1207c26bcc015017e35e429d45958c1a16526d6c0cf085936ae0f08da9836a09ca2e8c5bd0ba1076e0da81da8ab7156c05f4da781d20afa6d2cd9f032d15562a585549b4710dc22d4d5b80ce356a118c081046116ce33185b28253016c06c8189032e04a46c6857e9b430a240fb4d5b8512356a301c6630c0515862b080be8bdf198c2f745b1861a15162a285b08b0703942c1458f8cb6163a2c3c6570b0d367e2bf854b8cae152a6cec59f0549168633685b08b2316442d082a08aa719742a94d9b9ac20a8267ec5190a6233f43274d99893e35be28c8d6f0c39348e691849e8ccb19942984d938cba16426c4cd890b0d361602f8d928b07021402380a28a7f011c02481828a7b174405f853f0ac514e62c1858b0a7214f42a385cf1b09365e2ae80be9b0b36140384d95817e0e342ae85cb8cae172a6c9c1b103d9157e02e855e9b2301b400181289a27012c6894d879b0e02fa2d0c65d0b41363e080855e87f3022c1fc80d08abf157c05f4d8d8cae159a6c5c5671b13195c2ae455f8abe349c0944d878ac20a8c2d2c53d0b493616003838c8acb196c2b24d8380ba00ec06c8d5f80da02fc6af85468adb18f42b64d8183460d2a6bfc1ff03ee0bbc0944d719ae2160a6bec18b025135ee32d85828b8f196c2e34d798cba156a6bbc57b0331054e04381528ad315a431e85889aeb04a40368d738aca35c632d85469adf19b432741e58112079268dc08b1a3535b602e81289ad714f42c546318cc618c26b4c0e1032d359e2c580bf0a7a15820f2c28f048d07760ee801d03c9055604381549acb06c40f54155821605526b1c29f1ac302fc2cf8d5f8cb615626aec0670522356e0d981f68c9313fc2a1c5430c9135660438154837f06f40df85209a6311dc69841678286059a2d3c6630b4d17e62fc85458a8a197e32f85309aab355423f4d218a460e2422746618a62120c69086609aaf12046aac6110a83150433085309aa7120421986131aa317c42234d4f88fe35362f78d218cc618422d4c5311a4216a26a5c4730a69194632885189a93108c2844d478ae617c632c85f08c031804336856e9a8b17b46a1c66d0c01350607982be9a7f116c28c86050cb2194269ec44f1a7717b469cc66d0bf134de69985209a6b19642d442ad857a0ab40684d33805a00bc24d4d31834a02640c045c5851e090a29bc28d04890de61bc80150b8a196c29b442f89be11cc1dc83e0884b1094063842e9a5f10cc2224d2d803600bc1be41b7836e06d418c4d2b863202240da828f048934461af8d109a53160c32d859e9a4f18f42b44391872212c42904d258946348e29886211a4319643324d1f836e06e42904d1d80d20ffc1c74d1b88020f0268cc4e70a69345e1fe842c9a2b018c077822100f1344e031822500f1344604583ff0775342604583591a11343e1fd8d0d80d20d5c1c84d0b87f610b2684c3d507f20eea683c3fb071d341623b85349a0714ac1d58d0188b233fe298860119fb19b432f4cfb8376090a30fc6630c3d33e629885990c96199a67bc11302a133d614d850099e706ec14681fc99e314ac21b845899df10346754ced85360962675c3890741) (ReplayFast.packedGroup 6 0x1ba41cb86cf06ee07a41c48cd48d0f11cc33b852d0d0e19c436c86d3064210cc32a85f5187a1112343c4730a66149c168852d0116022418f86870d8a146c26c86831d421f32341c8130d051a1e239831f0a5a1e5c32a85f50d0e391a362c31f0a5a1b1432a861708fe10343b646c5804e00a42198cfd090e0b74290468788e6046434346838866391c22281190d0e0dbc34146778d8a1c4438287090a5a0c7c32a85f5010a021c2198d57031a111c08a817d023219da759c8131c8d3ac6065847c98170ddc24e4bff97fe0bcc6054eaf8116022426c87f5090e0ddc756c64f1d5717d42224ea98bea193a753c1a303013a9624484aa9d47124426d4e8989ba3a22750c2d11cf130f61bb86e48b57188c2d54c01987a05640af8c009d3f021404482b51d293a76298857902d5316e0b18c5a9d3707340ea86b69d3310d42234c3d98762f9c0ad8c3c9d2f16b42fb4c75806e01b2621c085010e31d4621816318153a5627282729d2718d42db4e918ca63a3e311849c8c9319243294e8d839e3922745c48b093d39e6296831f1cf13a26045808909ad16c60a185b09d0f058c0ac8c149aa335443324e8590261112741c61f0a82143c24f4e81804e04c273fc28d037607e273ec289036608540fc4e7b923224241b888f88a17142c289844e9cf308bc6ff41c18382070c2904e77810209ec2b04e75836608640fc4e73862e053a738c0f301a139be1458349067939b624584a08f4339b43b183730f4139b61bb836f0efd30e61e383c517e90e2e61c838a9cd7136c26f83ba8adb03d40738bfa8aaf15b42ab80929cd30a2c19e40918aaa0242733c089051e0342732c4df09a9398e07e810117d10f6e1ed80a709ca10aa730c1111ab104ae02e812a9cbf01640194e5d819e031c72dc1f9003a01e272cc4fb0549395e08581309cab100c1ca438587fe0e12729c317051e0cf2728c3170b89393e13682c981d2029a160c2c9018a0b02726c47701420612725c6231c93122424f4e478866111a722c6290c39390e30f849e8a5f14bc6ccc4891b310416082814e9c7f15c43084e3d89ba14d21c2c35f072d0dee1bd801f070938ee14d84151b87194c2a18500902f03ac05348138bea1952401c5ef0c3e127428984448ff3194c31a84cc8fdb08fc18c47c58c2211fa3d3cd510c091e1e317865e8ebb0aa46e14737823205aa373c59d04b90f3e1e787f88d2f0ad41a54575847e13521e7c8030a6a01fc041807d0aea1a5c23a84770f8a1fb43d38e310c0e17841e745758dce1d7419381690aea15e42f087370fda14ac2984737810601f423987a7079f0f3c20687868dcf1b9c19887368dcf200c03f808300fa204c18f83210dce1a5c23a84770f8a1fb43d38e310c0e178471c83cf102e101471bc2b50a11204e296807f010215162a2830e9007200c40b8e3709ba139431788130a5238f432f48039c7638fc71c87a709be204c71a88029c73020c03e8e389c7f200c2f2859d00fa020471a881309c21b9c71f8e4183aa097271fc4e11c7b0ca43734e358106020471a4e3b810601f431b86350bc638ec27384df0dce204c29483290ca538ee3d38e3988220f3a0b4c07f00fa0c9c0ca81689c6f020c04084dd1006204c71ac48b099938ce27085349c6310d422f400b80be173c2e58d6b1b2e002c0f64e2f81060fd430c4e2d810a039c0684d3188ee34c40688085030138ae23984709c07065c70180909b930e346e480709c53100c235847c9c4f03d42b34e258922134a711c03d07360e3461ccdc900dd30ce61c84a91865388602380a49c3f139c1f34e1981de013470c4591849a06bc2c84e1d8586033c2144ddd893237721b1c49b0a410d861b183610a4135961058d649c3718e430284589c33089c03c4db1835a36bc6b881ea98a30ba46284c9d81ee36c264ccc9d095232620bcc1790a69385e26f84d89c2b006403c4e1389ba135a708c06501a1383e27282749c1b0a2c32b4e0b89c63412704c4e30a69381e2de858c8207040c0984e0580b20df20ccc1990126380e2a9857c9c0335cc1c04dff8a8a0c2a6fec2f70a4115a61798d7d0ad207c26fdc4dd09b137e6201838e9bef0bcc6be4df5859e0c2a6f9c03103c137c628185349bdf0d5c1c74d778c3235da6ddc6191b7537b626c849903c537ae2a580709bd30d3c1c64de7819e0cf26f2c4e104e1375e2e085308b2309ec2c882329b7f137c27189489b6f0bcc6dacd650ad235f26c4c5ff0c9d360e6a184589aff039403c4d7586120cfc19e4d7386ba0d6c2904d6780da35cc6be4ced814e19b61ef85348cd735ac2a7806c8cd303d421346678bc6195205fc067017d198e00f8dd68cbb017c6b3465b80be36221c8c069072114f61f9853c8a73018429c46598312360a2aec0690ab919460348d7e8c9706246db4641831235d231fc3ef1b7d025603e809480e3016c038406d80b601b2037c05b00dd133629484cc899714a4265445d8a56117222cc52b08b107ae02f81ea84670204119414780fe051a1c6c0610719024603e8090875f020c1d7438b80c20e2a0f7c05f03dd07b602f81ec83e3017c0f8412d80ba04b21d6c08307590ec604183b0812701f40494235810208d2185c52d0615117e295845e88b714ac22d43118a5a0c42187c52d061d0c36296830c8c7b0c9467646398cb219422fec6590bf9)) (q (ReplayFast.packedGroup 6 0x1b3425d86bf0f1e1f3c40587e5081a0dcc21987ab088e17cc31186770dda139c29a847308f91b3618381150d9a1dfc40087df0ce61ef2366c3070272045437e86d50ed21e3c3b7878509821a5c21984470d4a1b342f981cf1c951b561838139022a129c37e8449004a005c1c0806900c6008c38087c30f5a1f3c1c484c10d2e1aa40ef86d5039e332c1cf8bbc8e03129c2068373089a17cc2f686231a721c043c4c48909391c662198d208e031f8c3d284331a42129c20280cd0dc216bc40844498eee1edc3f887ff06e612ec3ec87f70866348469d84488dfb129c183811500d2019c37e87770f6e1fc41b987d9086611242f985ed0c4634e424e8d21090e12e43fb46fd804a005c1c08115080a01a4033841508221da43bf87630ede391c2f986230a861a7c35f81d1093e121c25c469f8efe13e4066806700c61e142618e49038e08a414984ff09d61e242d7c42f08f90c1e18384a7004a005c2d783810ff919fe40a87e50ce710cc6908d3b1c8d16be183806500c61ddc3b4813f0ede06346a94307867e129c03280630ce604fc0d183070cfe129c0348067073a0e7c3e48cd4860f00e406e806900ca009400b820b00da15342d7830705e60e0433f839d073e31a233fc67f0ed119ce03280630ce61da409f81a30cff046433f467380ca018c09f81a30d3e01940318025002e19cc1c08b968ce71a7c37e80cd066611f40338063004a005c33982f3178a352c1be46738ce6046438046fd894e019c03280630f921a7c5cb8bc505e60ccc386840d082a1bf427187188d3f129c034806700ca018c1cc8b99178e0bcc199869e8ffb01a43fe8b89873a0e7c62947fd80d2018c3ebcb8b07322e2238cc06500c61f3c38c880b06e60bcc5cb46bf897e12ec35f47cd882a1c623e4c025002e0e0235fc6a5082a1afa3cfc34f1c451c5e0e887548e2711d429a47079a76111234fc70106e61c4a253c0cd08fa030c253842d084e140c6a544a7819a11f4034806700ca009400b87070d3e0ccc19b82fd0596147425c87170f3e13041c084a70ede1da43a0871d0f0a1dfc219852d06361f062918686894f1f0425387f70f861e5440047c18fb21eb43ef87958da61f12253c06907122dc46748ce5094e1e8421987cf0f7a13ac1b887c9085e1e523d0c5231b1234823cfc79f0f421ac435686a90d721ec62198d2108fe34e430747a180c6005c0118203041607845e0471780ce336c38b87b10f3f1a9418287408e0f01a40338063004a005c3838cdb19b22f2438b879f06021a9238bc06700c62f240348cd9004a005c25f84c10702335c1cd87850ed21e3c3d084eb085e1e22383c06900ca018c012801705e62e746378c73041612a41c08c6d07361a9425f87848d3f018c01280170df21c1c38087c10f9a0e2438b84bf0d3e1c4c1c0820b06e62f623e6c7010df201a401280170e260e041b98ce48f831be43d8c06900ce018c012801719b22f243cfc39b0702335a3ccc54d0b9a0e746c5479784fa197229cc53903d91dc628d851f03891cf623a81848e7306b439ac28503d91cc66f585e88e530d641dd471188d63562384c1bf03ed1c161b385208deb11b468846f18b72182422d46e980ce07e401480d08dcb14ac16881431a7d1b861b986db8916127236cc37109391b4e1b988028887144c22184a08ce30cb433846cf8a6606040bf804f014d1a861dc83e68d17122424e83cd0cf7178c3124671811e194c2f083d2852f0c940e7829704bd191e0808e9f0985114631086468707188424f422d8a821444223410187061b2437a80cb0182022c042807b005600640448029010e19c4228867b0e721a2c2608e890e6a077c3508721072e01e439e81cf03d232ec65c8c1d196a31fc5db83f3071208b40c5810101aa04aa345c67b0e721b24345873f0e62032c060808501121c84216841505e63344613825104aa334c1118cbc8d171cd439f86c90192030400c80290d420b0c0ef8299039e07a465b467b8e621b2406580c90182006401484bf09761a84390873f058610b439a81df0532073c20a8cc888a30e0c39483830dea149c33d81a3010a021c0be81150e4a10cc228467b870619ec37a85270ce21b24740872508661a2c08a84519c8e17b469c84508d170214044868b02322f9c61f825106923102345c085010e300434546c58a4a123467e468f99ae0bcc6364677839e128a1c1c3830cee14b436d87dd0f620c7c04280870d1e355c21a818d0fae11d40c0468f810a021c6ab8655031a17d40be8115088d19de1c1868f070619dc75886711d02021401580190db61ec43b886c50f32023c1b7837d0d9d1b1623986c48d9f300c1798c228d17021c0428bff18860bcc62d8c3a8d0f122467e46838d0630241e28c028d070f1c1e48c6c87070e0c065847d010a021c23a8ea687070e0c7584671819200a40fb84bf03f90e0e33b852d0d0e1b1434186e10ce21b4c1c1832108223552341c6c501960304042802b0032109c1be86830d161eec3cb876d011e103461883710f811a0e362831f0a5a1a0a362c0cb0182022c042802b00320e041f183e70a0610b2349c36f1d091a1e33b852705a214b4042802b00320224299847306fa1a1c3bd86e10d261eec3cf836f011e10cc7578c29045e1ff21c1c0cb019200ac00c80290db21b4c37884c109761b941c181f70d3a) (q (ReplayFast.packedGroup 6 0x1176259873487b7011c6bf42eb851a33ea056c0ad09ba0bac406859700fa020c04084e10dde0ca40ea825d08ba166a187c4a90a710916289845e816f01fc040830e815b0bac2cb808300fa020426780ad07b6201c0ea825d0b36178c1e883710f1502b617584cf00fa020429480ad016e09140e385310dce120a122c0810106330c03e8c2b0b2e17941e182450156013c62842458106020403f8c8f00fa30ac0b88c50816f02b41758667099e179429b86b5018a09141238031036a141403f808300fa02dc18b8c12816f031c03f808301ca0c5c6438c83016e1a6c25e83cf072e326235ac2eb099e179429b80ad0cce1ad437685050d9e1b1c0ee46cf80fa020c61086ed185e080434d86c780fa020c25e83cf1caa30ca35ac5970786029c00e86988d371ad40ea869a816f02dc5df8209198d02de100820517a502b61758597099e179429483c3015a003400080b700fe020c03e808108020ef41df8031003e0d641af846d03c61a646068c811916323405388171c9e03946488c8917460e6410780710a8e171c1c6848d0ff11a6614782448ccf165c26785e5078613a231bc4031bdd179629484e5101a1e1c71a44cf86520f6c241c597010601f424186e31c6a18dc2f187ac8907165c041807d09ca203471a863708bb178c1e883710f210f6e40d84e50dd50bae2cb853300fe020c04086d105d6133c22e87ef0f56178430a85e506521e1436386eb029a1b7c2088483031a06041338097013a323c648840107b517963d585e10bca15e4368807f0106133c22e87ef0cce1a6436f86150da2165c1e1807f00fa10442418653031a1cec36b8b590d9e03ac5af46678da201fc03e816b02321f2a303c41108fd133e36885970f52181a175c597010601f404084e105d6199c29584cf0dba1fac3d981d506ee097439783d0899f0bac33384cf0da2020c040846d16d61eac18b86c68e5f16742f246d78da2165c0a686c70f490bae27083290dae1b44175872e8f5b0f441bb86d68ccf199c3d5c5970da21e9239dc4e100fe01f4040852b0a5a1fbc39d814d16b6099c5ac47a98bc21e92267c07f010602045ae84cf16b51e9671c86de8d8f17942f0859d0d8d1b2e19183290d951b1e3d186c709c21cea3d1c52d063a194a363c7a3063a0ca436347a38ca614b403e80810e663904363478586560ca434c84e10cdd1d4e1948e408e5f1cbc37142eb8b2e020c03e837707a2177c2f086210be21134222851108860bac329472f89c2201a36fc597010601f404087fb09c21b7c3f9832903aa09742cd85e307a20dc43bc46d18da20c741918597010602043c284cd0c6e178c71c831d06461d4c198872e8f0b122c39983310ead1b462cb86d11c6a14a432985e11c721fca368c5290f0d165e2cb807d01021e8c27384e309be1b8c4068807065214a4368825b05361d5c3c3852900fe020c04084cd0a2a197c2d0831106621cca368c52919f118d60e8849e8b2f165c31a84e109be1b4231ac5970f0a139c31a86ea8f1f14040c6829306951e163d486358a5238d424586330c6a188432982e5093d165e03e808103aa0ca412e85970b3a188424f850f0a611b36016801b03c115ae36681ee81fb39ac26a403985e6082c07e80390ad635b405c80af0cd719ac0f8456b8072082c2b58d271ad615340f880b100d91dfe28f82fc842b08546ad45398d9a14e23bbc1ad040607aa3b7c055023d1da61bb8e6c8ec70c641308d2a8ec32ac408c887281230ddc1b988f6806f00dc048475b8946114427f471182261c423aac0e51c41076e111826103b51d461a883c5075914de0dd853681230354048806c88df044c2378d588e97036403643b789be125c1db84d28e8b1d140e681d110711d1640e81d510551d060d981fc8e6b146c10e81bf0e5b0a240fc471d89521cd238bc47703091c3621a8444833317bc3088484807f00fc0cc467f835a19fa383c45708f91c0623681508b2b08c42ca8e768dfb0bbc72946f981ae380a376c07d0106309235fc4410a4106660b181988d732eb45d98399175d1ace1cc8b9c8257036c104827d0c3204ac2a3800300d91ac60d8865c8d5b0a046c246a9840a36c2352c4e50a6919fe10087968a1b2f8c1e48b80894f32a41ce8caa8893112463c815f183111260b1815918210c1e28b850d089d0c0e1dc84d285970b2c5c38b7302b62e12165c2cb16f2057c5d042cb82c605645bb402583aa128a00bc303094e0c1c25f84c10596112400b84150f6e1f643f8869f0fed005e0128017070201a403380650f9e202c40a87e506e60e2463482f319a911263e6870c85970c1c25f830300ce019417e82cb05a611243db87d90fe21fdc3968433091214b43d04449894e0c0c18384c1097e10543e7880b102a1f94224867f06e6122431282e909410c1e1818307094e01a4012801700461a9418287510e8a1d2c20a876109760e043aa81e10e2e1d6c1b9838919951a9618184a70d621aa435f86b30d5a1ae434fc37308661c1c6904303860e129c37686f90e821ddc3b4876f08921894326869f06061a9234fc777080a009400b84bf09821e3c1c084110d3e1d8a376c06500ce0bf416983070e821ddc38e83230a5a1da43b784490ca91b566a6844c8d9b004c0028dc88893019403185f50c2e391c2408115031a04fa183c307022a129c37e8449019a) (ReplayFast.packedGroup 6 0x178c68284e3066e053431a86e10dbe2a4a370c98d0f7a0c8c3f981d51346260433286210dc2263a3f9c98d0646199431082ff1412273c736837313c91ef654c881512dd18d619b85e3029a18d43de832312ca1fcc362897a8fe70c8c71d88388f7b321c52a8a9112d2105419485410c8a370c27e829909d623bc25f8a8e8c6b1ef43f9896d064618d4362c4151aa918d64bb897f129614ac24582cd0cca188431a8973115610d436284bf12f91fce14d81d506461fcc20a850113aa370a3f9c8151b651ef64af81d50652321c40a8d250fe61ef234cc3730e1905366828477029a11ec34c851f1c56022c1eb8339030227d600b81a101a12756322850f1c8525b629585291331257e4b6895f12c111462288500931b14ac2948b4092cb14ac2948b388f2b10543ca495f92ca25744b4885586e610d461047bd9afe29ba34cc47708f632a434c831900460a3c3de480d880211f23c5c0310881178e19883370f1627f43c585e3066e14a442a8a6b0646257c2068d548fb30754724478b8bc60cdc3c587d9101a29bc621898d13aa10341b889f508ea14d4274837b1be22dba4c6c33713192036295880d18862636332862113aa0dc4012898c901b298c4b68c4306e2075469247d99b6629623c5c5e3066e14a43c5880d14060dc419187d90cc92036294880d0cca18846ad83711cda07544b0478b8bc620544b946db85fe27122f1c37b0bc61b6c57b8ad9188610341b78bb31b162ce236dc5e30db60cdc2948a8319a20c8c32f8d390f1611d46aa8535081a13a457784bb0866348457a4cd1866e20e2541c83919a2257e17f89d28db725a45488d89065214a46aa45e386f60cdc2f18a830db630044af8c4313aa10344fa8d8b88ea363a4afc3371b651b6e19b86db0a520c8c33286210dc11b6e29483230cca18844af83770db52a0e19b85e306f6362c6008a8314b2298c6218475081a363e29a8d5509d2140c5b74d8b8a52363c1b98d5b1b620ca46c54db192c610cc6104d8f902a25722f1c5e31b1e30046d84db385fe27326c7cd8f06e636c61918bb29b1f10d41918d0312bf0bfc4df45e38bc630046218bb28bc7178c525895f06e60ca45d94d8b83aa202e40586648bc733441d585e312b93626530840d14a9361617f89d89aff29ac40a89609ab7298440a895e9a9b350c30e4d4586ee1c3469fc6d7094534ee1bb8c209a570bfc4764b878a522e1a326c64d08fd33fe14d829911cd192614d864899f733fc6644cf99a86116a4f3c36f081a353c386492193ce0c04490491593b60c0448a464d8c2e1932674c411081a2ada629cc5314cd190e3148642845b11fc30885ef04590ef620083bc99b704540bf4cd386de34ba668c43507560f361b7840d088a0f342f085f2999310d422d4cc7803a3742661c3290532370a65dc29b1b8532d62198e849953021c01486988f8b1f146d143bf88020efa64cce57027d3246063847c99170b6416d80329913105467a4c878a5614a45414c8387ce3206075842c98ff033c23e49678646259a63cc7c519e1316e02e8d8e98a70bfc4ed445f8282117a3dec7bd01a131460ea83291a492ece2958bb298870c8c194896c98830ca44b549678652259a61fc1d503a222ca61ec51505d930ee24a85209863013c07480a28d331a6418c4c2f881a11fa614c1d511612476180891c9847139471b49f585fe27d2610cc190db530761b986e118333aac312479986de1e62608c1d503a222a2419c32306560ca44194c0382ea09d2600c37706e62a9a5ffc3771d092f4e1b98444977f0c8c32a4bb3886a3a125d6c37710052056194881497470b8467e45e38652178a5c3c3250ca92e160e880908e6b1cd454845e38a52178a3fec7fd0c492dae00e8da093fb27f45484b5f859a149429d47bd81321ef25adc08d02d92d66156834a942b13044734a0385fe27424eac2ff13a927f617f8a0290ab295441cc2ff1391206e33d86da8ed3014405545e386ee195433286a10bc618841e882550ed11c161b28704902f12ec56b481583aa1f92409c3771023122c2948e90901b0c8c1948960901718843b448018b5a0bb23ffc0510149112e31286270b5a17d4176851708951ff62fa844c8ff707447244667881a199a3fcc81308991fde1bb8d2e8fe70dcc52c47f1886a10cc58e47e58a52122c69147e386560c7433c47df805e0f023ecc6210db51f3e191831d14151f3618e8a148f830b3c3e047c58c061f123e4c01f03c11f0e15782768f7b06840c046d78bea1892122c65f0dae350c12247b781ea10b23d6c19502d91eae2448e908f530cac19188668f4b1e9418282ff119d1e9647a830113791e6621a8e311a8a11123c8c05907011e2e17f89f28f0f0bfc4f14785832a355a307cd430c1d1d4621085088e772a4c18289428e6b0c144a0472f9bae0d1a377c38909551bb608c8e468dd70dcc69746e7871e12e20ccc119032a066472346e385fe27f236fc2ff14091b7618e832b10a91b5e29487f88da3065433046cf870618ca363c1bb051a092235ac31d0656214a2a2c31d0a891a86294848b0ff115162968544807f035c01f469b81ba1e62345c20b1ba9199e1b8868a8bcb038c72c459b84fa36ca29ec0dd0a79059e19081668b2f11cc350455d851639c20edc05903b5133e1f68750890703bc2ae409581aa025205bc31d016d)))) (q (q (ReplayFast.packedGroup 6 0x1d2a1f9c1f10cb635ec0008ec0840308041048bed16e60f560768ddf17f503b610383d116e60a142548d1301da04dc5f58be7068a0bcc2f28d2903e10f46071828504120d561ce830e869b0fcc1f78bf917f6022c2b3424f8b362f9a009c3ef06aa18ec2ec85cb0bce0e346e5834d00260d3c1e1824f17e90d5613f84fb07de13d2127c401011609fc27d83ef0e520ef423684c517d238140c3818b17da2fac5f3824f17de12a410084f11c0e07b2127c06509f6038c14882fb01a203b45b9821307aa16441468bf0801b003413f84fb01c60fbc03085631b7616f42798353069e0d54009800d01c60fbc0308b5707a217742f0862f0ca613341278d87063616526e7c2171b9d14de5f983d584fe038c0ff839d061e2fbc27d83ef04322fb401d80710a8e153c2ec85a50542092c1268bf10a6e1314279437f82820dfc09b8b7286ff0e6c1ce8bf517f60ff4098847d003600bc087837f07aa38aa77bcd7300653bd604b81849de703441fe85089de30c8c18e8a0c9ddf03640cb495586460ca418e895487c311dc1f04c599dde31641e48bfa9ddf0f2c1e28bf88e6303743988e389ddb06cc0f04eeb841601ca774c057023d38e61e28e389dcf013403c4ee5864e1b42771cb1f07760b7429047a7886a1e9c22c4ee18222053a76fcc1111dd3b76193831b10a13b6e3b08e469db3007401883809daf06540b342b19c1e0ac476946c9863a0ca43644e0f810a022470742b1803200a415881e08e5f0c6c3974ed5811602247514ed3810a022474a4ed183463b441a54c47810a0064044802903c209ba224c449188d3b4619882af0201385606481010679321e0608e1485a70b4c6434ecf8b42372216ec031005e0b72766c4e71a093b2e25c8d1d09a5367e6cf819e8aab0f6c09f40958aaa0252764c3b309a53b1e74f81009d8b06b410281ee9be701646f98380987f30fc4cd81cd126d35be6b7849c9d872abc08c88709d83151c0364ebf8aa6024a6b0c0e31ac10c46167822f06213af62708ebb8922135275cc4b91d720bd42904eb985221c2275bc36508d20f0212cc31f04b106fe0df829105ea07da228c211042611442514eb588023892755c05b1d553abe456829d131d3aae02e8061173136460c581871721336e299818098ef3a041078d90989b14cc1394047808e336a132c26505811b8e21a848b06ee12741d586e2989734bc2198d3c982f124434d430f87ee0c3a607c3fb07290916294824482c7058c0af8159182d058e607816318ed311e6238bf6988b31140ad8c4a988f31340ad8c469d4f07440e689508f1b131c3c64e8180763a02750c03b00dd07060e082428e5310043944e91838217126c8cd91053d367e6cf806c9d03083c0364e77821e04c2736c2d106193036040807f1819358613f8d610bc939ae018802f05ba35ca6b1c08104f609346b14e598082024a676c05319d90a360dd828d03ed393e0778289058d002e005838d001a004c32e4e4b89ca09c2721c3b91c5538ee14985009c730fb420f4e3780b2078a71ac51b08e20d9c1de4e2388020eea710c22b1681372e0718dca8d3b0224042826f0d3935961798d648acf03c40318566848f022414680d08387091c12181c309a5387e0788a829c070e245b842b18562078a6fac5231d5937ae2f785d29baf12442ba4dd5828237226d1c1431b453746352814c9b930b3c18e830c9b6704642264db18a3a0bf2501c52d059e14ea2bac4e10ae9179613f85e48b370bcc2cd469b89ba13522cbc0a114050f9626f859687c70f9429983e28c970e7c01e806e871716242a6806d000a07b2008c69b073a349c325801100060e2a153c2b3054e03426c7c32505360d1a6c5c52d064215026c4c33501a135fe0ca84809ab7135467cc2eb0971338e042808b07cd338609782fc99b703940534cb5827a061264ccc9902f932a60d2834a991701dc07c4259845e0962643c08701120c621acc08b06b131a62198ab89887030406482be970b033c5c24c29850e090a5eac22f06152e5e14582be970b031c15f435986b200ca5a0c31d1be92ce61478248963f0d941dd49cf8a3e14744e743b5876a0f8257bcbd519c20e6c6714a9985aa1482545c10f0a410b5616a82d700652a0e1fe84268257017c0954a63881a1212084c13b02f9041e08381090a41280e23b8e1e93530b3c16689a893fb31b45cb839d18d1275672b817e939f0da464549a3886a10cc58f4997886a10cc53946ef89d61bba4c8c2ff13c9202e0ea880a931b33e432f46358c6a097a4b7c37706e62a7a129c4eb04a525b628b845a8c630ea422c42579a863322129c2530a82197c3f286450c5e13fc12686e084a7095c322861f0c623a2c12986e08b2b09ec2ca4967831a050423b8cda901714a44054297811a0a5a327c527059a193a4a7c37706e62aa2274c37709d11b8e6c1861c829b0cc40a645e3860a24da0a6c5e3029a1b8c19b89f88dc705342f182ff150d053619885e3029a2a2c2f1814d066e1b8a274c3731541053619885e30a52122c0a6833712da20544cb894f1322259c21a87f30cc9053619885e312ce11d419b8535029a13a4260896d10222e143f2496d93ba0bfc534495f83a230a241cc37719691fce16685270c711ef60a0817e8d9f175c3124257891613fc12782570d9e1b8624584ca8c6b167431345e38662) (ReplayFast.packedGroup 6 0xb40fe80b117ee02e625b8520816300b45fe81f70162087c5b983fd17f6176429b40b1805a07dc058821f16e502c6013802101a2034c0168bfd07ee01840fb81ff02162fa403f806f0162357c01d821917d902c6013802101a2061c5f5856d1ce214da037cbfd0b9a164c13c802d050609fc5f88bf300de1764058821d03f102c671281f509ba1384132832f048501be13f8bf30b2609e401685d90b9a0a0c5f884d104fe2fcc0378bf70b2602f405c80b104f203ec01682ef05ae0bec2908be7087e044c5f4821b094a07d431d8b7301be0d345fd463b8f3e35b45fa8d271a12076c2a68bfb17da0e74750421b83f239f40ff821b17da2dcc01d8d6680df01bc5fc83ff0c1b00bc1c7406f8b9a164c01683a900de2ff4141827f17e22fcc2e284e108ba134a037c06f16e6100c0138d6117f901be017806f1a0e2fea037c0b90c1a164c17d8be705de03ec6b68d270a9a0b5c5fe85cd0b26006c016828317e208fc03781e30cb118362c98279005a12d40fe45cd8b2609e40168bfd04fe2fcc2e685d9843a07da2e6c59317fa0a0c5f883370d8d164e2e68bee8a9700c41c944f787e20fdc1fa8bfb17ee2fe4045865080df004c3258bf51ae601bc1ce8bf7096a0e4a119cbef17ee06b438e85891a4e161c1fb828500be04f45f580df17f6004c09b863b17ce365c1798c7683570a2410e82c307de10040388bf91b7a173c30681ab17e20a0c26384f6835710045fc8dbd0ba215441ce801304c23a845f64071802612942ec8b73073a166c5f78289043a39f473f86e903f20b0c5f68bf1080206ac125803b17fa2fe414184c70466164c2a5821100e1176609e822717d6321c10b8bf9080237042ec4483890630e61068bec8907344c0628e75040e2fba06fc3ed17ee04f45f583fd01e218ec2168ddf0a0e2fb45f9820d027a2fac2838bf301be2ff413f83f71bbe2fb427c80f100c2018c2418bef048e2fc4040824d1b35120e2838bf317fa09fc6ef8bed01e204f45f58345035a037c38e85870b4630e415243ed9bf20d5c1af8d63003e120c5f9835f17f2020c5fd83ed0b2a04f45f580df1caa18ec25a8bfd17de13ec02f8619068a081c6ce4d638806387c23e8de309c611cc1f34d6184f209fc3808bf28027037407080129877082c29c40db81be036c009c01317d50e561ca8bf68f2f12d40fc465980762fb20f9c1f317d5172613082c283e70634090c121027d06f66f78bf48247197430c80051d81008e0dd8bf1010206cc5f681f317ce1e5c14881ab094a2ff41fb8023037a2fe40918bfb0ada03dc5f58bf3041e19620dec0c7037606f424a8031187603f623480fd1d6d008e5f68be7035600a4011801d01a20ff42008bfb17f2048c29ec07916e5048e1a98061007636f429e85c9024600523cbc1bb0f2e2fc2110c3ef04422fbc14884a51ac2087c72d4d61894a08845f7813d17d603840c4806101de2fcc1a28d6317e201dc73f42218b3606b409e8beb01c206240f785891ac208842e6c28517f90e2e0ff8203041a321c5f78bf3052203bc2378079003a07e4252834d0ace2fea1a6c45d05ea148470c8bf5069e0a441a680ef027a2fac6438063042e0e645fc838d0b9a349c1c58e4f057e10043ae4d61827a2fac070818916ae349c2c08d7d032e0cac74e4d298b12161c6938d9718ef00246b64c3989f213ec2168bfa95170bec098810d15151e5e1418bfc846309ec1268c771aea08c2394c4b51cba0e5a380c06301de0342267c0f717f6034c0638bf50c96151c2e18707099d19ae5f98213031a01ac07c80d30e963a0401a800517da01943cb8bef036608640f040b38e5204dc5b980b3017a0fac38082f985de37bc607838f17ea12941b0803d05f22fbc105866a850309f41408bf31b8e2fc2394c72917f52dae68e8bf88e5b15b4394c3f117f91c065fb85dd87ee2ff22cfc70117d10a8e6b98e5e842f01841f6808301c2085c1cc8bf5009a38645f985950c7618642bd859f033a10541a282a50546081c106824b17de373c5f6421781c201841f680830bba2fcc2ca82170c76365a358c4fb17f917762ee863b831204dc5f345dd9c3230e45fa80e106a601841f680830bba0e342e485cb0bb617a46cb83af1c7213b45fe45dd880a0ea470c83e3187203bc11384a51a2601e447b8bed003a080c3968bee842f0fb41a985cb071a085c0c4818717ce2fa472b82fb0bb32fbc2cdc4a917f9085e2ca83ed06a6172c1c684a501c2018404186190ab615ec2cf85db0b362fb4689819d018a031c1a2821708fa2fbc22b8207075a1044152459b80c2020c1f68345041a35845fe459584fe2ff20cec3450339038e5f9820f01c609fc29b84fb1cfe0a841268bf0842f06cc10b81f88ac7037403844f3873a004e09e8b72801b0e7431f8dbd001a004c5fc446f84362dac03c438b85de0d241978beb08de06247318d6c844311ac5f8808907162dcc19f834517e60a2c07784f317d201fc32d865d05e606b45f38bed1c2208841308b8489e703bc145846b17e2018c04380d11ca60bbc32d8083098b10045fc446b81021ac21c5c05f098a0e2c1f9808100fe0cfc1778bf11ca62fa2032c0590312061c5f38be907fa0194043810b08fa395c23582f71a3e3bda1c5c38b0b021a2c0cb8be702ae1314040807f17e22fa40858e72898b186432e8547000a)) (q (ReplayFast.packedGroup 6 0xa2c068401380262fb406f8bf117e6018c0898197019a01a41d4828b01a21aec25884db17fa131c35e411397e6100c06640df832e037c5fd8bf3019a01a40048b731b8a044c0ed83ff09f22fd45fc803d073e1cc2009c0df17f62fcc0318012832f037c5fd8bf300c607fc111821d17da2fbc009c0130a8e35ec39c8bfc802700245b980131b5d037e5f985071a16033606f8507019a10b206fc0cd17ee018c5fd80df17f2065c5f880891b822fbc0048b731b7a17442a8839d00263baa0cbc22b01be2fe45fb800916e62fec1ce80cd032e2fbc22e8dc109b61e345fe419780c600245b98dbd0b9e35ac10586ac82270a1c2e440df819a022c6e08bef17f6065c5fb40cd97ee018c06783eb01be033464e82c717f613e4262800916e60e740098dbd0b9617a471c841f17ea0f0c1bd40cd82262fbc0668bfb032f2ff40048b73050a082c0048b7300260d52089cbfd02260ad40048b73019a06ac5fd411380c6037c067800916e60b0c2838bfb022607745f6803b00e2151c2e38dbd0989044e004811316e5052e0048242822708440ee8bec819b033c06680cb0cad037e06780cd019600245b981ff044608745f68bef00762ff439c8d7b0a8e01c432b8bfa80e30e742b1406380c62fbc06f840300e103b6202839f18b21cc41a8856309d6151c2e183ae80e31294145807081bf166c5fb407180d20344015839680c7129410e80630ab22fea031c4a5043a39fc5f88bfd05121ba40318bf700122dcc22e839d00e210046fd8bf9098e00245b98e7d17da0874108890480c70a2407d405d849a0a82004c13d17d604dc5f3805d0312037c5fd801300c607fc113821f044a2fcc5f78bed0b2a0d1417987770b12161c6b58d270b02168c6b680ed054a0024205856080c72ff40a58bf307da2fdc06f8bfb00c62fbc1008112829704f45f580df17f6004c09b8be7031201740778bfd07e2345403c8bed003e052c5fb872917de0bcc1428d290eed052e06f8bfb026e2f9c1c38063071608ca076c0db0339018e10f813d17d6085c5fc8387026e2f9c0a585cb032e2fcc0318bf503ea129472e848301d9018e031800b009a3b9c1ac80c7036630e407641f587de0e646f4419787de38640778d1508de2fd45f682ef07320d3c1c582210719052e09b8be7043e04f45f5821717f2022c148814b17e61c04077846f1cba12941a6414b8afe04f45f5813717ce06241f780610026002c13f83451b2e065c03f81570b3d03b65fb813d17d607d45f780ed09522fb439c85870b46052a0fac13d17d6085c5fc808b09f609fc03183ef00c2004c10f81f50b4a04dc5f38189068a15843608b590d4507d609e81f482272fdc5f7811317da06b45fe83d10e3a2dcc2c3813d0b4607d65f5814b868a1792089c0ed17f903ee10e854b0f2d02fe5f88e7317d102f617986408163093c5b9406f851201bc5fb81f9094a2ff427b879f002603645fd8beb06923272037c2890f2d017e2708276804335645f4400b80be2fdc2ee800b0026036c5fd81f517e5002e02f8bf700162f9c05e8bef01622fa40378021004e02fc0c48beb027a2dcc5fe80fb1c4e2fec279820b061d03ee06280cf08fa0cd40a581a8817f002c5f380bd17de0bcc5fe800b17ce01bc07d855f00be2fdc05e8bef095202c45f4802f0102020c1e78bf117f2100423683c109a212e205ec291017a2dcc0588be9022600bc00d8021004e00b410f81f703f212cc54c40bd97fa02fc0588be90226044402f8bf7005a148425980bd03f1086e200846d08f902fe10d80b117d2017c5fb800b17ce017403780fb005e0084013802d17f6389c1fe8beb01a206240788b7308fa115c2368bf901060d4c2ad80bf0bb600f401d83ad17ea2fb41e18e0481632ff413c8bef00162f9c0c5807f00be2fdc03784a907ee0cbc1c88bf3016209945b9439185160cbe10d800b17ce09e45f782f3065d0dfe1fe847c84f3017c5fb802d0522086c1bf81f705de177413c437f86fe2fcc148821b00162f9c0c5807f00be2fdc02e806f17fa087c1fb821916e618645f685471d010dfe016837f043a36821bfc07f00162f9c0c5806f0522086c02f8bf703ea2fec1f780fb05de157a10dc021004e034c009821b01a10cbe02f8bf707ee09e60058be700fe062c07d806f0abd0996145828f17e62fc406d820908d507d601080271c1904be01e80130e62107c5fc83c30de9042e1798bee80bf100c306400b97fa002c02f828b17e5017e005805f05222fba02fc00b018a006c02f81ff041214f2058c0db095219fc1ea8bec80bf00bc0fa805f01b602c4005810b17d201fc087810d00de00bc2b08d6b019e0a3c5f881b10e3a09e2058c10b17d2061c09a8bea801700bc097800b071e2fda005cbfd04ca009c010812f01a2034c0588bef02162fa403784a907ee0cbc5f5818700150cbe069813d0ada13cc1878b72801701fc32d800b05de0dfa132c12f021e0434017826504f30e445fb4265804e04bc0588bef17fa08045f987010487082c5b9412f825e004c10dc3fd17f504be1f580b117de042c5f4806f025e061c5f5840307fa04f45fe8bf717f62dcc25484f3187504be200810b17d201fc03783eb01622fbc02f8bfd1b2e172c5fc840317ee12a41a9838d025e0dfa0fac3f107ee2fec6838bf6816304bc05840bd843a14da058c10f021a) (q (ReplayFast.packedGroup 6 0x4be24f85ab021504ae23d80d08247389426d84e105d5048624884950491044e12081c482170b3c18e82ec81f73aa472340f3845203b614881fc81c7059c71f848081bf182430186550c22059424040db8a5a1cba069c4df1a0903360ea861f0b4e30f424f40c383ba07842728da8817f253c55b837115d502ee06b80d5175502e60c48da4816b12242918518816716cc301896d061902c65ec83c717ad02963418c6a80db01b4038890c81230d841c7407385220cf2038ce7b00da0dbc480406f80ae3802036c0911cf501a61f4847307820f8a033c4cb1d260c2a032c37110360f4a031ccb11936056c61b405f809e029202ec3610725016e26f830280870ee4709403d87b237c201ac04301ae056c2ab8146804718d424f402189ce09da009c08b08020342008c2cf06560754188822f1c82057c176400d89d613f2005c2af069500264ea813e800f138411f84d8800b03ac051400180262f9c00481210002001c079859517e5000600380010e5a004c5f3800903e5000600380c3018200245b9800b00022fbc00281ff001a0bd4109821117e62fb40d9803500de2fd2006c1ff00262f9c00380d3018a00245b981f703f635745f6820f17e603dc07984b517f62fac5fb8023002100160098be7001a019400680690a9e16942a385c700262f9c0c58be900022fbc002803d17e6001c2b6802105ea016c5fb806317da01745f881bb062e394402f86c680bb001c06986b100b9018e003856d018a030c060800916e6002c0d9803517ea07d425281f90a6e2ff202dc01317ce062c5f48e551c5202e2010c007001a01a42a3858f00262f9c0c58be900022fbc002803d17e6034c062800916e6002c02d8bf100422fb410c8d5c80b739cc0d28e52804306bc118400d80022fbc002801317ce001c069800916e6016c6af80030076157c5f682ef004100160058081010601fc5f88bf917d206ec18b8e510d8e356427084670a6900060098be7029600145f681ad0002151c6bd82f303d500160a5801317ce001c069800916e6016c5ab806317e6003419f80010a8e15342a780670b0216945f5829f03123bbc30c832d00fe3a72000c14b000e034c0048b7300da01a4000800480cf35ec2b2801317ce001c0048b73001606946b28df7017d00360318bf30296004c5f3800700122dcc033800503122fac2b680690aa217ac038800d17ed01c6003801317ce06245f5856d03162fa40a580c3018200245b9800b1c5201c40398bf50d6204ba039c05906ae347c0194071800e004c5f3818917d615b40048b73073e18dc5fa4069800e004c5f3818917d615b4069800916e6192c0398bf509e618dc5fb400580c62fcc0a5801317ce001c06980c700122dcc02d86191b2e357c09585470b0e001403981ed071212941ca406780262f9c00380d300122dcc040807f016a2fc45f486fd0b15018e0098be7000e034c0048b7301e62fac0c4868a807b004c5f3800701e62fac0c480f717f6034c063800916e6016c30c8d5f0a8e00f40398bf5073a37bc5fb40218366001c0628020806b06cc1514021843207da009c00b0262004c17d8bee8027004c5fb859b00422fcc13e800916e608240098bf7001604c405982ef000e034c3cf853903e20fcc5fa839d1af602d42b685470cd62faa010c01317ee002c09880b305de001c069800916e603dc5fd839d05f62fbc10580730a8e35ec2cd856a8027001c063800916e604d46f7801301f2133c5b54013801604c400380d3018e030c0048b7305f2341c607828109262a2c5f74007806a2fdc201803517ee00245b9800717de004c5f380691cce2fc403385471af63592009c02117f6018c01a8bf70026001c5f7827d00122dcc104800b02620bbc03385471af607ac0f88005094a0e146868bf917ea03b45fe406780422fec01a8bf700122dcc009800717de08240de803d073e158a010c03517ee00842528c0e80cb06245f5402180ca2fe45fe803517ee0fec03480671cce2fc4263800717de06c4031801304fa00245b9820900161ab42c2858d1b26176c2de823509e20c2427c842907860ec422b81450041019e0328bf90106019c009800717de09f406d806517f2020c0048b7300b6018c01a8bf7041212946878bf5007a357a033c0630026001c5f7827d00122dcc10480db00b6048a032c03517ee0d7c6834063806a2fdc5fe83f516d500d600580350176018c0598130806b002c01a82ef00ca04c45f34065806a001c0854035800e2fbc01a8bfb0b3600245b98013041209f40f8858d0b7a019c06d8bfd0a720e6c5fa86a917da01945f58de109f213d2033c00717de166c009827d00122dcc10480db0016018c09882ef07e5018e009800717de002405840358026001c5f7800916e600361e88bfc800f0a44033801300122dcc0038bfb07f22fe4109800717f6019c00983a907fa091c0688bf117fa131c68b8bf101b613e4281859109ae2fb410c86bc800f004c149800916e6018c5fb80cd094a2ff429b827f09f6003410980db00122dcc0388035000e00ec31f8bed0b9e06cc2d281df04960a82006c00916e6151c2e3800c819b018c5fb8013052639d45f6800916e6083c01d80710a9e16940718bfc80bb09ec02e4063896a3952009cbf3019a004c5f78289096a03ea009c00916e6082c5f980cd00d2044c0098bf90116) (ReplayFast.packedGroup 6 0x2a7c50b8aa715362a8c2378289097e23dc24ac1d10fc9120e08a8d5088df101c18e8a1688b7005c6c482a71951101e05a840708b611bc556896f15960c74408446f88b611bc3718ab707562abc2088c79155511be22d80b5080e2ad46008435063a06cc742445b816a2b6456383ab15b62b3c2088c791579101e5128a2114321b8c50e43f5866626fa1b0c31b10210a2621a8288816b02d428d851f069e101c712812307ea0d8420186e6880f101c05a834f0a36116c29984d288b702d41a7845b1c66171421fc02d0f150d9e1a784d2816b0d9c29980b509223894688846e816b02d4203ca1715362a7c21a831d05132a8c552848903660b3c67e8523153902d61b3843f156e2ac455984c30eda2864556853303660a24526849508020ccc4e0840715560b442dd843701690a2600b831d0a6606cc32f86530b42188c2a18e49038e11e45578411051233d4149897304ee025c20382710802399a21fc43f06ee120c56487890c4a17d46978ab8890710fc24183771765120e1b3843f0906130c29987cf055e0d2c6a281c708f205e43e144b58a4a35ba249ca1d0926288a21fc36714420c745638435087e0ea41fd4495802e362415c834b034a11e221fc31d0a6606cc32f85a1080f388426b4367887e0ea4688840107760d9c2378407153e285c54d84351c6625c418f83fa88df148425c84bf037d101e00b8401011606cc2038a19156e0c74719897308de29346c484c305722abc1a58411031a1982237cab7036632ec6748aae880f06cc2038a1d158e2b244b787890c4238cc2378976880f0ea424a840706ee10d43868d830bd9101e20083bb06ce2b6c719897b080e29541998ee2892b2884511837709271e24233c6250bea1c3221fc43f1d4638cc22d8a1712e22a9418f84931545116e7518e330366116c7518467090628644b9831f1566124e0d9845889070ddc0d9870d0be617c43118789144625f4237c31f0cc911ae18f831b12b9119e510897b15b60c7c0d9845d8caa185c3038ace88270f44261440795ae0c7c0d98cbb0822150432285310b82104c20384350f021df40e28d8f19f6066c0c38d7688b728745638aad159225dc4b7831f0f55116632986230fb110fe7198e90887b10a418b8e428853137c1dc84d683f711cc68c41bb802e37720d9c1fb037614a452c84290a1e293c2058a4b14aa06cc52641e98dae1fda0ddc1e9066e10a429482ff139a270c18288bf097e27044e589c90376102c4df44298a5607ec52881e9066e1b6a20fc1d51d0619121d6c4971c4507ee19881e98a5a287c00b852d083e282c2948a25075a0ccc4d2852b143a137439084c1097611ec4698a23066a07a40fd82ad0a122d9c2b3821316a50eb62968529144a14ac50e840b0a5a28642968a21142e0eb4212837b06ee2dba20fc52d0a5228942958a1d14320c1446984bf1436288c51081bb142e102e2398dda87ff3b344ab411b8292046a1fdc52b1a010fe618b815287ef12fc03643f58922138467c84da816302c45be43f38736335a1f7c48d0ddd067e01d80b883370c840cb40af833e02bc0cd43ed873632b2030c4ff09d613b4030416782ce050c767856e87c3081c5dc43d98c3a189c2d0859d0b5a00421eac1430f890f4615c81a706950f2618f832110690f0656c8e7912f50eb61d68a170822289a1d6c40d082a28aa0afc32b0759056e1e0815f02b6313a1e0c00102b2306a12cc59d04b10ed618e8958876305f40a68d58875b36cc08c8242872b30d467383c919c90e4603e808318250e3603f8c5a869f11a42008b1e80c30d3c03083f71b290e2e21b8a6686bf10fc21e8032814b1a0c0528c07079631c21acc2110e950d5e44d8889112621d4308847f185e101420a88811146138c260889d105a0dcc37585f30c4619dc284883b056a0c1443243558a46074405a852f10010d46430885f10ba216c1a888650976219c20a83551a9e34ba1a8c85f10ba216c291838906ae219c260882110c60d441b98205891217cc31185d50c5a12841d1820509590d5e430885f10ba216c1c4841505f20d561b9886286a3217442d86eb10bd0d3652d8879032a2b52197cd91174206245c7432d89c2126411e84d486232a94574837315e90c3e24481d10941046e08d817c82ab05540be430982fa061423a8d5882ab1cf40aa430381ee10b217dc3770ffa302a17ccd2f1bd60e8217ac4890db10bae03b8228854b10dc3d042a3860226c2150c3731d590a7e74b8e98852b16d42f88e988513104428042879992183c6bf4281811a0f9a13fc4151dc909f6017801f023d09ee0a1843504f31bc47364265907e04644d341d783ae076401942539a5a3ba2127c0d518e909367708d37029d092651c811910b1091e2268e970215090e74b82ec84830c741958858846b04340984233840615a2118c31d0a81088636783a08247124409141af81a606ba10bc2b51c95083e26e8e24841301f460642018a52094a0fac32b0e6d07ce23983b483e307740f081b51899015602a81e283db147402e41eb852207ea0efc0c304ed076e23f8459080a0ea41f041c5852a13bc27f41bd8d9e33ba0ddc48903671fdc36b8c0a836311d46e841af9d9a05320d5c527071212240f484ac833b05146974197828626320b2c4351d32116c08a87bc829738ec1a5414785a216c20a2c6d70939))))) (q (q (q (ReplayFast.packedGroup 6 0x21cc0a0c1a30295045e0cb81b3052a045c55b8aa914b60c6c33285f10fee2b0a08bc295032e06cc17185410c22045c54d8607155d045e0d98295032e0b8c33285f1022e292c3fb8a4e822f065c14a80b508f606cc17186650be215043088457064a2a745508e471afe11fc6ab8869032211d40c68115036619942f88d2f0a62167432f85a1053a13ec0a0897103aa045c6e4803504bd050600b876502fe3bd40a080d11cda0cec4df43258fee181c55d42e386362934525818314a50a760d986650be234bc3fb84330a82191427f829d07ee1f045524295832e06cc56d8aa314aa0c6c22e4289863a065a143c661068a370a0cbc0b5032e09ec0cb84c111a628645108a1703a20ddc25186250bea1fdc50d427b88e638220cbca19144202d40d98a27032e285c2398d1912ae0ca40ea88151a4a289412bc36b085e0f9423d8c80832f287c0c1c3771006184430340df8866391c724852305c61a1a05ac0b501be060c70583330976095c13d8aad156221ac4e08ab30926065a13dc257016a037c0c18333050e130413d89c5060223f213dce0b04f60c0421a84c1104612ec0cb890284f7382c2608841117e12ec13d89ca850f13044808301099509ee0ae89c31296368c6a68e8c84af037c0c184c111a60c0419989a48307037c0c181db949a066e260830511f1060e06f818303b613040cd8a51060a23f20cdc4c1036610d40cd8a5510b6238c25d8119059e295c1aa8a4e8337130412b83050335095e26083051045076e50584c1060a234a0cdc143050e23fa0cbc4890a4a1b920c1c0b51c16037a0b2c3051201058621182bd0a11057600b8e9f056a138c34b81a70ea236220a3c0a10b2e060c1d4845e81c712446ad40df816a038c06f8a19063a2ab40d9833313820b440a389730cbe39e42d08ab51cda034c0a1886a828f0ccc4e0831d03663b340a340df81c602d40d980df02c20c74199815d158e2ae44e282cf0866149c3438ac9060212fc47e415d863a065c0ae831d036611dc0d1865f0caa350c2fa8164832f10d40d98acf032e354467d8d5712ce21ca0aec3c9086a0574168819b09be09ec0d9886d0a4e0fec3438541075238941ab419b8792066a0aec15d1081066e16881b3032e20d473c887682c306cc5108a1d12ae10d41948815144a137c50f865f0caa35445d98d430c2e04641b581db10a1037e07180b503663b3406f8161063a0eac766831d036610d40cb831d036621b4199865f0cca0fec42085a10fe60ea45a08487091608ac70b887682c32b1c18e876110e60b3c0a18295061905760d9819a81bf287c50e84351d9a21440d98a1b01be33ec6ab81591aa1037e06f8e991aa617b40ae825681bf058406f8cc881c702d40718aad14322ac4526831d051221ac766897303aa06cc182865311f2188c72484bf15650a2616781b30b61083e2d0830c81c702d4144830b01c60c945638acd14a225dc0ea81b30ca6205456584df041d0c96185832507832b6c52d898103aa06cc3298623060a392448384bf15bd0c9621a8325061606cc329862307820ffe4ae81d5102a127c7248a59090e295c26f8e251a3a356a1e0c3c10366194c2cc843505360fec65d83a9080a2ecc1b583e307eb02340ea825e878310d40d982cf060a22ac25f897d0d0e148c4ba4325861606cc1fd82cf0cbe0ea42d083c1064a2d02071c30b03663b3407183ab90de04646348d5081c70c2c76680e3086a0eac21a81b3032d0eae766830b0366216c18282cf104612fc43a86870a4621b2071ca550ec221cc567819501c5096612c8e8a864b08ac26f84d686170c6c23583211d9a216a144c1b31442287450584350616194c311830511a60c9408c88511d9a255c25f81d505110c960d98d5086173b7419283fe828f051c43542899c92288a107c5990c4618f424f822b090e135205ac0b5041e13141448aa7153e285c54d8aa307ea10d422284b50366101c292846e851302d410784c505122ab450c8ab50666270424983ab0366101c2334289816a083c26284cf06660c2c26883770366271425d8ac918d20a22268c3770dc6134419989cc89a310d40d9828909762b72267c1b3158e288456c84350756205c20384cb86662722203c48d080d131626e8e89075a0d847198c2308f20ff422d420f816a083c52584c1097b0c1447b425984b2189a222c4bb15490d8614781c3069e3a42107c0b5041e2ab41b08ab5143229342228493886e2aaa233c4bb1565111618d8d02880f0b442928e1a86c3286452683ad04560b3c18d81b31bfd083e05a8407041e0c2c222837715960d84528444586ee06cc21a86e314b20c6c742430b943a1b8c512420f86ee083c26083ad0456124c25e861d0c4a119c2d085f514a20c6c1858517088912f61bb8789094607444814407958e288452a84350636101c10784bc880f288452a831b158e10d420384bd9a062b62203cad7158e0eb411584070a462af2203c4dd1442295418d843503660b3c203830b090e16e426986090c610eb670983ad0d3512de18f8bd488df122c0d986390b6a11bc2638b40896b0b441fa446f836618e429d86330c3a1b84745822b045e071c10b8970841f005c26e8491041e305c75a8d110776399c25e84b91ab6007c15b8eed1b721422203c6391c3616d41d4830b0456384a144c48905a212d205ac0b5080e) (ReplayFast.packedGroup 6 0x26ba01fc03501b601c40d783390982059407f84730d4a11ec239832309c606cc33285310be21674030803f06d6338c068842307d20a5c12340ff898206bc19181b30cca18842f880ff0326208c25d81d11c9221d207fcac51d863a62038c0db03661304085832302ca199431085f100e21fec25d80fe80e3208c47b80711b65042e06d803502161c4c26e81b08217036c2608165006a06cc08583230cca12ec0c7812a821706cc06f810b08660c8c5ff84bc848f091c47d4017802e0d7a0ebc01703ad004e00b80128513005c7794281802e0a9a12fc0171b11097600b89ce84b7005c16a4257802e2d6210dc0171ccd083e00b855c8403005c3ae41e9802e38b20edc0171a61073e00b8e268377005c7064197802e0ab2068c01701a100ce00b80328327065419181ba832308fc1d640df8aea08fc28e8e1304360c6206dc1b301b6293455780df10d60c9c3c240df955e2adc01a81b3035e064454d40db8366036c06f885b02320cac32a85f51c8e293a06fc0db14a6296c52a8035035e060c52540db81b60c8c01a81b30326195433285f50c42037c0cb8195037706cc6ab419785fe0cdc4e340df864606cc1828823097e21b406f88748327334401a40db806a06bc0c981b3064619542fa833705fe036a0c9c035035e06cc56d8acf1546064620883231aa9042e54e8ac10dc62ae205ac1bb0ae900d605a8035021611ec199814b9d8e045e00b8d89034e2d62085c10b149a066c01a410b816a0644239837b0296065c0858117006a12ec0c9820f016a065c01a810b022e052c0c8847306f6130425d81930866080408582568327005c2398533022e11ec0d98e8908c2119423181931c26134c7488e67090e1d7428484050cd203ac0e78a4f0da221b20e7c1db1496216c1bb816305f506460a581970216045c01a80b5032213040f484bb039e2b0424a88fa839f10cc271811704ae29644718a57091630841b581fb12ba08bc0e78e8d0c3a189c317859d099a09741d4828084af0c14123c1b30866354408c882283d3065c01a810b022e052c0c884c103d2083e54e8813158107a621981e90403292c69d8a5883d310cc0d98e85060a01b20c8c14b032e042c08b8035016a11ec0d984dd1d12010c25d84c1032606445278a9d10da23ec1bb81951a4a08343974191822e06cc0c88017022e1d74284840503b6292c471885b06ee04640e8824683b710cc0d98ee51d0a0ddc434419395762a842748ad103d21e220a5cabd032e042c08b8433021606cc0a5410b806a02d423d84750d4a042c0c981da821700d405a84750d4a11ec085819383260ccc0804193802e068c5ac410b806a02d40cb810b0326382c23a86a508d604ac0d986650be2080454e880b158108063fb8815154d064e05a8197006a11d408586a508d606cc0ac84bb098206460958665031f18842f880ff1d1a01b43c4412b836625c441c89748217295426081648087005c2718e890086042c0ac82390eba3524095415989c60ee4021828f0385052e3b08d508283069c34b411786360c8442d410b802e033c063812a81ff2a943fb8abe81b726fc3fb89c2807f06cc3328e850ff218840ea8442806b065c05a811708e600d455b8ab1063a34644b9803f156a080455984bf0fca073c47c403f83660ee426f8e251566095c3d54035816a045c01a84731a32065c1e481b3007e199432f85311a6a18842f885a10b3a036c03080ff10da004456040ff9c8e046440a887681b711ec03080db06d6009206dc4df077211cc641842e80c320d43768974807f02d408b84731a3200d40cb83c9036619942f88edb157900d600b8289016a045c01a81970366197c2d08335034611ec6ea8d30806b045c0cb81b3061600d401f8ad5069a355a01fc117032e0c2c05a81b3007e2954329862303f60ffa01fc035022e065c18583c3016a06cc07f85410caa17ec32285f5007e042c14d8cbb01b6101420d8195032221b43408d2f06d610bc43b8e7900c20c1a085c1170786065c185803501fe00fc0d98785106900fe0d985310b3a15042df87750ef225e4438829b197619241f88abb1b1e10cc0c9818f1aa2107401f85e704b60a0c30c40ff822e07ec05a4035822e065c1858ecd0782045c7668197061602d40d98141006a194c31183fe806b02d40cb811702823b34185845702962aec4ba829b01b60644766897505360f0c0d9865f0a62194c2d0859d0b5a188c0ea8dc9004a097c08580ff0069052e0cb8117061602d40a0843303663544742836b022a06cc32986230a6216742a086110b7e3b340a5829b1b1e06341fa8716829725e423f8405085e25fc1748e8a82833b3418581b314aa25ec14d8cbb0a621954202859d0bea2af4766897b1a5e391c06d836b022a0634217871715b20234117825a825f07540974117832e045c0a58ab715362abc674847f0c2218546c58543028221aa0a5c117032e02d40d9847b02960a5454e8aa1096a10cc14e88690642355c32f8d5102b2083a14ec0170eca06cc23a81a308b636241a5897101d20c7c2418184852b0ddc5d685fb053a2b0c21987f71a7617cc570862318161e24243850b052a2b7a14ecbad0c2217ec1bb8183064a2aec2f984330c4634ec605878915a6121c2858ad1052b0e1c25f84b91d720d3c091414b95b62a8c567841108fe184430a8d8b0a86)) (q (ReplayFast.packedGroup 6 0x133c0ff8b01162e263c279852309120754724861d0b4234e431484ad05de0cdc51c830708aa2d046da830c874712241ec43798912148c691804503960b7c343843906f100160288004869b10cc5d18eb2865b10540ebc41f19e901de03b80bf03ae12fc2ac855b0aa215720ebc7a9035e0d3203bc18b00ed06c669783f50be6143c747418b828a087a04ac4331be901de05f83c303fe0bbc25f80770496062c1d98aaf14d22c2c24487890c3a189430f86290bae19140e28afb1caa148c1c48ceb076a0e8c2568419161a02540f386a9076e0cb40d881d70066027c60f43b387661054362850f093a189430b847e876706cc3d58ab283172c5c244849d0c46194c40887a30a562c6451c843d160d01de0c5856114d22c2c4c3807703aa0a6c313875b0b3a13ac31e8b0d0456137c21484d7076611f22b0c0770c4a188c30b86530366105423f40778f1201da0c5cab7162e263c01286250bae18743148d390b42122458782ef09e62c042918ceb1d4a12b420b8409050a0cdc51c845503163722221c4430a1e14442a5cc19094105162878511036605145e94493843e1e24288854b0c49087e3fc82e9088502fe212821f017e12fc24980350646151a249c035092610541b8837306ee2b8c72a838916e21b122afc6430769087e10f8369006915761918a5686d30da425f85590aa2156e3c486250bea0b9c2264559866e3bc22a8c79506462a221b4c3370699087e212837b006a12fc72a85510996087c03a42fd866e255212dcccb199a0e7422e4077804a262a03ac07500ee04dc3bf8db105fa0cec12d80d108020da22abc4cb1a4915463d583f5162e1b14585450d99ae325c6da8cdc86ef0c441bb850c8a9f0dcc3c4454d842202522a5c5f517a50f2e14a83ca8113021c044808519b609d20f0c029003207822a3c37306e2297229ec29509d106d60f181b51bd914e608e80328a6f1f7c6ac4531855e3602297c0310f9108c629682308a3f0cd4144451789be3b221ecc5170d0d016e2448b5e8087010c1ec805a887b0ee400383d98a3610f2185c3d91d150b66167830a82270b6408943678a360d9a28cc3410909145e16f8d228a27246c3ec88ac8a1b0dc455941138932044a1c6c4911cc903f628d80fc854b14ac152418b83160e3227fc2cd059e22ea27ec32b063a215a27dc37100691256249849489ef0b7438244f58a5a14a451b40478276011a127c29b1d5d025604a824e89e72c5c5808389156d01c6044808501820324038434f869e3a8a278cc9108fa0afc065828888c7118c70944ef88d23892276c4911d950f3621983cc86c7347c1b1426980a209a2274c4dd0a11136e27084d11c491366270880d1c491346231853488d7122c246893e86f310ec1bc411788f6045a213c0f7084d108e57b846b0845133e1b980348723103c1c844cd8712127a265cb5516de0e745b64163942229040ca88568003058c6228000898b0a3c26a84d7092e0eea253cb6303662d941ce8b5088bf35cc35f42eb85d603421f6c6b9094e0e7c1f641ed83da117a25ec2790f6d12ae098813e893f12242558e45093d110e32987f91d0a188c2214047808e32d220ec41d07e50b5e06782d689732c3c3d38b34896b14ac2968a3e894710544eb403998aa335c636803917b10b8e1718b14892b2c241b78af289270dc41b98ae489070e6c667446f971231541cd8c5688d70e7c1ce8cde88cf1f5c5c6446588ca103420a891088cb24f4207890a88bf347426d441d85e627f420e86b3173111161f98207088a2f4457b8399179d0eae1d589d288b7015c1c043f387e6116a105c2130422082c65b445d977a2f041cc8bba88b72f245e28399178d111610583f387e60e7c1ce8cd487e70fcc66c4423979e0e645e8441d873e0e6c637441b882a0fea208c0f71c39101e31485ec87ff1edc1a543fb8c9a14021fbc3731a7e1baa1fac6530c460dcc24e85131d090fc63fe878885f30dbc17c43ef86de0fa61c482f8828f3a643868115028d0f2e10085088717265c1c543c98a52122c6b743c5882a00321c8c41515e50d5e1ab883282c3138c0b0409186620242066c329019903f620080fc86b300ec1ac42f780fe0e4211ac2f704690f062958d5486cb03646cf40fd86ca03f21dac52307dd0eae1b989d08133026438b438b871629921c3c32907690d86191831d14250d7e1918c4086af05344aa4355864629da190c32314d5002600484770641051e1b58146869b0c8c3e6432786462a1a192c323063a2842004c1a300110c860d18c9907a2029a164c08d07a509a613482c886370cac191886486170b344d643098a5a14a446f429786560ca440e4271852e09c217dc0e704e5064e195819285c70dbc57c42d7818e0b1216ac31d11a10ab60758272854f0c8c476429d832a298a14bc7ff04e50a56211842101a109e606381a8820f34cc083419b8a5a066a0e1c1c309ad091e194831d114d0596138816504e5090e00d809d061106c616b8ce0833714a45234193886604641218446831f10dc13c414788ee051a0b2c05103c104ae26e83610759042e15c82ab01a103fe63f833c81b703140d440b187c6100412f40a9816214341e283cb16fd02461998e1504bd01c6163826e807f0b740484035806a0cc401f8a4d0336036a030c0e9015100fe01f80db006a130447183370602) (q (ReplayFast.packedGroup 6 0x1054102830d040e2c4c44f81991521081e19b8206840b2c441028a8e840f102c3d8888714660f545814205833222720fcc1191d32351c76b407180e200d20f9c30514d501c60f981f900e20ccc182801503ba1cec0d8896914d612ec19d81cd1caa2a3c2918389040a33145c285070e02333c5de839f18950816103821319722ef473f83db1982094460f41f380e207e419982fd002a1cec0d8891909760cec49f8523071208441028b850a0a141c15f8da71922312c1b5806d03e610bc03442118a5a0cdc46d4205927e148c48c8433069a3a14235806d0a7a25020fcc33300e200540f082fd002a07e436281dd09f20b0400a830512d2073414c8b6083f322d44778c890c8a0cdc11888da83cf24041828a5483c3178c54341b194ee0c1449240718666005426084bf05fa00d4038899f168e2cac5498b151696032459d852307122c5438c8c4b0f6217fc1b582e3080a2e1c2178b4c819314ac2fc871880e300d400a84bf05fa01c45908b0916860e2429180c9002a14b419b8a40819319541a685ff0a1501c601a82fd00e21b142968337148901c601a807102be0322038ca7700e2264a0afc03502b310543d840c9931229ac038c29b083500660c68b5a802b056406480c1003200a400a81e10666057c03884bb00f207e41018e0f188501c600a833302b20784038824f0421057e0ac80150d5e056400a86ab02be12ec353869f0d75057e199801502b2078406480c1058e01c434e8e9b0421056600a81b109760564199815f03ce08141828a52840b0dcc1828a8914ea0c3c36b86ea83cf24e4491869f11fd057e16f891682b300d4102833303ce06c40ac84bb066e0dcc27281d1060a0fdc53c8a0f061e0b3c312815f0bea0d445e987130715081619981e703620dd41bc833b0976056419b84e5060a29b45068489012a0b3c52e82a514ce11ec1e541e7806a05640d884bb0666079c00a833704b208141b984bb002a200c30882a70926249a153c4bb066e10cc34f88dd0a5a2ffc4878ecd1afe20b2102c8f10d3e23a20f3c01511f2239c489891b0646025448483371d9a2354413852d0f0906c60ac801503ce0ccc10281b103a20dda0d8c2a7122e248c47f8373036108161b6820507460e941968368874b0c1453e43a385a600d2102c36d06f21564182833704090de61828a4c86eb0c14532436d802a0db401a837512561bac0ce85ed129216842708ebb066e08ac5a088e086eb1e5401a436d802a23e4473891f06461b14296833711a90cb60e883f6860f051474242df860a29a216ac6110a310b4e1b986d3082a174c22883a681f3026c07c425986460b52105c6450f1e1212102ca7100ee28320e0c2050dd505661998307042212ec17e833b002a082c1ba801506660c1c10884bb06760bf41058305002a0ccc183821109760cec17e820b006a0774169815906e60fdc33b8a790c4a112c2fa811917a60d4421883370382283c705837b14be32fc2068667045e33341d48a7b0a06070a0acc33b002a29b453284891d1a02541c485230c3a297431484e3095a0cdc1038a0d09e209640ac8a6e85a725844b5869f12c5082e72a803506f2082c48b89230d3e24e2105c1dd05be082c1a28b61170a141c38084a68423005417e803503ba0b4c1bb8305006a0b04196821114e233fc5b086c485a70db41bc82d31d061914644891f07ee24aa1bcc8e707ee23a21bbc36d06eb0c145298a6907ee29d21b6c8ff122e0fdc4914369860a296a196c96112ba0fdc4b1430b91ce0dcc47142d385a622aa183c333049f005461f8c11060e12ec177803508361e541274307802a00d40ea81d1115e22dc34f88ac85df07540e888b885bf3a0c308848085a722b4108c3730885082e32983f50c46144a101c20304160f845db4203841a080c1088bc283cf005426141c5828637220dec46f08cd04be244812e812b0dc40de82f4802b0ccc04a801505a61b241588ef10f9e0dcc1b440958666005416980150182032c260842d097e022c042802b003202541c083e3038a079c3dd877b0d3e1f720f3c0bd0e921c943b6852d0397105414341c58f8e0ddc0c5409590321f9c3c9873f091214b416787d306e602520dac1d5061506762198c1c802b0ccc00a40bf83aa064a05ec4cf031501de29686c4802b130400a40758a46312a011c4890339005603b8015099e156200ac4bf00ee02fc0118075099e0bbc05e8aaf0f7229a43da8b0b15f60db41ba8389002a0cdc51840158a46122429687a30746348c31685430876072c25681c5002a16143bb40bd878602f40da81b315561dac3b38378836b10541e086c50a5a07ec19b8a2e817b139c55984150782352c582407580ee133c05f8023097e2c0458b8ab7091201d4691852d066e28e203ac48909ce0b7c1528d4b160d008e03b84cf017e01dc25f830706d602f45578a691616261c57d83890912075414d85231c92127c011861d0c3e13ac04686290c8a2c342568cf51caa0f940f3840519220cec03a82c5084502f6183836b017a2aac532832d130902f61d98489006a0e2420a830d078202f44b08a6714de075472a84df07ca0ee46918b6300a206d205ec035082a0e242918489050e14441e28e830ba617ec308862b0c8a0e942298485095a02f428043c58a5a075419b89588767262c559832d14d90c362af83c4860f) (ReplayFast.packedGroup 6 0x29a40498987055e130425f8b09066228c418e802b066627742928335155e2c3c1a5818d0a620f4409e813915f639544428389002602bc58683b509d618ac266861f0ae20ba417a816d0a9a2e2a057c4e109a5024e006832913ba024c180802b08b22c22049c04114d214b41988a308083003417f89dc80770d2c14582c280630c5c59c402b922e12fc5854017827a03ca007c771002d002628e83130d35000e15c81a305760aac065800d1da2040c113821d0446000c1578009001e32b46578baf1946327c62f80dd050a0bcc354400f844e068c157800d001200d415d82ab0572032c768810300060fb410e822302ae003c1ce8c611966328465282f306f600ec25483c308ee00ac6768c1a801f089c0d182af001a002409f8ed102160fac01a82bb05560ae4065810300060fb40ed821d0446055c0ff8bb517622e9c5d48b9106f60d4c0d6871d050a12a41e184770b0a08cc29a845b0bb6154c5d083df00620ebc5bc8e51098e02ec72c4003844e0ae4157800308060242001c2af001a00240068ed102160fac15c82bb0556068c01a80cb03b6055c0ff833f027e02bc00780b9000600ec09482f30082088c10e8cb88083088c1ce821d1979003e19f81a303b600d415d82ab0572032c0068ed102160fac09f80af03fe003c5f28bdf17c6020c1118bc1008208745e44041831206b414284a90cba15a406b81e31749003e19f81a303b600d415d82ab0572032c0068ed102160fac09f80af03123aac0ab81ff01c235a42bf857b1b1a161c0208093001e087406c400f85e604b46b68389001e07ba06cc223176d024e5f08bdd177a38bc1428215178d010619f81570346076c01a82bb05560ae4065800d1da2042c1f5813f015e06246b4857b01c23aac0208be117ba38bc142821d178d010619f81570346076c01a82bb05560ae4065800d1da2042c1f5813f015e06246b4857d0aa615fc6c6857b01c2047408a8eab055e060402080d90125010600180411ada0bcc0b8418187320abc15c80a702f6060404186190a6a0f7c5ed821d050a0fca0c0c66d17ad024e01a81a302ae0aec0c0847503ce024c207840d078e12e20f3cb771bee05c610e8b7a81b3055c6b4857b01c205c406c8b7f17060874717828516f503666b4857d0aa6038404986f907860f1c0548255198e39445e540af82ae07fc06c8b9f17362e745cc808301c2088c10e8b93172a06b4142871d095219742c28589065e154c2c08171015e2dd42068e5881b3055c0ff80d903e60e740f3803b06b236941b28549030e10342a98c5d012605c460241f383fe31cc6378223043a31946338359035a35c438e41e7873a088c63140cb819606ea0f1c1711701040e201810a801304c4081801b0011076e04584010215032e04380cb03b610aa0dcc10b05d506960d280d082cb137411f82b5042e05940dc857483c3138475e828d09d9073617f88c48397304476f81cd12d1001e3f6851d000d00fe01f838e8363031419e419b862a398206acc911505032638283ba81670c2c47740718596056c1ce844880573b1406a8ebf0b090056016801b03c50036199800d002a00ac260807080570ccc0068015005601c635b83050eb100ae25f800d019600ac1cb80c1002a1d643f087f5101e20141918783085a0e2420a8b71039500360cd80b3001a01c400a833303c206c40f384bb0e7607cc20a84331d9a0dec0fc842506de2dbc0648e8483f32984182890c833701c4059800d002a0ccc01a81b11d9a07cc0cd85230712312c1b7806d060a29820cdc231127d066600084490732056e0ad8c7d02b63a1c624416383d209da07dc2fb04e102ce0068071002a084c27283330976079c0d880b3066e395423d81f9040207cc21981e1033208140cd820702c60c141678a8f10c62a442918119091a03ea103c305151e218c5088389059e329c1068192840b13a420287b1040906664778199105507e6038833b09ca083c06880f50a1102ce00a800d0666084c0d881f303ce12ec0f0820700e2084419d833703f2093c0b18305151e218c38c8143016617ea127c4e508fa031c14482930902184c30d85fd0b821c641a38a8e83f323bc41581f911b508c61828a8e8427003403880150666081c0f0873b0986079c10982310d8a14a439a423189c2389424884ef1a3a3ae2109c01503c2136439d89650d890846497830514fd07ce0f98918840f0cac1918862801b1304006419983321014284400d801a00541038b4716562b6c57c82e3162a34bc2f985d5097e33bc5a5420780e2081c298800d06f6109400a8035072208445908a7715fa2bbc1aa836f16de072a108c015006a0e441bd842504220c9c5798b09092a10cc1094211897e0842109cb6f0d25084600a80350722109419b8e55064a1b142968b7107122912103c00d002a081c5a38b2b15b6228457c8b15081a06641998a92840f00341bd8425002a0ccc01a8391097e39541038b2114ee2bf44488aef04fe0dbc5b742078722081c5a18b09092a0fa2103c20507122dc436280c9866e0c92006c00d1d9a01c2006c015066601c425f800d16562c5456d8b4b0f5203240fd8b3a801b005401a8207164229dc57e8891164e0d5420a81950232121430886150ae217bc2a187ad088e1134006808d0fe20dac1f28b28840f0054103889916122d0c08c8672840f)))) (q (q (ReplayFast.packedGroup 6 0x5a203ec07f010601f4102408185fe1c2a03dc16b00fe01f4018807b0e8e07d408c85730be2391c3a6407b85fe01ec04080dd066e1c3a040c07b041a00c4056816b0a6a11cc19b86f70dfe1c0c08c816d0df500c603d80310cf2020419b8674810305ac01882ff0cf901ee018807b01020bfc103408180f6020417f800d0e1d020603d81690ade168405b407b806205ac03f807d0cfa02dc2dc857703ea1d1a039cecd032100c60b581f300e600c404181af00f602043d987d50ee60f343cd40818a5607e430486cb0ca901ee03f80830fd2005c3bc87990f3901ce050803100f603241048121080211f423a80731c6a0f5c389407381fa1484006808100fe324c16e8073190a1b9c1e7838509523232090c07b00620284064808100fe324c09080ad09a9048603f8081092212641e78385191a12a4642800d01d903262008e9108d211f2050c07b080211b4730853701a6032203dc07b042200c403f80830102323c0f2828f015a070a03dc07d0106020461582f7001a394a018c1f3006201ec766880d010601f40408c2b05ee35647308711005a14840508b39015a00340bf40a180fa020c0408c2b019e100c09080a1079d00c60d7807b00fa020c0bc8081185608ec11f803105ed05e60bc823f03e60efa0bcc1f300f608240cd8401019102866198217184901ee03f808301020284108807b02f211d43898e3304ce323c1de82130e0905e603d807f010208740bc85450e5505e603f80830a5605e4718421d80fe02042a2872282f3182c2dd8609016e2efc38d407b80f60844112809d045601fc041808102f21d5c3f5821d100d089604b847b067203420bcc07b013a08ac050807f010602041df8c8f04ce05e4112422b8fda0b6c05a422580fe020c04083bf191e2d7463d8263192a08941a1865f0d42350c3e58e310fdd08963a1874f0e8e1b8c3af421d8646091210bc00d19e5084e00682dc842305d40568534840b38c4305857903e905ae0b582050faa1dcc3d9843306621cac05b85b50be22f4c3f5420583f2182c2dd80b7066207e430285f10e461c7c21a8bd30e6507e603f80831c6233c43d7416b83f205ac0f98204841b00343794205841a01fc03e8331042202dc391811903ea351c102421180fe01f404085b70b7216642bb875303ea1efa106c20d066219e2106c07d010202dc2db85990ea61a52103c00d0ce905ae056871302d619bc0fd86850d121a34198868108661f8c33c852d0d2505ae195807f00fa08340b582070ae50836195807b02320cc43b581170e4601dc3e842078be20cac03f807d02d615bc2d080b7040b0cc43918e470e4d07e603f807d03e61a4400b811903ea1f6c2b985f11c8d07ce056871283e3230c25f89e083df096c22e839f090506de0a881b683cf03146d641e38662269a0f0c277009607c2070c0e11135076e180801083830464705881f109a211c0d6884107120dcc0e041ad8232212a0cac623061d062600d83b083030344145850882ff131419e4171904a1034414406380c623a20b0c847108621141f7884c825b139406282a915061422071c9c7002e0fdc4f440af8a66300a035c00d0545018e01a88e711de1a7c478405f91e206544164011802224ac48f800d119e0b34071883103260bbc4a140119256038c4188161031a04b403581150d860ccc46782cd0a4e0cc41a588e1123e0acc2968e470866041414080350022109402f85ed0a76100423285a1090e02bc0318b41099225220b0c91f025a038c0358139006a00442328911084a094c1b78caa81c704b40b082cf063a038c488815700d6045448f892b1c8e17cc2fb85d50bc216b4176803506de11941d3894303aa00dc1e940e3835e2384167847700d6045448f8ddb129224ac72385ed1d9a168425b88b880d7247c01a817111ea01ac418811900222444232842506de0dec62a40119062247c08c892b1c8e0cc447085ed1a8605fc49a81fb117200444a48dbf01c5004608c8e470bee16b42f685a10be61664008894282ff368c0b0c33111c1038e495891f1062046472385ed1a7224ac01a8333076e0cc46fc8719128e0784071406b82e223d4199892b123e00d40d18161122211941b78cd30be617542f083a700d60b2464c4171867e04b20b6c29d06de1b520b0c47702fe1c5c72b8554828f003462940d781ae0ef2096c00d0f4903d607a8a8282530e341a740418bde180c02041239d76375c11c833c82171a7c00b41038206003469588c6820700341808305136d004e00981231b99038608c801681bb28ec50f801701ba038452185f30c46153c52040e1943e005c3758a4081bb287c00b80dd097e236206ec32d14810366047840f06e219c41e9850f0bbe188436c40d784f6346a065c40d07a619ec17a40bb83a2351205cc36f0069024e75388a503aa2322046c4750d49019e18f822f05a21234275806680cb1034251405d82c2108412f4041886a051a015c8f105fe232a00bc00d13ba0c0404989870f76245c0208a69055e12fc1a58aaf06660cd44ee801703b21d0411280b90a3a0f4409a805d1c02097c1fe841c802f245c0208a690126261c25f8333055e0d2c0158b0d1bca08f400b402b922e01045348093130e0abc2608b09066228c418e8333135200ac2448aaf161e13ac033822b04de37640468ae5081e019205cc9170082) (q (ReplayFast.packedGroup 6 0x139419c8288819b03940f040c9811e00d41b880ca80970f6c68a804b1b55030e1078162817b103401a40bb8966148205bca7514ee01ec05ac0bb14fa00d405b8183016a297a05dc021098223a205ac3290656258c766885e81230d5c2a0408b803a007c24d408588e600f2041c40f006900f6041803d16760084260892e810700f458e803d010a12fc0414085807a2cdc01a8085007a0564581408782321fe2042c03d1661020e010892e80fb03c468b40778042004201fc077007e130458a403f807e00d2032c4e1024500fe00b8415007e01ec27c806515fa28cc03e852b0a522c0c5898083131210f411f8dd7084a07b47018b1081070a6c1fd407d807e0c8403e407780422462032c31d0a5a019201fc4f90662020c295852d09ea06cc03b8a2f10a611d423d833301a638cc023803f084a0dec51484cb09f628ca041c331002e00d401086c5070e1ad418e853111a901de0d983310a5a1c942958a2f09ea13e4519807712b2036451484df077202ea03bc47b09b6104c12f4065802e1b1401a406380c600d4032802112761e54008892909761a7c4a24065897e019405b8b4902162c92032c4c1097e2d3c34f8b2e80c7018c00b8035066213d419989e30d8a2c64260891c80c702f403d800d0f0d001e11f84e100ca09d40ec8063000e022c1154063847e1384032827503b2021c0314065810a02741158063829202d2020c69f006900e6150803480530cc401480390982109472a8041006900e601a80f50052395409e813506f6130c611800d03ba07ac0404029897e0cd401c83330e1207dc01481a7010610fa01cc333097e0cd473781a700c6373425880350976109425f813d094a04e409a837b083a111446380650071018e0688c470121004e03181a706623b5424883350026097a031c0c3006a39542608425066201060648077081a068c09e8139026a0dec0de800d05ce0ba40f78219083a058413280410232276201cc00d083a00e403181f080ef00d472a813d027201dc1bd81bd15ea0c4417382e90aad01de01a81a3027a04e41bd81bd00ee21fc08c8ae680ef01dc3ca869f15e101de35a8aeb00ee28a2064c0351caa109406680c915e6042c57640cd806a068c09e813906f603840de40c9806a03341c480c9081e042c5a340cd96420dc417a81a30c4a223c00b85f51b6503260648b2105f2005a064c37104420bd2061c331066639bc3238335039e13a426140bb866a070a001c0031b01026e57f8b23006a2c9c3ca8b2d09820084493407b813601ec538409b8042285203dc017001a00844d888e7097e0b345368a4d14d6299404a830d0912297453782a50816299a038c84705fe217a018c0311af101be08c829f05d901ae18b815480d306ac20386ea80c70dbc1d540418a5a0b3c0c986c513c900861808305001a00d402089b9066200844d589f90a5a0c740068715022e1b145024041806a0c04182800d03a2010403583f713650106020800d06623b1c08b802080830cc40e8803506020034071804113de0fdc4f240418f2a269c296831d0d890086010800d060201044fc81d101c501060068063006a01044f589ef05a62762020c52b00d2277c502841513ce330c23f89d312a218442f78041035a3a62034c06913ca10541e0831d03c501a60e8879506e6215437580bb141217cc4eb80d30c46213c25085150325018e01a800d0976018c21b81ff00d227844ef84891a42074415285fb059e0b8430f89a7019a3a2c4a6816513c501a600684bb00c607fc1968a010a460e2438c8c4b0bf60dbc1d585ef03823a62031c03513d627b44ec81d106e6122421a854a80430c04031800d004227ca031c301001a0c144da403d806a01ec260800d007a0084490869f028d00f601e80211502018c182893080c7130403d4021806a01ec260803d0042257c19980690122033c20083311242018c28281c300de18942fa86eb1229018e031834a80d3018c03d80c700d101be7458b3d13323a3449940698182095a031c07b098200f4010895f03ba0ccc0f58331027a191c1a48203116224c446b824709fe12241c185b517aa24cc26e81a70a3d00f625d807a804301ec064815d00f60ac403d80c91d9a139401a84bb0042033c06384210802100c13c82890982018c709851707f2098c28e83e300de3b9c038888d11061a7c44b40219d9a13040348021040213940628181051e00f4139402184020a5406880f90136008402580c280d3080427280db03d20a5429e82770a5e1e4403440c981920dfc03d8063032213a40068e6880c701ec25d84c100c600d2064c07b015b139415a8e9f025a0504144407b80f60cfc0568146816f0dcc0a286c4815b01ec19180bc80ff0dcc0c5407b80f62a1419989f706020ccc4fb82cd006a2c1c1b98011097e0cc459f84b5091214944d18eac80f701ec03f88eb006a299c25f8a810d3e29ca03fc0ad00fe0cc451740ad806a1e54056892d0d3e12fc59940ad806a1e5458d407b80f60c04056800d136902b601a8795066627c2050c4150069020e19a847b01a1018e041830105fe018a041c00d0106024e46288c3119206744664083801a0c1403589b3137606744dc408183de1074049407f863a14b4556807d8d8a005a03dc301001a276a018c00d006201ec0b5807f00fa02043a7407f8f66005c3a381f90c02) (ReplayFast.packedGroup 6 0x11600d80a11aaa008e00d8331000613f404c86b48037008419880dd0a5a000c36e8017003612fc0068023023201142678b4313f214945908433008634f42234045810e005a011c017113622642678023111d00de01580968037000c414801b0662037416780170012248c0c984c3001e30fa00dc00306621b7400d80631689006e00d833101ba005c01080370232011401dc03b00150116006833101ba005c46389230866111c29385ed1406122c49b403b831a00a40b38080806f0cc406e82cf002e000c4148333097e002c424889b005222642928081099e10d41e4401b8662037400186dd0012006c5a3899b168a008449b84bf1686003403389f88037018c0108815002e20dc4598119097e2674009c4cf07e1000e0d1800900d21094001834b00d209a468a8009001a008400d80110106326409981dd001a08540108157049609ac130853502e6025401b8c15184e30240098c2c80370d2c1118003803600240348003084a0d2c1598089055e0a2c0ab833f009e027401d817502f604fc708806b08060084008808300e601b41748045189e31245c681871b4901b65e08049199d01ae696837d06ba0d6c6fe8130809f000c00d804f02660024034834b055e055c010837b084a0cfc053404f830a05f409f806b015d006e1a5800305660abc09d83db00f2027c0c28243062e02ba001c34b0516002400180ef044e0b0a001c069069600240ab833f0036000c208837b06620084008806d0106013c0998154814f00440368083009f2f646558c6d033e333200dc0e9014e006c027800d095501ce62a82e9199901a600183331d9a0d2c004828b058601cc08a81af01a60a4c01080110612091c27f85a905da01a461f409f87b6042204cc0a1099e200c308820a812f320c2124095979a2f245ce80131749020e05080831215024e25e84aa811f379c383408d834e322a045c0850a6900d66978deb008600d2040c0851a3101fe0df80ba80e7031c06280c1034a0262038c009084901be46482ff11dd01a60508dc280770d2c29a80e904da00ea02fc3fd0e0d00d61d0803480bb105c01a404b881200d2024c39b0069010e1c48034807b115c0a94033877200f2015c47b0079007e195806e802700846db400f89b61362004c013001a003c01a8009011a382c06a80df077e0ac435284e506f60ce425d84c103d600cc01581a113ea05dc0b78403019e010c00d801f011604c42208521062609d4025841d0042024a021c03500f209740de876305d207ba019c00f002600240468e0b01be0efc15886a506f612ec0ba809d012e395412e831904c6033a015c013001a003c004808d1c16035406f84bb023600ac00f811d011605f422083150a4100ae009800d0012382c1bd84bb098207ac01a802b01b20adc03c8e5502620fb420e80210682232403f88c28013003c19c80131c1612ec26081eb00560cfc0ee814d09ba3a2400481130e260d9c29083ad092e394c01984e91b4e350408d853902f900ce0098e0b01a900ae034802b09ca004c389803d1d9a00d426084bb00f600cc2a3804300e60172021c4350d3230742f98a95032a23ca019c4c1004223ba015c00d0982003c198807b039600d4010810311de0fdc05a40138042010c015801304f601a401984c111de22a441088ed01922392021c02b001a004c13d8033098200d417f881f114a2324463805f118100ae00680690976130401540139d6200d401984c103ba00340078339007a14ac0348833097600840818e5519220dfc5cb81a9051213a4271801300920dec0218785039607ba034c00d0662003a02fc371011e032a019c00d0066037c007403389820034007833905621a9427284bb00be09ec14a80130a1200cc72a847d080201a418c826307c6374c700808b08bd01a6189806904ea027c12e405f8102003400783310d4a11e423d83390562139425d80d10402033472a837b00be11ec15882010672034435284e5097603ac74a807104ed017e01a84bb07da108c0108103068a017c47788e9012a2392040c00d001e1a9423c847b09760ce415884e5041e03ec0618071862614bc230836280d30f746f9827480bb0034007401382a233dc0888d36801f004c00780fe8093209c41788551055004e25d84c103d60cd4763801309c6382c01a805d0296031c20084030512308c737804907c60f6c051808100b3006c09840499dce39ac22d8dd30955011e7358380808707741ed837b006a04ec0cc8745004201b40b88ccc802701c41bd8035005212ec26081eb1d8e003c0dd82b5057a04ac72a85050a6a11e400980811cee04c411a8d3680270f6c03c80490311003e034847b1c2a003c0cb8e68801f09ec00780710361003e25d801304f602b41bd8069098207740f58e151caa00d4021847b1506060412f8533008e39dc388800f01020f6c024813d0a7e0162040c1dd0101011e0ee84711cae0934023808080e300a41a54059833201c402c8021020620ac04a882c815b13dc1de406984f601a4272804308f62a0c21382ac80d31394611850905520cf202cc87b104a21fc421887d00d22202021c01303ca2ce411b833d03f602b2009c4dd00261344269401388f6146c02c821b1d2206c415b804300260d2a02cc4631c7900ce158827b0d9a14bc0db80d70066027c02c83e281b313940ef40cf9da6))) (q (ReplayFast.packedGroup 6 0x60078007026200546e9802f004e04d40998e57005237e425f86cd0092101421281bb1a2e017c0d78085040603ac68c8011052e000440e882b03ae00e200ac007046a04c4148802d021e02ec0fe4013802a08a2007c137000f003c00e8013000e007c02f800a801f002401b800b03ce00a4004803700161094042803303ce008400781af1a32013c00c813f008e00ac083811f0ede008a01bc01d0012005e0098017000d007e004801780b6028400b401d8012004c0038523008600740058005800a005e00f82ff002d001605080051896133c36f403585fe005c00f80bd13ad0076004842500be021400980431bc2001c68c8033080a148c00e813f08fe011c3088613005617f40288511089d00ce004807c8027001c010832301360bfc500801313c1001e0228021001e00c401f8433000d00c6004803f008200c40af803480570024212808509be00cc01b4021897e003a00cc0f70055003e00780190012016400581af0096345a00cc04d007a02f4038800a801f0084007805300ae0064009c433002500f6010803d00420bfc460400f801e00fa029c02100a5012602c800a804b009417f89fb0142281a012c0250142012200bc0a1002e27a402089f8803f27fc17f801e80b7011417f89ee80b3008400880a10099006600c804480af0c8c1958038808f015c6e9811f06f606bc023403b807e133c05c803a8007000c04940558006023a029c00300dd01460018090809f000c25e404d8006040a025c003036101260018a88808b000c05b403f800601ea01ec00311c900ee0018a608073000c410403580062a4a018c003150d00ae00182c48053000c19e402580062a5a00fc0031519006e00182d68033008400681cc8027133c183400b8032008400680090016001400884bf05fe281c502801b13dd002e00c800d00163614010800d06460bfc46284bf013627ac00984cf05d2110a005c0190042003400584bf001e10cc17f88c9099e0c8c183400f80420034007400b9caa006400e80250016010c5b8801e8017003400540259caa006400e8433004a00a4267814510060b547424029801a0bfc500402580862dc400c801d003f0c8c143401d800600340818017097e0bfc4fd89f913d2006e26780348033000c03d80b70032007400d8a89006a133c543401d8006006472a807b016e10cc004800d137a2a5c166852700862a4c5b884890071006e001801900f602dc21980090986057c003c003151e133c0a2821f18420d841af831b000e2a5200cc00300f602dc2198019000601ec010800d097e02cc477828d184201fc09488f28033000c010800d003212fc45e40198032000c5b4807b004212fc05988ef19ae087c6f982e51979006600180b70a4e01ec2198021001a0bc425f80b311de051462883c911520194479400f85fe230a005c2ff13c100160018009132201ea001c0090662002c0068101000606ec1fe83fe8003000422480490595000e00c80050012008400884bf0662002c006801b001e000c00e8dd31db2011c71b80ed00a601341148349029e056a00ec019000a0024010801100160034001801f0b06007415c83490146016409f401d8006002c2c180050012008400884bf001a0094051801d00a203ca012c0030016160c00c80050012008400884bf001a039c09f8131005a0054079401f801200140108011003e0cc4005800d020202c415c808c803f006400d800f0662000c014802502b6007c01e802a804b00140048021002212fc006800b00061d543b480ab00c2008e00e80f2803f00140048021002212fc198800b001a0404001814f005a005419a80ed0371006600280090042004425f833100160034080801b000609f4099813b08b60e4c00f805501e630a4076828b03760ae461880b1003203442008105014a02a41ca80490d1e143200fc01d005a047a00dc01b017a012c02e8019000a00240108011097e0cc400682d90016003c00f898f147227945808b17007e06d4296852703aa2c646cc84df086e022a00fc00d05b2007c4ad8a3d017e292200fc1190042004425f801f132a026c0978b2a803f14b408c8021002212fc00681930866391c2f985ed0bea18b42d08d39003e267c4048a051696074c0e485270c9e010c229848f024e0bcc0928031095e0a0c5a0401f83aa268402d89528033002c002800f066200244c18aeb14560b3c57c80bf15e1002e002800900160f0c01480228017001400483330032020401489d70016076a00cc03b000a0024198833305b20094007832b1d32007c2f685f7038e16842bc81c51456008427380110f860064005403b804a00140078331001228e401d8076804b0014007832b06620024001824902322c045758333010227940a1818e8047002c03b4005801e0cac00d802301420014005818d0052121404086110a561502002c01b0142003c1958d5500360284007832b000a00fc08c822c800b008c25f8e550a5214b4295801b0142003c19583310012000c04c806312b228d451681d500862dc45b184250cc6001404284df00661e441f3402380360cc401080450a5a236c04c88d4801f006c0018331001e0284011804f0132215c2968d54801f002412088590a5a228444a8009111610cc2678c211a5e018c2f985ed0c46009441e8333001e213c02d88a2809f0cc400188530a5a) (q (ReplayFast.packedGroup 2 0x393400280031cee04346e985211a661fb402a802a800b002c00b8001004a010c2918005000200c401240138002109400a40118002004c00d8011060600560058025006a011401f803b008601d2009c007002a003c00981308023001c000801b1cee04c4181810d1ba614842d78d32800300040f384bf0091) (ReplayFast.packedGroup 0 0xd0012000c00084c28007001c000800f026a04cc72b80110026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21471 : (runProg 6 (evenMask 217) (s21471,get4 s21471 0) p21471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h76 h90 h94 h100 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u31 := (R u95 Z1553 95)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s21471 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4674 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z971,(R Z5494 u114 114),Z971,Z971⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6902,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,Z3733⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5007,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5627,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),Z7308,(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,(R Z4075 u100 100)⟩,⟨⟨(R u1 Z398 1),(R (R Z5132 u100 100) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R (R Z5758 u106 106) u107 107),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4330 u106 106)⟩,⟨⟨(R Z702 u94 94),(R Z5255 u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z6726,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,Z3472,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4908,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,(R (R Z5526 u100 100) u114 114),Z1008,Z1008⟩,⟨Z2059,Z6953,Z2059,Z2059⟩,Z3778⟩,⟨⟨Z293,(R Z5044 u114 114),Z293,Z293⟩,⟨Z1205,(R (R Z5656 u100 100) u112 112),Z1205,Z1205⟩,⟨(R (R Z2585 u54 54) u58 58),Z7406,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4136⟩,⟨⟨Z493,(R Z5157 u107 107),Z493,Z493⟩,⟨(R u62 Z1510 62),(R (R (R Z5796 u107 107) u112 112) u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z4376 u100 100)⟩,⟨⟨(R u76 Z795 76),Z5304,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6764,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3546,(R Z4530 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4954 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,(R (R Z5566 u112 112) u114 114),Z1067,Z1067⟩,⟨(R (R Z2131 u106 106) u107 107),Z7042,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3825⟩,⟨⟨(R u71 Z318 71),Z5091,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1230,(R (R Z5676 u100 100) u107 107),Z1230,Z1230⟩,⟨(R u124 (R u116 Z2710 116) 124),Z7505,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,Z4179⟩,⟨⟨Z599,(R Z5179 u114 114),Z599,Z599⟩,⟨(R u28 Z1618 28),Z5832,(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z3331,(R Z4422 u100 100)⟩,⟨⟨(R u65 Z854 65),(R (R Z5444 u100 100) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1923,Z6801,Z1923,Z1923⟩,Z3619,(R (R Z4568 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4984 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5602 u114 114),Z1103,Z1103⟩,⟨(R u111 Z2322 111),Z7197,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3874⟩,⟨⟨(R u7 Z343 7),Z5112,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5702 u100 100),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R u126 Z2807 126),Z7707,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4228 u112 112)⟩,⟨⟨Z658,(R Z5237 u106 106),Z658,Z658⟩,⟨(R u65 Z1700 65),Z6359,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3388,Z4458⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z5468 u106 106),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1971,(R Z6868 u119 119),Z1971,Z1971⟩,Z3675,(R (R Z4600 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4681 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,Z5503,Z976,Z976⟩,⟨Z2035,Z6912,Z2035,Z2035⟩,Z3739⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5016 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5633 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2509 57),Z7332,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4083 u106 106)⟩,⟨⟨(R u65 Z422 65),(R Z5138 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R (R (R Z5768 u106 106) u112 112) u114 114),Z1447,Z1447⟩,(R (R Z2928 u119 119) u128 128),(R Z4336 u107 107)⟩,⟨⟨(R u7 Z710 7),(R (R Z5271 u106 106) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z6740,Z1773,Z1773⟩,Z3503,(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4914 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1017 u92 92),(R Z5532 u106 106),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2079 u100 100),Z6974,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3784⟩,⟨⟨Z297,Z5060,Z297,Z297⟩,⟨Z1212,(R Z5660 u100 100),Z1212,Z1212⟩,⟨Z2632,Z7461,Z2632,Z2632⟩,(R Z4150 u106 106)⟩,⟨⟨(R Z514 u12 12),(R Z5161 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u26 Z1518 26) 62),(R (R Z5803 u107 107) u114 114),(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4388 u107 107)⟩,⟨⟨(R (R Z808 u79 79) u112 112),(R Z5424 u112 112),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨Z1871,Z6780,Z1871,Z1871⟩,Z3566,Z4539⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4959 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R Z5574 u114 114),Z1075,Z1075⟩,⟨(R (R Z2160 u44 44) u58 58),Z7063,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3829⟩,⟨⟨(R u71 Z325 71),(R Z5096 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1234,(R Z5682 u100 100),Z1234,Z1234⟩,⟨Z2738,Z7517,Z2738,Z2738⟩,Z4200⟩,⟨⟨Z631,Z5187,Z631,Z631⟩,⟨(R u95 Z1640 95),(R Z5843 u112 112),(R u95 Z1640 95),(R u95 Z1640 95)⟩,Z3352,(R Z4432 u106 106)⟩,⟨⟨(R u26 Z869 26),(R (R Z5448 u100 100) u114 114),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1931,Z6813,Z1931,Z1931⟩,Z3644,(R Z4574 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4991 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1114,(R (R Z5610 u106 106) u112 112),Z1114,Z1114⟩,⟨(R u111 Z2332 111),Z7265,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3878⟩,⟨⟨(R u71 Z363 71),(R Z5118 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5712 u106 106),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R Z2821 u114 114),(R Z7826 u119 119),(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4236⟩,⟨⟨(R Z676 u46 46),(R Z5241 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1706,Z6431,Z1706,Z1706⟩,Z3427,(R (R Z4474 u100 100) u106 106)⟩,⟨⟨Z926,(R (R Z5474 u107 107) u112 112),Z926,Z926⟩,⟨Z1976,Z6885,Z1976,Z1976⟩,Z3691,(R Z4623 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4694,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z984 28),(R Z5515 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2044,Z6925,Z2044,Z2044⟩,Z3759⟩,⟨⟨Z268,(R (R Z5023 u107 107) u114 114),Z268,Z268⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5639 u114 114),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u121 Z2544 121),Z7338,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4095 u112 112)⟩,⟨⟨(R u65 Z430 65),Z5145,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1472,(R (R Z5774 u106 106) u114 114),Z1472,Z1472⟩,(R u57 Z2943 57),(R Z4344 u112 112)⟩,⟨⟨Z768,(R (R Z5278 u107 107) u112 112),Z768,Z768⟩,⟨(R Z1814 u100 100),Z6749,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3519,(R Z4503 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4918,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5544 u106 106) u112 112),Z1044,Z1044⟩,⟨Z2083,Z7011,Z2083,Z2083⟩,Z3803⟩,⟨⟨(R u7 Z305 7),Z5065,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1221,(R (R (R Z5666 u100 100) u106 106) u114 114),Z1221,Z1221⟩,⟨(R u116 Z2642 116),Z7474,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4162 u112 112)⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z5167,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z5817 u112 112) u114 114),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R Z4396 u112 112)⟩,⟨⟨(R u1 Z823 1),(R Z5433 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z6787,Z1895,Z1895⟩,Z3589,(R (R Z4556 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4967 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5590 u100 100),Z1079,Z1079⟩,⟨(R (R Z2212 u44 44) u47 47),Z7112,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3837⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5102,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1248 57),(R (R Z5688 u100 100) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2764,Z7573,Z2764,Z2764⟩,Z4211⟩,⟨⟨(R Z647 u79 79),(R Z5216 u114 114),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u1 Z1666 1),Z5975,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3359,(R Z4442 u112 112)⟩,⟨⟨(R u26 Z879 26),(R Z5454 u106 106),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6832,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3651,(R Z4579 u106 106)⟩⟩,⟨⟨⟨Z164,(R (R Z4995 u100 100) u112 112),Z164,Z164⟩,⟨(R Z1124 u94 94),(R Z5614 u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2346 u125 125),Z7278,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z4056⟩,⟨⟨(R u71 Z367 71),Z5122,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1343 28),(R Z5722 u107 107),(R u28 Z1343 28),(R u28 Z1343 28)⟩,Z2848,Z4244⟩,⟨⟨Z683,(R Z5247 u100 100),Z683,Z683⟩,⟨Z1724,Z6635,Z1724,Z1724⟩,Z3452,(R (R Z4480 u100 100) u107 107)⟩,⟨⟨Z942,(R Z5481 u112 112),Z942,Z942⟩,⟨(R u7 Z1987 7),Z6889,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3710,(R (R Z4650 u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4700,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 Z1000 116),(R (R Z5522 u100 100) u106 106),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2049,Z6939,Z2049,Z2049⟩,Z3763⟩,⟨⟨Z288,(R (R Z5036 u112 112) u114 114),Z288,Z288⟩,⟨Z1195,Z5647,Z1195,Z1195⟩,⟨(R u121 Z2551 121),Z7377,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4107⟩,⟨⟨(R u26 Z459 26),(R (R Z5151 u106 106) u114 114),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5783 u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R (R u57 Z2948 57) u58 58),Z4358⟩,⟨⟨(R Z780 u12 12),Z5288,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1819,Z6757,Z1819,Z1819⟩,Z3531,(R Z4520 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4931 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1053,(R Z5548 u106 106),Z1053,Z1053⟩,⟨(R u57 Z2097 57),(R Z7026 u119 119),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3818⟩,⟨⟨(R u7 Z314 7),Z5070,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1225,(R (R Z5672 u100 100) u107 107),Z1225,Z1225⟩,⟨(R (R Z2665 u119 119) u123 123),Z7494,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,Z4170⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5173 u112 112),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5824 u114 114),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,Z3318,Z4404⟩,⟨⟨(R u65 Z847 65),(R Z5437 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1905,Z6795,Z1905,Z1905⟩,Z3595,(R (R Z4563 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4976,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u54 54),(R Z5594 u100 100),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R Z2316 u46 46) u47 47),Z7158,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3861⟩,⟨⟨(R u7 Z339 7),(R Z5108 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R (R Z5694 u100 100) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2770 u125 125),Z7613,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4216 u106 106)⟩,⟨⟨Z653,(R Z5225 u106 106),Z653,Z653⟩,⟨(R u65 Z1692 65),Z6039,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3382,(R Z4448 u114 114)⟩,⟨⟨Z902,(R (R Z5464 u106 106) u107 107),Z902,Z902⟩,⟨Z1965,Z6858,Z1965,Z1965⟩,Z3661,(R (R Z4594 u107 107) u112 112)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4999 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1129,(R Z5620 u107 107),Z1129,Z1129⟩,⟨(R (R Z2396 u106 106) u112 112),Z7300,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z4067⟩,⟨⟨Z386,(R (R Z5128 u100 100) u106 106),Z386,Z386⟩,⟨Z1381,(R Z5740 u114 114),Z1381,Z1381⟩,Z2878,(R Z4322 u100 100)⟩,⟨⟨Z693,(R (R Z5251 u100 100) u112 112),Z693,Z693⟩,⟨Z1734,Z6716,Z1734,Z1734⟩,Z3458,(R (R Z4487 u100 100) u112 112)⟩,⟨⟨Z966,(R (R Z5488 u112 112) u114 114),Z966,Z966⟩,⟨(R u71 Z2007 71),Z6895,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3716,(R Z4655 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4675 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z972 28),(R Z5495 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6909,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,Z3735⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5013 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5628,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7314,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u65 Z415 65),(R Z5133 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1399 28),(R (R Z5762 u106 106) u114 114),(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R u116 Z2916 116),(R Z4331 u106 106)⟩,⟨⟨(R Z703 u94 94),Z5265,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6730 u119 119),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,Z3498,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4909 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1009 116),(R Z5527 u100 100),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2072,Z6963,Z2072,Z2072⟩,Z3780⟩,⟨⟨Z294,Z5048,Z294,Z294⟩,⟨Z1206,(R (R Z5657 u100 100) u114 114),Z1206,Z1206⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7416,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4139⟩,⟨⟨Z506,(R (R Z5158 u107 107) u112 112),Z506,Z506⟩,⟨(R u62 (R u26 Z1513 26) 62),(R (R Z5797 u107 107) u112 112),(R u62 (R u26 Z1513 26) 62),(R u62 (R u26 Z1513 26) 62)⟩,(R u57 Z3032 57),(R Z4383 u106 106)⟩,⟨⟨(R u76 Z796 76),Z5307,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6767,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3547,(R Z4531 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4955,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R Z5567 u112 112),Z1070,Z1070⟩,⟨Z2145,Z7055,Z2145,Z2145⟩,Z3826⟩,⟨⟨(R u71 Z319 71),(R Z5092 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1231,(R (R Z5677 u100 100) u107 107),Z1231,Z1231⟩,⟨(R u116 (R (R Z2715 u100 100) u114 114) 116),Z7506,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R u116 (R (R Z2715 u100 100) u114 114) 116)⟩,Z4180⟩,⟨⟨Z609,(R Z5180 u114 114),Z609,Z609⟩,⟨Z1620,(R (R Z5838 u112 112) u114 114),Z1620,Z1620⟩,Z3335,Z4427⟩,⟨⟨(R u65 Z856 65),(R (R Z5445 u100 100) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,Z6807,Z1924,Z1924⟩,Z3620,(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4985 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z5604,Z1105,Z1105⟩,⟨(R u111 Z2323 111),Z7208,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3875⟩,⟨⟨(R u7 Z344 7),(R Z5115 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u26 Z1296 26),(R (R Z5708 u106 106) u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u126 Z2812 126),Z7713,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4231 u114 114)⟩,⟨⟨Z663,(R Z5238 u107 107),Z663,Z663⟩,⟨(R u65 Z1701 65),Z6375,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3390,(R Z4470 u100 100)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5469 u106 106),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1972,Z6869,Z1972,Z1972⟩,Z3677,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4682 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z978 28),(R Z5509 u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2038,Z6919,Z2038,Z2038⟩,Z3741⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5018 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5634 u112 112),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u57 Z2512 57),Z7335,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4084 u106 106)⟩,⟨⟨(R u65 Z424 65),(R Z5141 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u31 31),(R (R Z5769 u106 106) u112 112),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u57 Z2939 57),Z4339⟩,⟨⟨(R u7 Z716 7),(R Z5272 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,Z6741,Z1787,Z1787⟩,Z3505,(R Z4499 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4915 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5539,Z1023,Z1023⟩,⟨(R Z2080 u112 112),Z6976,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3786⟩,⟨⟨Z298,(R Z5061 u100 100),Z298,Z298⟩,⟨Z1213,(R (R (R Z5663 u100 100) u106 106) u107 107),Z1213,Z1213⟩,⟨(R Z2634 u52 52),Z7463,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4152 u106 106)⟩,⟨⟨(R Z515 u12 12),(R Z5162 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u26 Z1519 26) 62),(R (R Z5804 u107 107) u114 114),(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,(R u62 (R u57 Z3130 57) 62),Z4391⟩,⟨⟨Z811,(R Z5425 u114 114),Z811,Z811⟩,⟨Z1879,Z6781,Z1879,Z1879⟩,Z3568,Z4542⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4960 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5587 u100 100),Z1076,Z1076⟩,⟨(R (R Z2161 u46 46) u58 58),Z7074,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3830⟩,⟨⟨(R u71 Z326 71),Z5097,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5683 u100 100),Z1235,Z1235⟩,⟨(R Z2741 u54 54),Z7539,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z4203⟩,⟨⟨Z632,(R Z5210 u100 100),Z632,Z632⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5854 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z3353,(R Z4434 u107 107)⟩,⟨⟨(R u26 Z873 26),(R Z5449 u100 100),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1937,Z6823,Z1937,Z1937⟩,Z3645,(R Z4575 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z4992 u100 100) u106 106),Z141,Z141⟩,⟨Z1115,(R (R Z5611 u106 106) u114 114),Z1115,Z1115⟩,⟨(R u111 Z2334 111),Z7266,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3879⟩,⟨⟨(R u71 Z364 71),Z5119,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u26 Z1305 26),(R Z5714 u106 106),(R u26 Z1305 26),(R u26 Z1305 26)⟩,Z2826,Z4239⟩,⟨⟨(R Z677 u46 46),Z5242,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1712,Z6471,Z1712,Z1712⟩,Z3428,(R (R Z4475 u100 100) u106 106)⟩,⟨⟨Z938,(R (R Z5475 u107 107) u114 114),Z938,Z938⟩,⟨Z1977,Z6886,Z1977,Z1977⟩,Z3696,(R Z4627 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4695,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z987 28),Z5516,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2046,Z6926,Z2046,Z2046⟩,Z3760⟩,⟨⟨Z269,(R Z5024 u107 107),Z269,Z269⟩,⟨Z1182,(R Z5640 u114 114),Z1182,Z1182⟩,⟨(R u121 Z2547 121),(R Z7342 u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4096 u112 112)⟩,⟨⟨(R u65 Z431 65),(R (R Z5148 u106 106) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1484 95),(R (R Z5775 u106 106) u114 114),(R u95 Z1484 95),(R u95 Z1484 95)⟩,(R u57 Z2945 57),(R Z4346 u114 114)⟩,⟨⟨Z772,(R (R Z5279 u107 107) u114 114),Z772,Z772⟩,⟨(R (R Z1815 u100 100) u107 107),Z6750,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3521,(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4924,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5545 u106 106) u114 114),Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z7016,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3805⟩,⟨⟨(R u7 Z306 7),(R Z5066 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1222,(R (R Z5667 u100 100) u106 106),Z1222,Z1222⟩,⟨(R u116 Z2643 116),(R Z7482 u119 119),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4166 u114 114)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5168,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5818 u112 112),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,(R u126 Z3207 126),(R Z4399 u114 114)⟩,⟨⟨(R u65 Z840 65),(R Z5434 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1900,Z6788,Z1900,Z1900⟩,Z3591,(R Z4559 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4969 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1081,(R (R Z5591 u100 100) u112 112),Z1081,Z1081⟩,⟨(R Z2213 u44 44),Z7145,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3840⟩,⟨⟨Z334,(R Z5103 u100 100),Z334,Z334⟩,⟨(R u121 Z1274 121),(R (R Z5689 u100 100) u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2766 u119 119) u125 125),Z7583,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩,Z4212⟩,⟨⟨(R Z649 u79 79),Z5219,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u1 Z1672 1),Z5979,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3373,(R Z4443 u112 112)⟩,⟨⟨(R u26 Z881 26),(R Z5458 u114 114),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6833,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3653,(R Z4580 u106 106)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4996 u100 100) u114 114),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1126 u94 94),(R Z5617 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u126 Z2382 126),(R Z7286 u119 119),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z4062⟩,⟨⟨(R u71 Z368 71),Z5123,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1349 28),(R (R Z5732 u112 112) u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2849 u63 63),Z4315⟩,⟨⟨Z685,(R (R Z5248 u100 100) u106 106),Z685,Z685⟩,⟨Z1726,Z6713,Z1726,Z1726⟩,Z3454,(R Z4483 u100 100)⟩,⟨⟨Z947,(R Z5482 u114 114),Z947,Z947⟩,⟨(R u7 Z1990 7),Z6890,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3712,(R (R Z4651 u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4711,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R (R Z5523 u100 100) u107 107),Z1002,Z1002⟩,⟨Z2050,Z6941,Z2050,Z2050⟩,Z3764⟩,⟨⟨Z289,(R Z5037 u112 112),Z289,Z289⟩,⟨Z1197,(R (R Z5653 u100 100) u106 106),Z1197,Z1197⟩,⟨(R Z2556 u114 114),Z7383,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z4123⟩,⟨⟨(R u76 Z467 76),(R Z5152 u106 106),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 Z1504 62),(R (R Z5789 u107 107) u112 112),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u121 Z2961 121),Z4371⟩,⟨⟨(R Z781 u12 12),(R (R Z5292 u112 112) u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1822,Z6758,Z1822,Z1822⟩,Z3533,Z4523⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4932,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R (R Z5552 u107 107) u112 112),Z1054,Z1054⟩,⟨(R u57 Z2099 57),Z7037,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3821⟩,⟨⟨(R u7 Z315 7),Z5088,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1226,(R (R (R Z5673 u100 100) u107 107) u112 112),Z1226,Z1226⟩,⟨(R u124 (R u116 Z2697 116) 124),Z7495,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z4172⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5174 u112 112),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5825 u114 114),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,Z3319,Z4407⟩,⟨⟨(R u65 Z849 65),Z5439,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,Z6798,Z1919,Z1919⟩,Z3596,(R (R Z4564 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4979 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1100 u54 54),(R Z5595 u100 100),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7173,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3866⟩,⟨⟨(R u7 Z340 7),(R Z5109 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R (R Z5695 u100 100) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7626 u119 119),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,(R Z4220 u107 107)⟩,⟨⟨Z654,Z5232,Z654,Z654⟩,⟨(R u65 Z1694 65),Z6247,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3384,Z4450⟩,⟨⟨(R Z911 u90 90),(R Z5465 u106 106),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1966,(R Z6862 u119 119),Z1966,Z1966⟩,Z3663,(R (R Z4595 u107 107) u112 112)⟩⟩,⟨⟨⟨Z194,(R Z5002 u106 106),Z194,Z194⟩,⟨(R u7 Z1132 7),(R Z5621 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z7301,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z4068⟩,⟨⟨Z387,(R (R Z5129 u100 100) u107 107),Z387,Z387⟩,⟨(R u95 Z1384 95),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u95 Z1384 95),(R u95 Z1384 95)⟩,Z2888,(R Z4323 u100 100)⟩,⟨⟨Z696,(R (R Z5252 u100 100) u114 114),Z696,Z696⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z6718,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,Z3469,(R (R Z4488 u100 100) u112 112)⟩,⟨⟨Z968,(R Z5489 u112 112),Z968,Z968⟩,⟨(R u71 Z2010 71),Z6896,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3718,(R Z4659 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4676 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R Z5496 u114 114),Z973,Z973⟩,⟨Z2030,Z6910,Z2030,Z2030⟩,Z3737⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5014 u106 106) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5629,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7320,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z4079⟩,⟨⟨(R u65 Z418 65),(R Z5134 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 (R u26 Z1405 26) 28),(R Z5763 u106 106),(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,(R u116 Z2917 116),(R Z4332 u106 106)⟩,⟨⟨(R Z704 u94 94),(R (R Z5268 u106 106) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),Z6732,(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,Z3500,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4910,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1012 116),(R Z5528 u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R (R Z2077 u100 100) u112 112),Z6965,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3782⟩,⟨⟨Z295,Z5058,Z295,Z295⟩,⟨Z1207,(R Z5658 u100 100),Z1207,Z1207⟩,⟨Z2613,Z7418,Z2613,Z2613⟩,(R Z4142 u100 100)⟩,⟨⟨Z509,(R (R Z5159 u107 107) u114 114),Z509,Z509⟩,⟨(R u62 Z1515 62),(R (R Z5798 u107 107) u112 112),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u57 Z3033 57),(R Z4384 u106 106)⟩,⟨⟨Z798,(R Z5419 u100 100),Z798,Z798⟩,⟨(R (R Z1843 u44 44) u52 52),Z6774,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z3550,Z4534⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4956 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,(R Z5572 u114 114),Z1072,Z1072⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7060,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3827⟩,⟨⟨(R u71 Z321 71),(R Z5093 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1232,(R (R Z5680 u100 100) u112 112),Z1232,Z1232⟩,⟨Z2719,Z7515,Z2719,Z2719⟩,Z4196⟩,⟨⟨Z615,Z5183,Z615,Z615⟩,⟨(R u28 Z1623 28),(R (R Z5839 u112 112) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z3341,(R Z4430 u106 106)⟩,⟨⟨Z859,(R Z5446 u100 100),Z859,Z859⟩,⟨Z1925,Z6810,Z1925,Z1925⟩,Z3632,(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R (R Z5608 u106 106) u107 107),Z1106,Z1106⟩,⟨(R u111 Z2325 111),Z7210,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3876⟩,⟨⟨(R u71 Z361 71),Z5116,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 (R u26 Z1299 26) 28),(R (R Z5710 u106 106) u112 112),(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨(R u126 Z2813 126),Z7798,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4232 u114 114)⟩,⟨⟨Z664,Z5239,Z664,Z664⟩,⟨(R u65 Z1703 65),Z6383,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3422,(R Z4472 u100 100)⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z5470 u106 106),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1973,(R Z6877 u119 119),Z1973,Z1973⟩,Z3679,(R Z4610 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4683 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z981 28),(R Z5511 u106 106),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2041,Z6920,Z2041,Z2041⟩,Z3756⟩,⟨⟨Z247,(R Z5021 u107 107),Z247,Z247⟩,⟨(R u71 Z1167 71),(R Z5635 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2518 57),Z7336,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u65 Z427 65),(R Z5142 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u31 31),(R (R Z5770 u106 106) u112 112),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u57 Z2941 57),(R Z4342 u112 112)⟩,⟨⟨Z758,(R Z5273 u106 106),Z758,Z758⟩,⟨Z1788,Z6743,Z1788,Z1788⟩,Z3506,(R Z4500 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4916,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R (R Z5542 u106 106) u107 107),Z1027,Z1027⟩,⟨(R (R Z2081 u100 100) u112 112),Z6977,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3789⟩,⟨⟨(R u7 Z302 7),(R Z5063 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1217,(R (R Z5664 u100 100) u106 106),Z1217,Z1217⟩,⟨(R Z2637 u52 52),Z7469,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4154 u107 107)⟩,⟨⟨(R Z518 u12 12),(R Z5165 u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1520 62),(R Z5808 u107 107),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4394 u112 112)⟩,⟨⟨(R u1 Z814 1),Z5428,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z6785,Z1893,Z1893⟩,Z3570,(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4961,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R (R Z5588 u100 100) u106 106),Z1077,Z1077⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7075,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3831⟩,⟨⟨(R u71 Z329 71),Z5098,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5684 u100 100),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2744 u54 54),Z7541,(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R Z4206 u100 100)⟩,⟨⟨Z635,(R Z5212 u106 106),Z635,Z635⟩,⟨Z1659,(R Z5857 u114 114),Z1659,Z1659⟩,Z3355,(R Z4435 u107 107)⟩,⟨⟨(R u26 Z875 26),(R Z5450 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6824,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3647,(R Z4576 u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4993 u100 100) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1118,(R Z5612 u106 106),Z1118,Z1118⟩,⟨(R u111 Z2336 111),Z7267,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3881⟩,⟨⟨(R u71 Z365 71),(R Z5120 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u26 Z1313 26) u58 58),(R (R Z5718 u107 107) u112 112),(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,Z2829,Z4242⟩,⟨⟨(R Z678 u46 46),Z5243,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1715,Z6603,Z1715,Z1715⟩,Z3446,(R (R Z4476 u100 100) u106 106)⟩,⟨⟨Z940,(R Z5476 u107 107),Z940,Z940⟩,⟨(R u7 Z1981 7),Z6887,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3707,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4698,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,Z5518,Z997,Z997⟩,⟨Z2047,Z6927,Z2047,Z2047⟩,Z3761⟩,⟨⟨Z270,(R Z5026 u107 107),Z270,Z270⟩,⟨Z1191,Z5643,Z1191,Z1191⟩,⟨(R u121 Z2548 121),Z7347,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4099 u114 114)⟩,⟨⟨Z440,(R Z5149 u106 106),Z440,Z440⟩,⟨(R u95 Z1485 95),(R (R Z5776 u106 106) u114 114),(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R u57 Z2946 57),(R Z4348 u114 114)⟩,⟨⟨Z774,(R Z5282 u107 107),Z774,Z774⟩,⟨(R (R Z1816 u100 100) u107 107),Z6751,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z3524,(R Z4514 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4925 u100 100),Z35,Z35⟩,⟨Z1049,(R Z5546 u106 106),Z1049,Z1049⟩,⟨(R u57 Z2089 57),Z7017,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3806⟩,⟨⟨(R u7 Z308 7),(R Z5067 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1223,(R (R Z5668 u100 100) u106 106),Z1223,Z1223⟩,⟨(R u116 Z2649 116),Z7489,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4167 u114 114)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5169,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5820 u112 112),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4400 u114 114)⟩,⟨⟨(R u65 Z843 65),Z5435,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,(R Z6792 u119 119),Z1902,Z1902⟩,Z3593,(R (R Z4561 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4972 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R Z5592 u100 100) u114 114),Z1082,Z1082⟩,⟨(R (R Z2214 u44 44) u47 47),Z7147,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3841⟩,⟨⟨(R u7 Z335 7),(R Z5105 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z5690 u100 100) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2767 u119 119) u125 125),Z7605,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩,(R Z4214 u106 106)⟩,⟨⟨(R Z651 u79 79),Z5222,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1675 1),Z5999,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z3375,(R Z4446 u114 114)⟩,⟨⟨(R u26 Z882 26),Z5460,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1951,Z6834,Z1951,Z1951⟩,Z3656,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4997 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1127 u94 94),(R (R Z5618 u107 107) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u126 Z2384 126),Z7294,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z4063⟩,⟨⟨(R u71 Z369 71),Z5124,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 Z1378 95),(R Z5738 u114 114),(R u95 Z1378 95),(R u95 Z1378 95)⟩,(R Z2850 u63 63),Z4316⟩,⟨⟨Z687,(R (R Z5249 u100 100) u107 107),Z687,Z687⟩,⟨Z1728,Z6714,Z1728,Z1728⟩,Z3455,(R (R Z4485 u100 100) u112 112)⟩,⟨⟨Z952,Z5484,Z952,Z952⟩,⟨(R u7 Z1993 7),Z6893,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3713,(R (R Z4652 u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4904,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1003 116),(R Z5524 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2052,Z6946,Z2052,Z2052⟩,Z3775⟩,⟨⟨Z290,(R Z5042 u114 114),Z290,Z290⟩,⟨Z1200,(R (R Z5654 u100 100) u107 107),Z1200,Z1200⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7387 u119 119),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4124⟩,⟨⟨(R u76 Z477 76),(R Z5153 u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 (R u26 Z1507 26) 62),(R (R Z5790 u107 107) u114 114),(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,(R u121 Z2962 121),(R Z4374 u100 100)⟩,⟨⟨(R Z783 u12 12),(R Z5293 u112 112),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1825,Z6759,Z1825,Z1825⟩,Z3534,(R Z4527 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4934,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,(R Z5556 u107 107),Z1056,Z1056⟩,⟨(R u121 Z2126 121),Z7038,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3823⟩,⟨⟨(R u7 Z316 7),Z5089,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1228,(R (R (R Z5674 u100 100) u107 107) u114 114),Z1228,Z1228⟩,⟨(R u116 Z2699 116),Z7496,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z4176⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5175 u112 112),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u95 (R Z1600 u79 79) 95),Z5828,(R u95 (R Z1600 u79 79) 95),(R u95 (R Z1600 u79 79) 95)⟩,Z3326,Z4408⟩,⟨⟨(R u65 Z851 65),Z5440,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1920,Z6799,Z1920,Z1920⟩,Z3613,(R (R Z4566 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4981 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u54 54),(R Z5598 u106 106),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7181,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3868⟩,⟨⟨(R u7 Z341 7),Z5110,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u90 90),(R Z5698 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2800 126),Z7662,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4223⟩,⟨⟨Z655,(R Z5235 u100 100),Z655,Z655⟩,⟨(R u65 Z1695 65),Z6271,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3385,Z4451⟩,⟨⟨(R (R Z912 u90 90) u114 114),(R (R Z5466 u106 106) u112 112),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,⟨Z1968,Z6863,Z1968,Z1968⟩,Z3671,(R (R Z4596 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5003 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5622 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u111 (R (R Z2449 u79 79) u107 107) 111) u112 112),Z7302,(R (R u111 (R (R Z2449 u79 79) u107 107) 111) u112 112),(R (R u111 (R (R Z2449 u79 79) u107 107) 111) u112 112)⟩,Z4071⟩,⟨⟨(R u1 Z389 1),(R Z5130 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R (R Z5755 u106 106) u107 107) u114 114),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4326⟩,⟨⟨(R Z699 u94 94),(R Z5253 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6723,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,Z3470,(R (R Z4489 u100 100) u114 114)⟩,⟨⟨Z969,(R Z5490 u112 112),Z969,Z969⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z6900 u119 119),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,Z3719,(R Z4660 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4679 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z975 28),Z5500,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2033,Z6911,Z2033,Z2033⟩,Z3738⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5015 u106 106) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5632 u112 112) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2507,Z7326,Z2507,Z2507⟩,Z4080⟩,⟨⟨(R u65 Z421 65),(R Z5135 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u60 60),(R Z5765 u106 106),(R (R u28 (R Z1419 u12 12) 28) u60 60),(R (R u28 (R Z1419 u12 12) 28) u60 60)⟩,(R u116 Z2923 116),(R Z4334 u107 107)⟩,⟨⟨(R u7 Z707 7),(R (R Z5270 u106 106) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,Z6733,Z1765,Z1765⟩,Z3501,(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4911 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 Z1015 116),(R Z5529 u100 100),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6966,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3783⟩,⟨⟨Z296,Z5059,Z296,Z296⟩,⟨Z1210,(R Z5659 u100 100),Z1210,Z1210⟩,⟨Z2626,Z7437,Z2626,Z2626⟩,(R Z4144 u100 100)⟩,⟨⟨Z512,(R Z5160 u107 107),Z512,Z512⟩,⟨(R u62 Z1516 62),(R (R Z5802 u107 107) u114 114),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u57 Z3034 57),(R Z4387 u107 107)⟩,⟨⟨(R u76 Z801 76),(R Z5421 u106 106),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6779,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3564,Z4535⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4957 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1073,(R Z5573 u114 114),Z1073,Z1073⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7061,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3828⟩,⟨⟨(R u71 Z322 71),(R Z5095 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1233,(R (R Z5681 u100 100) u114 114),Z1233,Z1233⟩,⟨Z2735,Z7516,Z2735,Z2735⟩,Z4199⟩,⟨⟨Z621,Z5184,Z621,Z621⟩,⟨(R (R Z1630 u31 31) u64 64),(R (R Z5840 u112 112) u114 114),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,Z3351,(R Z4431 u106 106)⟩,⟨⟨Z864,(R (R Z5447 u100 100) u112 112),Z864,Z864⟩,⟨Z1928,Z6811,Z1928,Z1928⟩,Z3642,(R Z4572 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4988,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R Z5609 u106 106),Z1112,Z1112⟩,⟨Z2330,Z7222,Z2330,Z2330⟩,Z3877⟩,⟨⟨(R u71 Z362 71),(R Z5117 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 (R u26 Z1300 26) 28),(R (R Z5711 u106 106) u114 114),(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨(R u126 Z2818 126),Z7818,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4235⟩,⟨⟨(R Z675 u46 46),(R Z5240 u112 112),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1704 65),Z6407,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3425,(R (R Z4473 u100 100) u106 106)⟩,⟨⟨Z917,(R Z5473 u107 107),Z917,Z917⟩,⟨Z1975,Z6884,Z1975,Z1975⟩,Z3689,(R Z4612 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4684 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R Z5512 u107 107),Z982,Z982⟩,⟨Z2042,Z6924,Z2042,Z2042⟩,Z3758⟩,⟨⟨Z267,(R (R Z5022 u107 107) u112 112),Z267,Z267⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5638 u114 114),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u57 Z2521 57),Z7337,(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u65 Z428 65),Z5143,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u31 31),(R (R Z5771 u106 106) u112 112),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u57 Z2942 57),(R Z4343 u112 112)⟩,⟨⟨Z761,(R Z5274 u106 106),Z761,Z761⟩,⟨(R (R Z1813 u100 100) u107 107),Z6748,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z3517,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4917,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5543 u106 106),Z1032,Z1032⟩,⟨(R (R Z2082 u100 100) u112 112),Z6986,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3801⟩,⟨⟨(R u7 Z304 7),(R Z5064 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1219,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1219,Z1219⟩,⟨(R Z2638 u52 52),(R Z7473 u119 119),(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4156 u107 107)⟩,⟨⟨(R u76 Z522 76),(R Z5166 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u95 Z1580 95),(R Z5811 u107 107),(R u95 Z1580 95),(R u95 Z1580 95)⟩,(R u62 Z3183 62),(R Z4395 u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z5431 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z6786,Z1894,Z1894⟩,Z3585,(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4963,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1078,(R (R Z5589 u100 100) u107 107),Z1078,Z1078⟩,⟨(R (R Z2210 u44 44) u47 47),Z7077,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3833⟩,⟨⟨(R u71 Z332 71),Z5099,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2755,Z7547,Z2755,Z2755⟩,(R Z4208 u100 100)⟩,⟨⟨(R Z646 u79 79),(R Z5215 u112 112),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u1 Z1663 1),Z5863,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z3357,Z4439⟩,⟨⟨Z877,(R Z5451 u100 100),Z877,Z877⟩,⟨(R (R Z1948 u46 46) u54 54),Z6831,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3649,(R Z4578 u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4994 u100 100),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1123 u94 94),(R Z5613 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2339,Z7273,Z2339,Z2339⟩,Z4055⟩,⟨⟨(R u71 Z366 71),(R Z5121 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R (R Z5719 u107 107) u114 114),Z1341,Z1341⟩,Z2832,Z4243⟩,⟨⟨Z682,Z5244,Z682,Z682⟩,⟨Z1723,Z6611,Z1723,Z1723⟩,Z3451,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨Z941,(R Z5478 u107 107),Z941,Z941⟩,⟨(R u7 Z1984 7),Z6888,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3708,Z4635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4699,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,(R Z5521 u100 100),Z999,Z999⟩,⟨Z2048,Z6938,Z2048,Z2048⟩,Z3762⟩,⟨⟨Z287,Z5031,Z287,Z287⟩,⟨Z1193,Z5644,Z1193,Z1193⟩,⟨(R u121 Z2550 121),Z7372,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4103⟩,⟨⟨(R u26 Z450 26),(R (R Z5150 u106 106) u112 112),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u95 Z1487 95),(R Z5780 u106 106),(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R u57 Z2947 57),Z4350⟩,⟨⟨(R Z779 u12 12),(R Z5285 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1817 u107 107),Z6756,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3530,(R Z4516 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4930 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1050,(R Z5547 u106 106),Z1050,Z1050⟩,⟨(R u57 Z2095 57),Z7022,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3808⟩,⟨⟨(R u7 Z310 7),Z5068,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1224,(R (R Z5669 u100 100) u106 106),Z1224,Z1224⟩,⟨Z2655,Z7490,Z2655,Z2655⟩,(R Z4168 u114 114)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5172 u112 112) u114 114),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5823 u114 114),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,Z3317,Z4403⟩,⟨⟨(R u65 Z845 65),(R Z5436 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1903,Z6793,Z1903,Z1903⟩,Z3594,(R (R Z4562 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4973 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1087,(R Z5593 u100 100),Z1087,Z1087⟩,⟨Z2295,Z7153,Z2295,Z2295⟩,Z3854⟩,⟨⟨(R u7 Z336 7),Z5107,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R (R Z5693 u100 100) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2769 u119 119) u125 125),Z7607,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩,(R Z4215 u106 106)⟩,⟨⟨Z652,(R Z5223 u100 100),Z652,Z652⟩,⟨(R u65 Z1689 65),Z6031,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3376,(R Z4447 u114 114)⟩,⟨⟨Z891,Z5461,Z891,Z891⟩,⟨Z1960,Z6857,Z1960,Z1960⟩,Z3658,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4998 u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1128 u94 94),(R (R Z5619 u107 107) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u126 Z2394 126),Z7299,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4064⟩,⟨⟨(R u71 Z370 71),(R Z5127 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 Z1379 95),(R Z5739 u114 114),(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R Z2851 u63 63),Z4319⟩,⟨⟨Z691,(R Z5250 u100 100),Z691,Z691⟩,⟨Z1729,Z6715,Z1729,Z1729⟩,Z3456,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z964,Z5485,Z964,Z964⟩,⟨(R u7 Z1996 7),Z6894,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3715,(R Z4654 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4906,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1006 116),(R (R Z5525 u100 100) u112 112),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2053,Z6952,Z2053,Z2053⟩,Z3776⟩,⟨⟨Z292,(R Z5043 u114 114),Z292,Z292⟩,⟨Z1203,(R Z5655 u100 100),Z1203,Z1203⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7404,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4130⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5154 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u62 Z1509 62),(R Z5793 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u121 Z2963 121),(R Z4375 u100 100)⟩,⟨⟨(R Z784 u12 12),(R Z5300 u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1831,(R Z6763 u119 119),Z1831,Z1831⟩,Z3545,(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4952,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,Z5563,Z1058,Z1058⟩,⟨(R u121 Z2128 121),Z7041,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3824⟩,⟨⟨(R u7 Z317 7),(R Z5090 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1229,(R (R Z5675 u100 100) u107 107),Z1229,Z1229⟩,⟨(R u124 (R u116 Z2701 116) 124),Z7504,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,Z4178⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5178 u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1606,Z5829,Z1606,Z1606⟩,Z3328,Z4412⟩,⟨⟨(R u65 Z853 65),(R Z5443 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1921,Z6800,Z1921,Z1921⟩,Z3615,(R (R Z4567 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4982 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u54 54),(R Z5599 u107 107),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2320 u46 46),Z7195,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3873⟩,⟨⟨(R u7 Z342 7),Z5111,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5699 u100 100),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R u126 Z2806 126),Z7705,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4227 u112 112)⟩,⟨⟨Z657,Z5236,Z657,Z657⟩,⟨(R u65 Z1698 65),Z6275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3386,Z4455⟩,⟨⟨(R Z913 u114 114),(R (R Z5467 u106 106) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1969,Z6864,Z1969,Z1969⟩,Z3674,(R (R Z4598 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5006 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5626 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),Z7307,(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u1 Z392 1),(R (R Z5131 u100 100) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R u26 Z1395 26) 28),(R (R Z5756 u106 106) u107 107),(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4327⟩,⟨⟨(R Z701 u94 94),(R Z5254 u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6725,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3471,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z970,(R Z5491 u112 112),Z970,Z970⟩,⟨(R u71 Z2016 71),Z6901,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3722,(R Z4662 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21471 ok21471)
