import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s27236 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469720092) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 8265096207105371308084) (lf 7046766631) (lf 7046766631)) (node (lf 5436465227) (lf 137998776123414) (lf 5436465227) (lf 5436465227)) (node (lf 1121531563521933528) (lf 792724797103849508) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1400971) (lf 12885737536) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 8855392024062220468288) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076770979996205891734) (lf 138001863180350) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391797) (lf 8560262135479863541828) (lf 3391797) (lf 3391797))) (node (node (lf 12013707411) (lf 837755298638151708) (lf 12013707411) (lf 12013707411)) (node (lf 137451504287914) (lf 9150539935839179931724) (lf 137451504287914) (lf 137451504287914)) (node (lf 123709957996704) (lf 6494001586253917896712) (lf 123709957996704) (lf 123709957996704)) (lf 3408255)) (node (node (lf 1302559) (lf 9150503887250951602216) (lf 1302559) (lf 1302559)) (node (lf 113263053914246) (lf 1117015860944093280) (lf 113263053914246) (lf 113263053914246)) (node (lf 7584178279) (lf 972854491231846412) (lf 7584178279) (lf 7584178279)) (lf 1008905281906409524))) (node (node (node (lf 1597575) (lf 11275026472) (lf 1597575) (lf 1597575)) (node (lf 127554691580040) (lf 9372062981116543303732) (lf 127554691580040) (lf 127554691580040)) (node (lf 999913480378728646) (lf 1130517866014703642) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3318163) (lf 8560054953404329705510) (lf 3318163) (lf 3318163))) (node (node (lf 253969) (lf 116561923440716) (lf 253969) (lf 253969)) (node (lf 132504104607917) (lf 105560230641728) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930391) (lf 1130531063107223622) (lf 136904298930391) (lf 136904298930391)) (lf 3293511)) (node (node (lf 117110136348821) (lf 918820092736274460) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362477601) (lf 1008922871206723668) (lf 4362477601) (lf 4362477601)) (node (lf 9003074085041039229124) (lf 891787497708175368) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 14228217940)) (node (node (lf 999887088878043286) (lf 92366091108392) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 44535120437257) (lf 1130480481410842632) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657386792259289136) (lf 720657308400746516) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 105560230330375))) (node (node (node (lf 9463472261) (lf 131952938975276) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 918836585410691130) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080978823360118928) (lf 138001863180324) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3260687) (lf 8560262118987189125158) (lf 3260687) (lf 3260687))) (node (node (lf 1433735) (lf 123159664394326) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 116554273030216) (lf 12148170899) (lf 12148170899)) (node (lf 794653) (lf 7453115184498247565320) (lf 794653) (lf 794653)) (lf 3277151)) (node (node (lf 32437539397651) (lf 1144000075715526684) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161633475) (lf 1117009263874359380) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 7674755336560062316552) (lf 62129454243913) (lf 62129454243913)) (lf 17046757502)) (node (node (lf 1335331) (lf 7822338316140471222316) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 1130484879725854732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 747680005676646422) (lf 2007219) (lf 2007219)) (lf 117657073172566))) (node (node (node (lf 40134926016521) (lf 105565599039546) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719403) (lf 1144016568390074426) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070630109332) (lf 1130500274902138922) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162407) (lf 936857579513495614) (lf 3162407) (lf 3162407))) (node (node (lf 9731940489) (lf 136354475212896) (lf 9731940489) (lf 9731940489)) (node (lf 7986470951) (lf 1117015860944044104) (lf 7986470951) (lf 7986470951)) (node (lf 1144037465621446862) (lf 7453160220494521352200) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3441009)) (node (node (lf 837756402512576650) (lf 7527136365566029725736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840311429) (lf 1144037459110920282) (lf 125907840311429) (lf 125907840311429)) (node (lf 132506789388457) (lf 7305577262904345001996) (lf 132506789388457) (lf 132506789388457)) (lf 1026913083346157608)) (node (node (lf 2751782947) (lf 837768493851426868) (lf 2751782947) (lf 2751782947)) (node (lf 44535388872717) (lf 1130491477332590612) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523817079) (lf 8560262110191096102934) (lf 8523817079) (lf 8523817079)) (lf 136348770959462)))) (node (node (node (node (lf 286739) (lf 10469851164) (lf 286739) (lf 286739)) (node (lf 2751766537) (lf 9371900851529957670964) (lf 2751766537) (lf 2751766537)) (node (lf 5302214727) (lf 1130517865746268182) (lf 5302214727) (lf 5302214727)) (node (lf 2056429) (lf 1044926379994693668) (lf 2056429) (lf 2056429))) (node (node (lf 80999653353768227677749252) (lf 139650862661696) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 1008911876090445888) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348821) (lf 138003205521470) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277113) (lf 8191327255104513048646) (lf 3277113) (lf 3277113))) (node (node (lf 14161207443) (lf 864776896402423836) (lf 14161207443) (lf 14161207443)) (node (lf 4362592315) (lf 112157300310092) (lf 4362592315) (lf 4362592315)) (node (lf 7181492323) (lf 7453232278088559411208) (lf 7181492323) (lf 7181492323)) (lf 11275395112)) (node (node (lf 2080595991) (lf 954855487093506088) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 9372026976508780085344) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523751527) (lf 882782497342472204) (lf 8523751527) (lf 8523751527)) (lf 1116991672963498036))) (node (node (node (lf 1335443) (lf 11275157544) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 864793389076840506) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192781) (lf 1130496975696117792) (lf 62128917192781) (lf 62128917192781)) (node (lf 3211529) (lf 972868784883220518) (lf 3211529) (lf 3211529))) (node (node (lf 385055) (lf 131955086458956) (lf 385055) (lf 385055)) (node (lf 132503030800529) (lf 1116998268758081600) (lf 132503030800529) (lf 132503030800529)) (node (lf 136354476007638) (lf 1130531063375659082) (lf 136354476007638) (lf 136354476007638)) (lf 3162443)) (node (node (lf 954862087519248530) (lf 9371864809538799108124) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953452704) (lf 1117009263874228308) (lf 12953452704) (lf 12953452704)) (node (lf 1099008067021611204) (lf 999873890375680008) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 1138778)) (node (node (lf 10625756950164884652048) (lf 9150666016837537234984) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333810761) (lf 1130491476527284232) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789224625) (lf 7305793440084505690132) (lf 132506789224625) (lf 132506789224625)) (lf 9328869448))) (node (node (node (lf 13221601413) (lf 12080185396) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 9371909862027747311674) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704933395) (lf 138003608223780) (lf 5704933395) (lf 5704933395)) (node (lf 3162391) (lf 7305793452179133595690) (lf 3162391) (lf 3162391))) (node (node (lf 1695919) (lf 136353804124246) (lf 1695919) (lf 1695919)) (node (lf 3557187605) (lf 1144030862041055304) (lf 3557187605) (lf 3557187605)) (node (lf 1826911) (lf 666607514057605128) (lf 1826911) (lf 1826911)) (lf 3391845)) (node (node (lf 50031738707987) (lf 1144000075715624988) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412161093) (lf 117654590013526) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273269289) (lf 8560226073697495678984) (lf 57731273269289) (lf 57731273269289)) (lf 85771235688476)) (node (node (lf 11476983971) (lf 9371900847131911159852) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 137998104821772) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 8560036930209727168534) (lf 2023603) (lf 2023603)) (lf 9328967770))) (node (node (node (lf 9740205152082650513412) (lf 123157785346106) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154468903) (lf 105559156654144) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 1130514568553513002) (lf 1761367) (lf 1761367)) (node (lf 3162411) (lf 1044946171204288574) (lf 3162411) (lf 3162411))) (node (node (lf 10805715081) (lf 136354743648356) (lf 10805715081) (lf 10805715081)) (node (lf 532521) (lf 1117018059967332424) (lf 532521) (lf 532521)) (node (lf 9371954918370892693662) (lf 693629113566707720) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3539315)) (node (node (lf 2214830107) (lf 9371810772940340330536) (lf 2214830107) (lf 2214830107)) (node (lf 1026932878448541828) (lf 131948912361562) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957033566376) (lf 8191020978444014092300) (lf 131957033566376) (lf 131957033566376)) (lf 1116985075893731368)) (node (node (lf 783718705347707014) (lf 8265006135112823734324) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130305886871749) (lf 1130500273425743892) (lf 130305886871749) (lf 130305886871749)) (node (lf 1040503) (lf 8191102050933888303130) (lf 1040503) (lf 1040503)) (lf 131950724382826)))) (node (node (node (node (lf 1106053) (lf 94569274638376) (lf 1106053) (lf 1106053)) (node (lf 7046766601) (lf 98963160776756) (lf 7046766601) (lf 7046766601)) (node (lf 647239) (lf 137999044345882) (lf 647239) (lf 647239)) (node (lf 1720444884563509310) (lf 891820483057057828) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 112710479093893) (lf 737352) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030849709) (lf 1116998268757950528) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 1130514570298343492) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277119) (lf 8191327260602071187536) (lf 3277119) (lf 3277119))) (node (node (lf 1220629) (lf 954848888547246108) (lf 1220629) (lf 1220629)) (node (lf 8523341883) (lf 1008918473562914892) (lf 8523341883) (lf 8523341883)) (node (lf 1876069) (lf 765686707604766728) (lf 1876069) (lf 1876069)) (lf 12080734260)) (node (node (lf 6375596055) (lf 92366091010088) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 131948912394342) (lf 48933703852103) (lf 48933703852103)) (node (lf 7181492303) (lf 7674728317161321299980) (lf 7181492303) (lf 7181492303)) (lf 102263641817146))) (node (node (node (lf 1089541) (lf 98967589650476) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 8855301948771138011194) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298487312) (lf 1130512368859136032) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3178765) (lf 7674728331454972461094) (lf 3178765) (lf 3178765))) (node (node (lf 1187975) (lf 123159530176596) (lf 1187975) (lf 1187975)) (node (lf 8855301943827497320592) (lf 954875276826345544) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107521051) (lf 1130525566756962392) (lf 6107521051) (lf 6107521051)) (lf 3178833)) (node (node (lf 10256777031044682629126) (lf 954848890023739420) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033730115) (lf 9371954912317672259668) (lf 5033730115) (lf 5033730115)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663)) (lf 15301959780)) (node (node (lf 123708011454623) (lf 810742498040643628) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485877828) (lf 1130500272620437512) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506722107568) (lf 7969885233938512265236) (lf 132506722107568) (lf 132506722107568)) (lf 954875280517398604))) (node (node (node (lf 319495) (lf 12080332852) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 1116994970223067194) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916691) (lf 137999849865254) (lf 14295916691) (lf 14295916691)) (node (lf 3277083) (lf 7305793455477668479024) (lf 3277083) (lf 3277083))) (node (node (lf 2214731789) (lf 868442) (lf 2214731789) (lf 2214731789)) (node (lf 134152566751380) (lf 1117010363385823304) (lf 134152566751380) (lf 134152566751380)) (node (lf 69825364451415) (lf 7674512142180183867400) (lf 69825364451415) (lf 69825364451415)) (lf 3539301)) (node (node (lf 85232590957989897410068490) (lf 810740297943646248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 8855446079352376918102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500738601) (lf 5682263784414951669772) (lf 66527500738601) (lf 66527500738601)) (lf 1080949681804935196)) (node (node (lf 15235113123) (lf 94565114265644) (lf 15235113123) (lf 15235113123)) (node (lf 113263389532298) (lf 137998105034764) (lf 113263389532298) (lf 113263389532298)) (node (lf 1859795) (lf 1044917583901868054) (lf 1859795) (lf 1859795)) (lf 136348770959450))) (node (node (node (lf 92368171745412) (lf 139650460008506) (lf 92368171745412) (lf 92368171745412)) (node (lf 385063) (lf 918839883140268096) (lf 385063) (lf 385063)) (node (lf 103367511432038939215151174) (lf 1130531061228175402) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3440941) (lf 7969885260326791331908) (lf 3440941) (lf 3440941))) (node (node (lf 14027071633) (lf 16643981418) (lf 14027071633) (lf 14027071633)) (node (lf 8120705077) (lf 139646433280072) (lf 8120705077) (lf 8120705077)) (node (lf 6510338081) (lf 792708304429416456) (lf 6510338081) (lf 6510338081)) (lf 3424633)) (node (node (lf 88521223397525) (lf 1026913080728682536) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687899719) (lf 136347495776346) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181262891) (lf 7231799293808627335180) (lf 7181262891) (lf 7181262891)) (lf 94567328956460)) (node (node (lf 1384489) (lf 1008905279020531764) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 1130514567077117972) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114800375) (lf 8191291202118238208026) (lf 17114800375) (lf 17114800375)) (lf 1144046256076603504)))) (node (node (node (node (lf 1597573) (lf 11274879016) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 1008905279423381556) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966989007) (lf 137999044558874) (lf 14966989007) (lf 14966989007)) (node (lf 3195139) (lf 999907975236206628) (lf 3195139) (lf 3195139))) (node (node (lf 7526974222789667537028) (lf 868424) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751766697) (lf 9150593972437638709312) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426865737) (lf 1130514570432561222) (lf 66526426865737) (lf 66526426865737)) (lf 3342661)) (node (node (lf 117108525670547) (lf 85768752660508) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 1144026463994691660) (lf 1581121) (lf 1581121)) (node (lf 13134550210374361710628) (lf 8560054936911655288840) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 1105992)) (node (node (lf 14966595743) (lf 9150593959243499175976) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964745) (lf 1144050653250650214) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 7305586274501646270484) (lf 1974385) (lf 1974385)) (lf 102263910350906))) (node (node (node (lf 4630585349) (lf 11543461932) (lf 4630585349) (lf 4630585349)) (node (lf 837765199746654346) (lf 102261427077178) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 132506252353741) (lf 137999849668644) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293453) (lf 7969885243834116915238) (lf 3293453) (lf 3293453))) (node (node (lf 1302667) (lf 131955623329876) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 1026932871938015304) (lf 3959857203) (lf 3959857203)) (node (lf 745549) (lf 6124949611188743929864) (lf 745549) (lf 745549)) (lf 3473749)) (node (node (lf 117658348609670) (lf 85768752807964) (lf 117658348609670) (lf 117658348609670)) (node (lf 14161584323) (lf 1080980466318491732) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 7674737322161552801800) (lf 66527500755045) (lf 66527500755045)) (lf 16107233392)) (node (node (lf 123708011454609) (lf 864785692495446060) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829040083011) (lf 1130517864806744072) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023669) (lf 8191048005539336503318) (lf 2023669) (lf 2023669)) (lf 116557561413716))) (node (node (node (lf 1368199) (lf 12080463924) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 102261695758394) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 1130517866820010022) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244321) (lf 936856480001851454) (lf 3244321) (lf 3244321))) (node (node (lf 3288473609) (lf 125359358771296) (lf 3288473609) (lf 3288473609)) (node (lf 516119) (lf 7114276936) (lf 516119) (lf 516119)) (node (lf 123710025162959) (lf 6272568599774962565128) (lf 123710025162959) (lf 123710025162959)) (lf 3162479)) (node (node (lf 6862900449933387776138) (lf 9371756729744811786280) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311491) (lf 123152148201562) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129453998121) (lf 6272559594774731063308) (lf 62129453998121) (lf 62129453998121)) (lf 92368037019688)) (node (node (lf 55528894341157) (lf 1144008871808647212) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 1130517865075179532) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040053) (lf 8560172038198548529174) (lf 2040053) (lf 2040053)) (lf 1144037459983581280))) (node (node (node (lf 352267) (lf 117660629778496) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 7896161332227578953792) (lf 11745452199) (lf 11745452199)) (node (lf 122609976533143) (lf 1130517867491098672) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244337) (lf 7969930296323065118788) (lf 3244337) (lf 3244337))) (node (node (lf 1812111379) (lf 7527046286976412385308) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 954875277229064268) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025113761) (lf 972852292208590856) (lf 123710025113761) (lf 123710025113761)) (lf 3219847)) (node (node (lf 87971467575444) (lf 918826689000734760) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217821735768226848774) (lf 1144050653250650202) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676941) (lf 693631312589963276) (lf 15906676941) (lf 15906676941)) (lf 98965106786356)) (node (node (lf 57727112241189) (lf 918833286070501428) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062963875027697804) (lf 137998775910422) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1693419988264484952) (lf 7305703374689027883040) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 105563585773596))))) (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 954862084163272756) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465223) (lf 1130511268676403222) (lf 5436465223) (lf 5436465223)) (node (lf 136905574121688) (lf 909818389160312868) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1663115) (lf 12885770304) (lf 1663115) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 9150539929242110165056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061472918) (lf 138001997414462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3473717) (lf 7969930297422576746566) (lf 3473717) (lf 3473717))) (node (node (lf 14161191059) (lf 837755299711893532) (lf 14161191059) (lf 14161191059)) (node (lf 137451504287898) (lf 9371900864724097204300) (lf 137451504287898) (lf 137451504287898)) (node (lf 123709555343520) (lf 747672309095251976) (lf 123709555343520) (lf 123709555343520)) (lf 3441023)) (node (node (lf 2214846491) (lf 7896161319033439420456) (lf 2214846491) (lf 2214846491)) (node (lf 117661100425350) (lf 1144037459110969440) (lf 117661100425350) (lf 117661100425350)) (node (lf 8523751531) (lf 7969759128750899150860) (lf 8523751531) (lf 8523751531)) (lf 98965375467572))) (node (node (node (lf 1204363) (lf 123156577386536) (lf 1204363) (lf 1204363)) (node (lf 1044931881915957384) (lf 864793387868880954) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1712209) (lf 1130525562596212762) (lf 1712209) (lf 1712209)) (node (lf 3350935) (lf 8560081975002093977638) (lf 3350935) (lf 3350935))) (node (node (lf 385041) (lf 117661435084876) (lf 385041) (lf 385041)) (node (lf 132503030833297) (lf 1080969471202213952) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930389) (lf 1130517869235929162) (lf 136904298930389) (lf 136904298930389)) (lf 3342663)) (node (node (lf 117110136283269) (lf 918820093004709916) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953452704) (lf 116555078385748) (lf 12953452704) (lf 12953452704)) (node (lf 1099008067021611234) (lf 909801896486092808) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 14362402902)) (node (node (lf 1318945) (lf 1080956277062680616) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 1130484879457419272) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057856721) (lf 7305631310497920057364) (lf 132507057856721) (lf 132507057856721)) (lf 1080969471201902599))) (node (node (node (lf 10000343173) (lf 136350985551916) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 918836585679126586) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 138001997414436) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293455) (lf 7969786166841337839658) (lf 3293455) (lf 3293455))) (node (node (lf 1695879) (lf 14362132566) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 1008922871206674504) (lf 12550824099) (lf 12550824099)) (node (lf 696397) (lf 7674476113383164837896) (lf 696397) (lf 696397)) (lf 3318163)) (node (node (lf 50029725442067) (lf 8855446047466539712540) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235375299) (lf 1144030862041235540) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243881) (lf 8560199052099731406856) (lf 62129454243881) (lf 62129454243881)) (lf 17046790270)) (node (node (lf 2617548835) (lf 918828888023990316) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 1130485979237498892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 7305658333195195957270) (lf 2056439) (lf 2056439)) (lf 123154631229530))) (node (node (node (lf 9740061023700435124228) (lf 12482838586) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 9372026955618059157562) (lf 3288719399) (lf 3288719399)) (node (lf 9002984002601856041108) (lf 138000118300714) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227943) (lf 972886377069330494) (lf 3227943) (lf 3227943))) (node (node (lf 10805715085) (lf 139653010145376) (lf 10805715085) (lf 10805715085)) (node (lf 532533) (lf 1144037459110920264) (lf 532533) (lf 532533)) (node (lf 1008928926440472734) (lf 7674521149379438624776) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457393)) (node (node (lf 1286173) (lf 7822284270745919422504) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 125351171489882) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835899561) (lf 7453151215494289850380) (lf 136904835899561) (lf 136904835899561)) (lf 92368305700904)) (node (node (lf 6912548903) (lf 7527136372163099492404) (lf 6912548903) (lf 6912548903)) (node (lf 114912724082885) (lf 137998641692692) (lf 114912724082885) (lf 114912724082885)) (node (lf 991351) (lf 6125039693076896153626) (lf 991351) (lf 991351)) (lf 139647037456486)))) (node (node (node (node (lf 548883) (lf 131951865233436) (lf 548883) (lf 548883)) (node (lf 7046766629) (lf 963869282344288308) (lf 7046766629) (lf 7046766629)) (node (lf 6375989323) (lf 1130525562327777302) (lf 6375989323) (lf 6375989323)) (node (lf 16779215084) (lf 972870983906312228) (lf 16779215084) (lf 16779215084))) (node (node (lf 81000833945388945089052676) (lf 13690830920) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491159056) (lf 105559962107968) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48934106603593) (lf 138003608223806) (lf 48934106603593) (lf 48934106603593)) (node (lf 3359035) (lf 8560262136579375169606) (lf 3359035) (lf 3359035))) (node (node (lf 12013756563) (lf 8265006121918684200988) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 1080976068271882316) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 7674593206973476683784) (lf 15369789635) (lf 15369789635)) (lf 11275427880)) (node (node (lf 4228112411) (lf 9150539916047970631720) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964805) (lf 1080989262411513956) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523751503) (lf 891789696731430924) (lf 8523751503) (lf 8523751503)) (lf 864793387331960843))) (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 8412580091001303466042) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192777) (lf 1130500274231050272) (lf 62128917192777) (lf 62128917192777)) (node (lf 3227913) (lf 999890383050096678) (lf 3227913) (lf 3227913))) (node (node (lf 647199) (lf 136353133035596) (lf 647199) (lf 647199)) (node (lf 132504104607889) (lf 1144019866924957760) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354476007636) (lf 1130522267685158992) (lf 136354476007636) (lf 136354476007636)) (lf 3195211)) (node (node (lf 954862087049461892) (lf 954848888949997596) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953452704) (lf 1144030862041104468) (lf 12953452704) (lf 12953452704)) (node (lf 7047274567) (lf 1044909887320473608) (lf 7047274567) (lf 7047274567)) (lf 15033491552)) (node (node (lf 10625756967207516225552) (lf 9372026945722454507560) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852041) (lf 137997836386312) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506990739664) (lf 7674728321559367811092) (lf 132506990739664) (lf 132506990739664)) (lf 125353386082376))) (node (node (node (lf 13221666949) (lf 112162266251316) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 102261427224634) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107619411) (lf 138004279394340) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 7969876238833885413418) (lf 3227927) (lf 3227927))) (node (node (lf 7600842271574581133446) (lf 139652339056726) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557072917) (lf 117653784674376) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 7231790284410349322248) (lf 53332690034775) (lf 53332690034775)) (lf 3424613)) (node (node (lf 85231410240267290920763402) (lf 774711501729923112) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 117654858448982) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642341) (lf 8191327221019652587528) (lf 66528037642341) (lf 66528037642341)) (lf 918820095219302428)) (node (node (lf 12013854883) (lf 963864885103083564) (lf 12013854883) (lf 12013854883)) (node (lf 113263389532354) (lf 1130494775330652172) (lf 113263389532354) (lf 113263389532354)) (node (lf 2056419) (lf 891795194289569814) (lf 2056419) (lf 2056419)) (lf 9060565082))) (node (node (node (lf 756683911430455428) (lf 12483084346) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228243499) (lf 1026926274868215872) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 1130517867088445482) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195179) (lf 999913472794427454) (lf 3195179) (lf 3195179))) (node (node (lf 11879456905) (lf 139653278580836) (lf 11879456905) (lf 11879456905)) (node (lf 991297) (lf 7114375240) (lf 991297) (lf 991297)) (node (lf 1144036915261587614) (lf 720650709586149384) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3252619)) (node (node (lf 15944730714125) (lf 918826688061177896) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 136347495743578) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355080077480) (lf 8559955859918876213260) (lf 136355080077480) (lf 136355080077480)) (lf 1144006673658003496)) (node (node (lf 92370185240710) (lf 864790091615698996) (lf 92370185240710) (lf 92370185240710)) (node (lf 112713566560397) (lf 137998641905684) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 8560036932408750424090) (lf 7986798679) (lf 7986798679)) (lf 136348770959466)))) (node (node (node (node (lf 1138821) (lf 98967321215016) (lf 1138821) (lf 1138821)) (node (lf 89464347790445215167578120) (lf 1080962874132348980) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 778319) (lf 1130494776270176282) (lf 778319) (lf 778319)) (node (lf 17114808566) (lf 972885277557686308) (lf 17114808566) (lf 17114808566))) (node (node (lf 112711552835717) (lf 15033172040) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783081) (lf 1144019866924826688) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426882121) (lf 1130517868833275972) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 8560262142076933308496) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 85767947354140) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705567) (lf 8855446073854818779212) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 7231889363602151653384) (lf 57731139018789) (lf 57731139018789)) (lf 12886007872)) (node (node (lf 6375858207) (lf 1144006672785293352) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874311) (lf 136347495776358) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523702351) (lf 7674737324360576057356) (lf 8523702351) (lf 8523702351)) (lf 102263910252602))) (node (node (node (lf 872488965) (lf 11543314476) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 9150449853951027707962) (lf 102815948431523) (lf 102815948431523)) (node (lf 101553901350691461298454544) (lf 1130514567882424352) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195149) (lf 7969876236634862157862) (lf 3195149) (lf 3195149))) (node (node (lf 1302673) (lf 125358553464916) (lf 1302673) (lf 1302673)) (node (lf 8855301943827497287824) (lf 963882476215304264) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 52232909840411) (lf 1130531064717836382) (lf 52232909840411) (lf 52232909840411)) (lf 3211601)) (node (node (lf 86871553228934) (lf 9371900838335818137628) (lf 86871553228934) (lf 86871553228934)) (node (lf 5033746499) (lf 1026937270387376212) (lf 5033746499) (lf 5033746499)) (node (lf 108203214755541699262988326) (lf 7969876220142187741192) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1106022)) (node (node (lf 106113677893777) (lf 7084387488397454164012) (lf 106113677893777) (lf 106113677893777)) (node (lf 99135754527527676485861384) (lf 137997836599304) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1085497268139327664) (lf 7674755343157132083220) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 112159514902604))) (node (node (node (lf 581639) (lf 123157382692916) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 1144016568389943354) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 1130511269750145062) (lf 14430134467) (lf 14430134467)) (node (lf 3326235) (lf 7969876242132420296752) (lf 3326235) (lf 3326235))) (node (node (lf 3288473613) (lf 16107044954) (lf 3288473613) (lf 3288473613)) (node (lf 16376045716) (lf 1144031961552699464) (lf 16376045716) (lf 16376045716)) (node (lf 105784551419033653416149022) (lf 8191020976244990836744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3359079)) (node (node (lf 87421711769747) (lf 8264952085320225423400) (lf 87421711769747) (lf 87421711769747)) (node (lf 97926681079912863791333380) (lf 9150593984532266614870) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139051561) (lf 5903624713299868942348) (lf 57731139051561) (lf 57731139051561)) (lf 1116978478823964700)) (node (node (lf 55528088969251) (lf 1144008871808548908) (lf 55528088969251) (lf 55528088969251)) (node (lf 112163810721930) (lf 1130511268005314572) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859763) (lf 7305793441184017317910) (lf 1859763) (lf 1859763)) (lf 139647037456474))) (node (node (node (lf 92368641532038) (lf 12885491776) (lf 92368641532038) (lf 92368641532038)) (node (lf 516143) (lf 8855355995265201438784) (lf 516143) (lf 516143)) (node (lf 122610110881991) (lf 138000520953904) (lf 122610110881991) (lf 122610110881991)) (node (lf 3522861) (lf 8191246189211708604484) (lf 3522861) (lf 3522861))) (node (node (lf 14027202705) (lf 17046683754) (lf 14027202705) (lf 14027202705)) (node (lf 8120606761) (lf 131948912394312) (lf 8120606761) (lf 8120606761)) (node (lf 53332689952801) (lf 882780298319003656) (lf 53332689952801) (lf 53332689952801)) (lf 3449251)) (node (node (lf 88521223397517) (lf 92365822427176) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687883331) (lf 139646433312858) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177957) (lf 693631310845132812) (lf 16175177957) (lf 16175177957)) (lf 94567328989228)) (node (node (lf 26940786663461) (lf 98962892193844) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 1130525562193559572) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130775) (lf 8560262112390119358490) (lf 16712130775) (lf 16712130775)) (lf 92369446043676)))) (node (node (node (node (lf 1138823) (lf 112161460944936) (lf 1138823) (lf 1138823)) (node (lf 128104984289417) (lf 9150593965840568942644) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893198023) (lf 1130511268944838682) (lf 13893198023) (lf 13893198023)) (node (lf 3227907) (lf 972891874627551268) (lf 3227907) (lf 3227907))) (node (node (lf 7527046280383705464964) (lf 16107044936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390276241) (lf 1026926275002662976) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526963769417) (lf 1130517868967493702) (lf 66526963769417) (lf 66526963769417)) (lf 3162439)) (node (node (lf 117110136283283) (lf 1116978477548503068) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592305) (lf 963886874530332756) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 7305703361494888349704) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1138760)) (node (node (lf 10671579287) (lf 1026913080863129640) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 1117024657037197418) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161873) (lf 6125012668180596998164) (lf 7584161873) (lf 7584161873)) (lf 102261695397895))) (node (node (node (lf 1409392645) (lf 123156845821996) (lf 1409392645) (lf 1409392645)) (node (lf 837764100167843978) (lf 102261695512634) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123709085556881) (lf 138000118136868) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162383) (lf 8560199068592405823526) (lf 3162383) (lf 3162383))) (node (node (lf 1433739) (lf 136353669906516) (lf 1433739) (lf 1433739)) (node (lf 483379) (lf 112157031759944) (lf 483379) (lf 483379)) (node (lf 745501) (lf 630578718783406088) (lf 745501) (lf 745501)) (lf 3490133)) (node (node (lf 963857191810515078) (lf 85769021243420) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15235326147) (lf 1117009263874326612) (lf 15235326147) (lf 15235326147)) (node (lf 57731273498697) (lf 7969885227341442498568) (lf 57731273498697) (lf 57731273498697)) (lf 16107266160)) (node (node (lf 864779649745649808) (lf 864785693569187884) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829979623499) (lf 1130522262853320712) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056437) (lf 720658406167543830) (lf 2056437) (lf 2056437)) (lf 1008922874092453972))) (node (node (node (lf 1630343) (lf 131953475846196) (lf 1630343) (lf 1630343)) (node (lf 129753983303820) (lf 1080966172667330618) (lf 129753983303820) (lf 129753983303820)) (node (lf 117112149942421) (lf 1130522264866586662) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277089) (lf 972885277557686334) (lf 3277089) (lf 3277089))) (node (node (lf 5435957257) (lf 15033221216) (lf 5435957257) (lf 5435957257)) (node (lf 319511) (lf 136347495645256) (lf 319511) (lf 319511)) (node (lf 140202833862871) (lf 675614715057192968) (lf 140202833862871) (lf 140202833862871)) (lf 3285391)) (node (node (lf 711654513434574986) (lf 7084387486198430908456) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182403) (lf 123152416637018) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500509225) (lf 6493920523659648335884) (lf 66527500509225) (lf 66527500509225)) (lf 92368305455144)) (node (node (lf 55528894275589) (lf 1080958476085968940) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436448843) (lf 1130525561656688652) (lf 5436448843) (lf 5436448843)) (node (lf 2007269) (lf 7969885235038023893014) (lf 2007269) (lf 2007269)) (lf 1080989264223535204))) (node (node (node (lf 614411) (lf 12885639232) (lf 614411) (lf 614411)) (node (lf 96768768688294) (lf 954868680159297600) (lf 96768768688294) (lf 96768768688294)) (node (lf 9076798002144061571270) (lf 1130522265537675312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260721) (lf 8191291225207982391364) (lf 3260721) (lf 3260721))) (node (node (lf 1812127763) (lf 774704903854850076) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629418) (lf 8265096220299510841420) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709622460577) (lf 999873890375467016) (lf 123709622460577) (lf 123709622460577)) (lf 3416479)) (node (node (lf 87971467575436) (lf 8265060171711282511912) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821735768159698950) (lf 1026943867188707424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 720652908609404940) (lf 15906676909) (lf 15906676909)) (lf 98965375221812)) (node (node (lf 3288670247) (lf 9150503893848021368884) (lf 3288670247) (lf 3288670247)) (node (lf 1062962225558880396) (lf 1130494776001740822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905775456473) (lf 7674737335355692335136) (lf 136905775456473) (lf 136905775456473)) (lf 10469572636))))) (node (node (node (node (node (lf 548869) (lf 125354795368476) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 8855392017465150701620) (lf 3288670245) (lf 3288670245)) (node (lf 6376005711) (lf 1130512368188047382) (lf 6376005711) (lf 6376005711)) (node (lf 2089211) (lf 936839987327189028) (lf 2089211) (lf 2089211))) (node (node (lf 1155085) (lf 131954281152576) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491191848) (lf 9371900858127027437632) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076798001593970114710) (lf 138002265882686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522869) (lf 8191291226307494019142) (lf 3522869) (lf 3522869))) (node (node (lf 10403111059) (lf 8855274910680699322396) (lf 10403111059) (lf 10403111059)) (node (lf 137451504222362) (lf 1008918473160212556) (lf 137451504222362) (lf 137451504222362)) (node (lf 6913040483) (lf 7231871349203642138632) (lf 6913040483) (lf 6913040483)) (lf 10470088732)) (node (node (lf 2214846487) (lf 954855486019764264) (lf 2214846487) (lf 2214846487)) (node (lf 117661570228358) (lf 1080987063388291168) (lf 117661570228358) (lf 117661570228358)) (node (lf 7584178255) (lf 792710504392294412) (lf 7584178255) (lf 7584178255)) (lf 1080962875944468532))) (node (node (node (lf 1335435) (lf 125355600674856) (lf 1335435) (lf 1335435)) (node (lf 127555161366664) (lf 7822284280641524072506) (lf 127555161366664) (lf 127555161366664)) (node (lf 53331750395977) (lf 137999446999072) (lf 53331750395977) (lf 53331750395977)) (node (lf 3482023) (lf 891803990382592038) (lf 3482023) (lf 3482023))) (node (node (lf 647185) (lf 13690945612) (lf 647185) (lf 647185)) (node (lf 106114751733905) (lf 1144019866924924992) (lf 106114751733905) (lf 106114751733905)) (node (lf 123159866687700) (lf 1130522267282505802) (lf 123159866687700) (lf 123159866687700)) (lf 3408201)) (node (node (lf 810733704834072708) (lf 8855355975473992138780) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581232) (lf 116555346821204) (lf 1581232) (lf 1581232)) (node (lf 1099005867797004484) (lf 936823494652968968) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 14362435670)) (node (node (lf 53330676293661) (lf 1116985074618515496) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 1130485978969063432) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057856689) (lf 7453205263087864905748) (lf 132507057856689) (lf 132507057856689)) (lf 1116998269764829248))) (node (node (node (lf 13221568645) (lf 139649520484396) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 9371864826031473524794) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 138002265882660) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3326223) (lf 999892582073352234) (lf 3326223) (lf 3326223))) (node (node (lf 1433759) (lf 14362165334) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 1026937269984591944) (lf 12550824083) (lf 12550824083)) (node (lf 696349) (lf 5534689829625983565832) (lf 696349) (lf 696349)) (lf 3514795)) (node (node (lf 50031738724379) (lf 9150593952646429409308) (lf 50031738724379) (lf 50031738724379)) (node (lf 8338874188302428700867) (lf 9372026969911710318676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755017) (lf 7969930263337716285448) (lf 66527500755017) (lf 66527500755017)) (lf 774704907143184412)) (node (node (lf 2885984291) (lf 954857686116761644) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 1130488178260787212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 7453232285785140805654) (lf 2023651) (lf 2023651)) (lf 9060532314))) (node (node (node (lf 9740205138888510980100) (lf 116560715481146) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 9372062984415078187066) (lf 4228259887) (lf 4228259887)) (node (lf 1098995421161226388) (lf 1130511270018580522) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309863) (lf 999907975236206654) (lf 3309863) (lf 3309863))) (node (node (lf 11879456909) (lf 15301656676) (lf 11879456909) (lf 11879456909)) (node (lf 434217) (lf 125351171489864) (lf 434217) (lf 434217)) (node (lf 1144037465621446814) (lf 7969669054559328321544) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3482023)) (node (node (lf 18143888236565) (lf 864783493472190504) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964839618) (lf 125351439925338) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136905372803241) (lf 7674512144379207122956) (lf 136905372803241) (lf 136905372803241)) (lf 92368305733672)) (node (node (lf 88859811084653856798556166) (lf 7822284277342989189172) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323595) (lf 1130494775867523092) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523800679) (lf 720660606935629850) (lf 8523800679) (lf 8523800679)) (lf 139646433280011)))) (node (node (node (node (lf 548899) (lf 136349911810076) (lf 548899) (lf 548899)) (node (lf 3288670217) (lf 1008905279020679220) (lf 3288670217) (lf 3288670217)) (node (lf 647243) (lf 1130531059885998102) (lf 647243) (lf 647243)) (node (lf 2089087) (lf 96761184387108) (lf 2089087) (lf 2089087))) (node (node (lf 81000834017446539126980612) (lf 14227767368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524526761) (lf 105560230543424) (lf 97318524526761) (lf 97318524526761)) (node (lf 66526426882133) (lf 138004279394366) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391803) (lf 8191291228506517274698) (lf 3391803) (lf 3391803))) (node (node (lf 14161240211) (lf 9371810766343270563868) (lf 14161240211) (lf 14161240211)) (node (lf 4362592303) (lf 1117004865827717196) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 7969741112153366380552) (lf 15369789603) (lf 15369789603)) (lf 11543830572)) (node (node (lf 6375596059) (lf 9371900844932887904296) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 1117018059967348836) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523751471) (lf 936825693676224524) (lf 8523751471) (lf 8523751471)) (lf 918836583665713159))) (node (node (node (lf 1597603) (lf 136350717116456) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 864793389882146874) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553310987325458780586000) (lf 137999447212064) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260681) (lf 1044926379994890278) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723245044590002182) (lf 117661971955796) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7084346957107568115856) (lf 9372026958916594040896) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376087627) (lf 1130525566220091472) (lf 6376087627) (lf 6376087627)) (lf 3244363)) (node (node (lf 954862087519248516) (lf 8265096193911231774748) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1597507) (lf 1008922871877861460) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535)) (lf 15033524320)) (node (node (lf 106113677910173) (lf 9372062974519473537064) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729796874249) (lf 1130494775062216712) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506990739632) (lf 7969876226739257507860) (lf 132506990739632) (lf 132506990739632)) (lf 9328967752))) (node (node (node (lf 73735) (lf 116560312827956) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 102261695660090) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430150867) (lf 1130496976098770982) (lf 14430150867) (lf 14430150867)) (node (lf 3195163) (lf 8560172049193664806954) (lf 3195163) (lf 3195163))) (node (node (lf 1187857) (lf 15033172058) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 1008923970718318664) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701915) (lf 7305577260705321746440) (lf 69825498701915) (lf 69825498701915)) (lf 3457381)) (node (node (lf 85232590831888008332066826) (lf 774711501998358568) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 1080981565830021206) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454227529) (lf 8560262102494514708488) (lf 62129454227529) (lf 62129454227529)) (lf 85771235835932)) (node (node (lf 15235080355) (lf 9371909854331165917228) (lf 15235080355) (lf 15235080355)) (node (lf 927853687049044106) (lf 1130496974353940492) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 909809593067487254) (lf 2056403) (lf 2056403)) (lf 9329000538))) (node (node (node (lf 79174032212100) (lf 12483117114) (lf 79174032212100) (lf 79174032212100)) (node (lf 385067) (lf 1144019866924679232) (lf 385067) (lf 385067)) (node (lf 48934106488855) (lf 1130522265135022122) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244331) (lf 1044949469739221054) (lf 3244331) (lf 3244331))) (node (node (lf 14026940553) (lf 16107044966) (lf 14026940553) (lf 14026940553)) (node (lf 991273) (lf 131948912361544) (lf 991273) (lf 991273)) (node (lf 1843297) (lf 7305631303900850290696) (lf 1843297) (lf 1843297)) (lf 3375481)) (node (node (lf 18143888187405) (lf 954855485617012776) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276964839556) (lf 139646433280090) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136355549880488) (lf 5682272791614206427148) (lf 136355549880488) (lf 136355549880488)) (lf 864785690750451719)) (node (node (lf 95668787273862) (lf 9371810779537410097204) (lf 95668787273862) (lf 95668787273862)) (node (lf 130306155323589) (lf 1130511268542185492) (lf 130306155323589) (lf 130306155323589)) (node (lf 974951) (lf 765696603209416730) (lf 974951) (lf 974951)) (lf 139647305891946)))) (node (node (node (node (lf 1204357) (lf 102265856147496) (lf 1204357) (lf 1204357)) (node (lf 97318121824393) (lf 1116991671688183860) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448523) (lf 1130496975293464602) (lf 14027448523) (lf 14027448523)) (node (lf 140204511772894) (lf 936857579513495588) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 112711552966797) (lf 15301640264) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849705) (lf 1008911876493148224) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332287332425) (lf 1130522266879852612) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 8560289168072744091736) (lf 3547567) (lf 3547567))) (node (node (lf 10182981046450943836164) (lf 1008892084880998428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8523341855) (lf 9150593979034708475980) (lf 8523341855) (lf 8523341855)) (node (lf 1603338648727339076) (lf 7305676339897124077576) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 12885426187)) (node (node (lf 10805829787) (lf 1008898682622050344) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453641) (lf 1117024657037197414) (lf 44535120453641) (lf 44535120453641)) (node (lf 13503584177088205799470) (lf 8560262104693537964044) (lf 13503584177088205799470) (lf 13503584177088205799470)) (lf 1008908580441292858))) (node (node (node (lf 1409359877) (lf 116559775957036) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649251) (lf 9371810782835944980538) (lf 102816082649251) (lf 102816082649251)) (node (lf 123709085573325) (lf 1130517866417356832) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244301) (lf 8560172046994641551398) (lf 3244301) (lf 3244301))) (node (node (lf 1433745) (lf 14227914836) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 112156226453576) (lf 1466419) (lf 1466419)) (node (lf 794715) (lf 5460866824533992112136) (lf 794715) (lf 794715)) (lf 3244369)) (node (node (lf 963857191810515078) (lf 1008892084881145884) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13356277955) (lf 9150611997831264501844) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 8191237149027105013768) (lf 1908841) (lf 1908841)) (lf 835595)) (node (node (lf 123705863938193) (lf 837764095804915756) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 5903651740395191353366) (lf 811059) (lf 811059)) (lf 1008918476045942860))) (node (node (node (lf 1122439) (lf 125356405981236) (lf 1122439) (lf 1122439)) (node (lf 96768634470540) (lf 9371954898024021098554) (lf 96768634470540) (lf 96768634470540)) (node (lf 1744981) (lf 1130512369261789222) (lf 1744981) (lf 1744981)) (node (lf 3178785) (lf 7969885249331675054128) (lf 3178785) (lf 3178785))) (node (node (lf 5435957261) (lf 16643981402) (lf 5435957261) (lf 5435957261)) (node (lf 417831) (lf 123151745499208) (lf 417831) (lf 417831)) (node (lf 105785658228184424664121374) (lf 675614713312362504) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457383)) (node (node (lf 102815008792731) (lf 810740298748952616) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926681115943859833552900) (lf 1144031961552830550) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642313) (lf 666609713080860684) (lf 66528037642313) (lf 66528037642313)) (lf 837761898996252712)) (node (node (lf 55528357437477) (lf 1008900881376870444) (lf 55528357437477) (lf 55528357437477)) (node (lf 113263322349706) (lf 1130512367516958732) (lf 113263322349706) (lf 113263322349706)) (node (lf 1728691) (lf 7674728322658879438870) (lf 1728691) (lf 1728691)) (lf 139647305891930))) (node (node (node (lf 106507) (lf 112163071557696) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 9150503900445091135552) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881943) (lf 1130512369932877872) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178801) (lf 8560181070686570725444) (lf 3178801) (lf 3178801))) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (node (lf 8120705065) (lf 139646433312840) (lf 8120705065) (lf 8120705065)) (node (lf 123710025179345) (lf 891787497707962376) (lf 123710025179345) (lf 123710025179345)) (lf 3473785)) (node (node (lf 86322065875085) (lf 1116985074618269736) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 1117024657037197402) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177933) (lf 6125012663782550487052) (lf 16175177933) (lf 16175177933)) (lf 1144008872681259052)) (node (node (lf 2751782949) (lf 1080962874132201524) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027697860) (lf 1130488178931875862) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114783959) (lf 891800691847495712) (lf 17114783959) (lf 17114783959)) (lf 94568469331996)))) (node (node (node (node (lf 1204359) (lf 116559507521576) (lf 1204359) (lf 1204359)) (node (lf 96768366002312) (lf 1080962874132447284) (lf 96768366002312) (lf 96768366002312)) (node (lf 14966972619) (lf 1130512368456482842) (lf 14966972619) (lf 14966972619)) (node (lf 3252619) (lf 1044953867785797668) (lf 3252619) (lf 3252619))) (node (node (lf 7527046286980976582794) (lf 16643981384) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132503030833321) (lf 1026926275271098432) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709622509781) (lf 1130522267014070342) (lf 123709622509781) (lf 123709622509781)) (lf 3211591)) (node (node (lf 99516339626117) (lf 7822338307344378200092) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592289) (lf 8265105231896812109908) (lf 4362592289) (lf 4362592289)) (node (lf 1603338648727093284) (lf 8560081958509419560968) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 13691347020)) (node (node (lf 14966579355) (lf 8855464068462118993960) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 1144050653250650218) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161841) (lf 693635710636474388) (lf 7584161841) (lf 7584161841)) (lf 102263641948218))) (node (node (node (lf 2483134469) (lf 11543560236) (lf 2483134469) (lf 2483134469)) (node (lf 837765199679471754) (lf 1144016568389795898) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1080987069898670284) (lf 138000520839204) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3211535) (lf 7969930279830390702118) (lf 3211535) (lf 3211535))) (node (node (lf 1695883) (lf 139652204838996) (lf 1695883) (lf 1695883)) (node (lf 12550840499) (lf 112157300195400) (lf 12550840499) (lf 12550840499)) (node (lf 794709) (lf 7231754255613330292744) (lf 794709) (lf 794709)) (lf 3424599)) (node (node (lf 1269787) (lf 1080949679992815644) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1144030862041202772) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 8191246156226359771144) (lf 57731273498665) (lf 57731273498665)) (lf 16644104312)) (node (node (lf 1008894837821505680) (lf 9371810775139363586092) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979639883) (lf 1130525561388253192) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 882787994900398102) (lf 2007267) (lf 2007267)) (lf 1008923970718318603))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (node (lf 129754184654988) (lf 1144016568390041658) (lf 129754184654988) (lf 129754184654988)) (node (lf 119311307415701) (lf 1130525563401519142) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178789) (lf 999906875724562494) (lf 3178789) (lf 3178789))) (node (node (lf 3288604689) (lf 15033253984) (lf 3288604689) (lf 3288604689)) (node (lf 4228276263) (lf 139646433181768) (lf 4228276263) (lf 4228276263)) (node (lf 140202833862863) (lf 7231799291609604079624) (lf 140202833862863) (lf 140202833862863)) (lf 3309935)) (node (node (lf 837756402579759242) (lf 837761896781660200) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125908377247941) (lf 1080987063388209242) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807456308923179341512744) (lf 666609714825691148) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 963862688562855976)) (node (node (lf 88253503491431971867082756) (lf 1144008871808679980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 1130485979774369812) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 7969930271034297679894) (lf 2007253) (lf 2007253)) (lf 9329000550))) (node (node (node (lf 1155211) (lf 123158187999296) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 954868680964603968) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 1130525564072607792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309873) (lf 8560226106682844512324) (lf 3309873) (lf 3309873))) (node (node (lf 10134659219) (lf 774704904928591900) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629402) (lf 954875278034370636) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709958062288) (lf 1044909887320260616) (lf 123709958062288) (lf 123709958062288)) (lf 3359103)) (node (node (lf 86321998758028) (lf 8412634124301227360296) (lf 86321998758028) (lf 86321998758028)) (node (lf 118211393151171) (lf 9150612004428334268512) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906480301) (lf 720652910354235404) (lf 15906480301) (lf 15906480301)) (lf 918833289358835764)) (node (node (lf 26940786663433) (lf 7896161325630509187124) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062963875027648652) (lf 1130496975025029142) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 136905708437736) (lf 8560262115688654241824) (lf 136905708437736) (lf 136905708437736)) (lf 112160655638556))))) (node (node (node (node (node (lf 286731) (lf 10469818396) (lf 286731) (lf 286731)) (node (lf 26940786647049) (lf 9150539922645040398388) (lf 26940786647049) (lf 26940786647049)) (node (lf 663631) (lf 1130514567211335702) (lf 663631) (lf 663631)) (node (lf 2056379) (lf 999890383049900068) (lf 2056379) (lf 2056379))) (node (node (lf 42334217805837) (lf 136352327729216) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494582086001678942224) (lf 9371909865326282195008) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 138002668585022) (lf 1777753) (lf 1777753)) (node (lf 3227961) (lf 8560226107782356140102) (lf 3227961) (lf 3227961))) (node (node (lf 12013723795) (lf 9371783744745506291740) (lf 12013723795) (lf 12013723795)) (node (lf 1126002723126591642) (lf 112157031874636) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7181475939) (lf 7305658325498614562824) (lf 7181475939) (lf 7181475939)) (lf 10470121500)) (node (node (lf 4228128799) (lf 8412670153098246389800) (lf 4228128799) (lf 4228128799)) (node (lf 963883583311200390) (lf 1117015860944126048) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584178223) (lf 7969786150348663422988) (lf 7584178223) (lf 7584178223)) (lf 1116991672695062580))) (node (node (node (lf 1597579) (lf 11275124776) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7896071256936496496698) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 1130494776672829472) (lf 62127843418185) (lf 62127843418185)) (node (lf 3178761) (lf 909818389160509478) (lf 3178761) (lf 3178761))) (node (node (lf 385035) (lf 123158993305676) (lf 385035) (lf 385035)) (node (lf 132504104607913) (lf 1080969471202246720) (lf 132504104607913) (lf 132504104607913)) (node (lf 136354006221012) (lf 1130525565817438282) (lf 136354006221012) (lf 136354006221012)) (lf 3490121)) (node (node (lf 954848892909928580) (lf 9150503880653881835548) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581216) (lf 1080980466318393428) (lf 1581216) (lf 1581216)) (node (lf 1099008066820260036) (lf 972852292208803848) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1106010)) (node (node (lf 10625612834976808796176) (lf 1144006672785424424) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259970569) (lf 1130488177992351752) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057660081) (lf 7305658332095684329492) (lf 132507057660081) (lf 132507057660081)) (lf 1144019866924613643))) (node (node (node (lf 10000375941) (lf 105565196386356) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 9371900854828492554298) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 138002668584996) (lf 5839167571) (lf 5839167571)) (node (lf 3227925) (lf 1044928579018145834) (lf 3227925) (lf 3227925))) (node (node (lf 1695903) (lf 131955757547606) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 1080980466318344264) (lf 1482805) (lf 1482805)) (node (lf 630813) (lf 5903624711100845686792) (lf 630813) (lf 630813)) (lf 3375461)) (node (node (lf 50031738740763) (lf 85769021341724) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 9372062998708729348180) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 8191291192222633558024) (lf 66527500754985) (lf 66527500754985)) (lf 837755301926486044)) (node (node (lf 2886000675) (lf 8855392013067104190508) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1130491476795719692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 8191102048734865047574) (lf 2023635) (lf 2023635)) (lf 6845841419))) (node (node (node (lf 79791760605864921497911300) (lf 12482986042) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 401455) (lf 954868679756546112) (lf 401455) (lf 401455)) (node (lf 1098997070629994644) (lf 1130512369530224682) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3522857) (lf 1044943972181000254) (lf 3522857) (lf 3522857))) (node (node (lf 14026940557) (lf 131956697071716) (lf 14026940557) (lf 14026940557)) (node (lf 991285) (lf 1080989262411497544) (lf 991285) (lf 991285)) (node (lf 1144037465621381278) (lf 8559964864919107715080) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3359091)) (node (node (lf 18143888236557) (lf 8265006128515753967656) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 7114375258) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549880548) (lf 7969660049559096819724) (lf 136355549880548) (lf 136355549880548)) (lf 1080956278874701864)) (node (node (lf 783718705347707014) (lf 864790090541957172) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724082829) (lf 1130496974890811412) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 6272640667264605274138) (lf 8523800663) (lf 8523800663)) (lf 139647305891942)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139648446742556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 98962892341300) (lf 7046832169) (lf 7046832169)) (node (lf 6375989319) (lf 1130491477735243802) (lf 6375989319) (lf 6375989319)) (node (lf 8523604031) (lf 972874282441244708) (lf 8523604031) (lf 8523604031))) (node (node (lf 112710479126669) (lf 14362001480) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751783085) (lf 1080969471202115648) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 1130512371275055172) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244351) (lf 8560262138778398425162) (lf 3244351) (lf 3244351))) (node (node (lf 7748434236364146507923) (lf 918820090991411228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523358271) (lf 1144026463994593356) (lf 8523358271) (lf 8523358271)) (node (lf 125359560868002) (lf 8560036922513145774088) (lf 125359560868002) (lf 125359560868002)) (lf 12080701492)) (node (node (lf 4228112407) (lf 963862685274521640) (lf 4228112407) (lf 4228112407)) (node (lf 40136939708425) (lf 9150666049822886068324) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523702375) (lf 999876089398935564) (lf 8523702375) (lf 8523702375)) (lf 102260621656071))) (node (node (node (lf 7158066364012550996100) (lf 139649252048936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 864793390150582330) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901283135817486237712) (lf 1130511269347491872) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326217) (lf 7305793449980110340134) (lf 3326217) (lf 3326217))) (node (node (lf 1187979) (lf 14227816532) (lf 1187979) (lf 1187979)) (node (lf 8855234388183685070992) (lf 9372062987713613070400) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6376087579) (lf 1130531063778312272) (lf 6376087579) (lf 6376087579)) (lf 3342667)) (node (node (lf 1237015) (lf 954848889755303964) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 9150593983432754987092) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 7453367386077380771848) (lf 57731273252903) (lf 57731273252903)) (lf 15301927012)) (node (node (lf 123705863954589) (lf 7822230229749414133804) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333745161) (lf 1130496974085505032) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506990543024) (lf 7674737328758622568468) (lf 132506990543024) (lf 132506990543024)) (lf 131950724382792))) (node (node (node (lf 188423) (lf 117659824472116) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 1080966172667232314) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1130500274633703462) (lf 14295916739) (lf 14295916739)) (node (lf 3244315) (lf 7969885246033140170794) (lf 3244315) (lf 3244315))) (node (node (lf 1140957193) (lf 835674) (lf 1140957193) (lf 1140957193)) (node (lf 16376045746) (lf 117654589980744) (lf 16376045746) (lf 16376045746)) (node (lf 69825498701911) (lf 7453151213295266594824) (lf 69825498701911) (lf 69825498701911)) (lf 3506533)) (node (node (lf 85232590957989897477251082) (lf 7822230227550390878248) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042086981) (lf 1144031961552732246) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738633) (lf 5534689831825006821388) (lf 66527500738633) (lf 66527500738633)) (lf 1008892087766876188)) (node (node (lf 12013887651) (lf 94564845830188) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 1130500272888872972) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 999881586957074454) (lf 2056371) (lf 2056371)) (lf 131950724382810))) (node (node (node (lf 756683911430455428) (lf 136351925076026) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228243495) (lf 7822338327135587500096) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 1130525563669954602) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309867) (lf 7674737355146901635140) (lf 3309867) (lf 3309867))) (node (node (lf 11879587985) (lf 17046683750) (lf 11879587985) (lf 11879587985)) (node (lf 4362510377) (lf 136347495743560) (lf 4362510377) (lf 4362510377)) (node (lf 6510338129) (lf 747672307484622856) (lf 6510338129) (lf 6510338129)) (lf 3408249)) (node (node (lf 2214830093) (lf 92365017120808) (lf 2214830093) (lf 2214830093)) (node (lf 1630279) (lf 131948912394330) (lf 1630279) (lf 1630279)) (node (lf 1117024664621449384) (lf 675616914080448524) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 954857688331354156)) (node (node (lf 95668720124038) (lf 98962086887476) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912724033677) (lf 1130512368053829652) (lf 114912724033677) (lf 114912724033677)) (node (lf 974935) (lf 999883785980330010) (lf 974935) (lf 974935)) (lf 1117024658312331376)))) (node (node (node (node (lf 1335429) (lf 105564391079976) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 1144013269855060020) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027448519) (lf 1130500273828397082) (lf 14027448519) (lf 14027448519)) (node (lf 3187075) (lf 972886377069330468) (lf 3187075) (lf 3187075))) (node (node (lf 6346382602072256233604) (lf 835656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132504104607919) (lf 8855446067257749012544) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769429) (lf 1130525565414785092) (lf 66526963769429) (lf 66526963769429)) (lf 3178821)) (node (node (lf 99516339626131) (lf 1026906483658915868) (lf 99516339626131) (lf 99516339626131)) (node (lf 96114251527134608856825886) (lf 1026932872340865100) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1603338648727339044) (lf 7674611221371986198536) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 12886040640)) (node (node (lf 10805829783) (lf 8855446054063609479208) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745223) (lf 1144046255204073574) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503584177087937364014) (lf 5682272796012252938260) (lf 13503584177087937364014) (lf 13503584177087937364014)) (lf 102263641915450))) (node (node (node (lf 2483101701) (lf 117659287601196) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 918836583665827898) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 132506252353743) (lf 1130525562998865952) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260685) (lf 7674737338654227218470) (lf 3260685) (lf 3260685))) (node (node (lf 1695889) (lf 14227947604) (lf 1695889) (lf 1695889)) (node (lf 434227) (lf 1008918473160097864) (lf 434227) (lf 434227)) (node (lf 745557) (lf 630578717038575624) (lf 745557) (lf 745557)) (lf 3342673)) (node (node (lf 117657878806662) (lf 1026906483659063324) (lf 117657878806662) (lf 117657878806662)) (node (lf 13624713411) (lf 116555346919508) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 8560172030501967134728) (lf 62129454243941) (lf 62129454243941)) (lf 1138790)) (node (node (lf 123708011454621) (lf 7822284272944942678060) (lf 123708011454621) (lf 123708011454621)) (node (lf 50032947060803) (lf 1130514566271811592) (lf 50032947060803) (lf 50032947060803)) (node (lf 1666396739890462770) (lf 693636810148102166) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1080976068271767559))) (node (node (node (lf 1237127) (lf 12080431156) (lf 1237127) (lf 1237127)) (node (lf 129754184655018) (lf 9371972912422530613306) (lf 129754184655018) (lf 129754184655018)) (node (lf 12544182333624451366932) (lf 1130514568285077542) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211553) (lf 891820483057057854) (lf 3211553) (lf 3211553))) (node (node (lf 2214731785) (lf 17046683738) (lf 2214731785) (lf 2214731785)) (node (lf 516135) (lf 6845841480) (lf 516135) (lf 516135)) (node (lf 105785658223678075989245982) (lf 6124994647185017716744) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309929)) (node (node (lf 102814874558611) (lf 810740299017388072) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289283) (lf 9372026971011221946454) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642281) (lf 6124985642184786214924) (lf 66528037642281) (lf 66528037642281)) (lf 864783496760524840)) (node (node (lf 55528894308389) (lf 1080958476085936172) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 1130514566540247052) (lf 1679437) (lf 1679437)) (node (lf 9224480056518695862450) (lf 7969876227838769135638) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1117015862219309152))) (node (node (node (lf 221195) (lf 116561118134336) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 9371864829330008408128) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 1130514568956166192) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211569) (lf 8560199085085080240196) (lf 3211569) (lf 3211569))) (node (node (lf 1543675923) (lf 139654620758136) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058732654632) (lf 1117024657037197384) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 123710025179297) (lf 936823494652755976) (lf 123710025179297) (lf 123710025179297)) (lf 3187075)) (node (node (lf 88521223348365) (lf 7822338313941447966760) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 1144046255204073562) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 6272586616372495335436) (lf 16175177901) (lf 16175177901)) (lf 864790093561856052)) (node (node (lf 22542605918217) (lf 7822338320538517733428) (lf 22542605918217) (lf 22542605918217)) (node (lf 936861435992506508) (lf 1130491477466808342) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2039929) (lf 999887084515000352) (lf 2039929) (lf 2039929)) (lf 98966515908636)))) (node (node (node (node (lf 1335431) (lf 117659019165736) (lf 1335431) (lf 1335431)) (node (lf 127555161366694) (lf 1116991671688314932) (lf 127555161366694) (lf 127555161366694)) (node (lf 14966972615) (lf 1130514567479771162) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 765703200279183398) (lf 3293443) (lf 3293443))) (node (node (lf 7527046286980775231620) (lf 17046683720) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 9371972915721065496640) (lf 106114751766673) (lf 106114751766673)) (node (lf 136903762043093) (lf 1130525565549002822) (lf 136903762043093) (lf 136903762043093)) (lf 3227975)) (node (node (lf 117108525670533) (lf 8265060165114212745244) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 8855401042256591503444) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132933) (lf 882780298319216648) (lf 130307766132933) (lf 130307766132933)) (lf 14228185172)) (node (node (lf 14966579351) (lf 9150611973642008690728) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 9372063014101892137072) (lf 57729796874309) (lf 57729796874309)) (node (lf 7583965233) (lf 720657306655916052) (lf 7583965233) (lf 7583965233)) (lf 102263910383674))) (node (node (node (lf 4630618117) (lf 11543593004) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 918836584605384762) (lf 1417261) (lf 1417261)) (node (lf 1008921229322190992) (lf 16844832804) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244303) (lf 8560226090190170095654) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 14362034262) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 1144026463994478664) (lf 12148170915) (lf 12148170915)) (node (lf 794701) (lf 7305541231908302716936) (lf 794701) (lf 794701)) (lf 3244383)) (node (node (lf 32437673631771) (lf 1116978477548650524) (lf 32437673631771) (lf 32437673631771)) (node (lf 14161600707) (lf 1080980466318524500) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 8560181037701221892104) (lf 66528037642343) (lf 66528037642343)) (lf 16644137080)) (node (node (lf 1008911880453079184) (lf 94564845682732) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 58829979607107) (lf 1130531058946473992) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 6272640665065582018582) (lf 2007251) (lf 2007251)) (lf 117654589980683))) (node (node (node (lf 40134925950981) (lf 139650057355316) (lf 40134925950981) (lf 40134925950981)) (node (lf 1433647) (lf 1080966172667363386) (lf 1433647) (lf 1433647)) (node (lf 1098997070630109380) (lf 1130531060959739942) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326245) (lf 1044942872669356094) (lf 3326245) (lf 3326245))) (node (node (lf 5436219409) (lf 131956428636256) (lf 5436219409) (lf 5436219409)) (node (lf 4228177943) (lf 1026943867054456904) (lf 4228177943) (lf 4228177943)) (node (lf 140202833862815) (lf 7305586267904576503816) (lf 140202833862815) (lf 140202833862815)) (lf 3408241)) (node (node (lf 837755303000948874) (lf 9371783751342576058408) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 117111747289221) (lf 1117015860944044122) (lf 117111747289221) (lf 117111747289221)) (node (lf 136905372803301) (lf 7231790286609372577804) (lf 136905372803301) (lf 136905372803301)) (lf 92368305602600)) (node (node (lf 88255274414891845003001860) (lf 837768492777685044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336231399437) (lf 1130488178797658132) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 8560226081394077073430) (lf 2007221) (lf 2007221)) (lf 131950724382822))) (node (node (node (lf 1269899) (lf 125357211287616) (lf 1269899) (lf 1269899)) (node (lf 62125695672361) (lf 954868681233039424) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798002144061571222) (lf 1130531061630828592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326257) (lf 8191327254005001420868) (lf 3326257) (lf 3326257))) (node (node (lf 10403094675) (lf 7527109337371195686940) (lf 10403094675) (lf 10403094675)) (node (lf 1414162721943142426) (lf 954875278302806092) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709958062240) (lf 6272640657369000624136) (lf 123709958062240) (lf 123709958062240)) (lf 3383707)) (node (node (lf 87971467526284) (lf 8855355982071061905448) (lf 87971467526284) (lf 87971467526284)) (node (lf 963883583311200390) (lf 1080987063388258400) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080994217999302828) (lf 76969974988812) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 98965375369268)) (node (node (lf 2751782921) (lf 954862083089530932) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 1130500273559961622) (lf 1695823) (lf 1695823)) (node (lf 136905708437720) (lf 765703198936973348) (lf 136905708437720) (lf 136905708437720)) (lf 116558702215196))))))
set_option maxRecDepth 524288 in
private def p27236 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18cc37c86770506097c1308fc3847a318a76fca1f1dbd3eee60c8fc3143f0c6450f8fba9f87306441f8edf864a2aa2334c6691dbe0a0a554c607155127762cf8a5e936b181430389b513ba0c2c4dd4aa9943e28ba54ec609010201f412c8772907f27ac7e1883f18322a7414c8a1e953b20fc60c8fc30c0a0c444ee4a1f8c0a0c241888aaa907f3c2c50f8299107d287e7e18605153a0a744ee89bb0616287a54ec5c31f8616ec2e586050c123f145538aab0622300416d8c51042e17f42918c8d1552152c54e4fc59f860c2450fcc010b76173c2e182db05c60bac6288217059e287a7e1c5bb0b9e181c4da8299145e0b8c16789e093d727ac7dc4fbb861e3af27dcc60710d918462f384cf0c2127ae7da8fb91f823eec4f54fc19e163efe16d8c009f7b10346424fb780fe181c7db49eb98a230fc03f823f0b76173c30382cf13d63bdc062823918c609145e88fab17d60b2c42c49eb8b9e16ec167807f047e170c303802901fe08ec5f58c63059609044f58c7305d6085c50fc5fd143d3eee03f823f0c0e0c9c192819505263c9411c8c3f17a209146314fb99f6a30627dbc23b047200a40628ef69f6b0c4430288f29f6706547924fb19e5e0caa7d7c04101c23b0a785c19b1e153eae03f86071f553eb603f8607006600d45e88beb1f5703fc0ba815e85770aec18882fc9e5f038c7974ef187de026a37ec6ff0dfa3bc27cfcc150ae2307a75aceb5174d3c060218f009f2b103c2058f9497c3081c61c4bdf816602e47814bc197c22f7c5e0816517892f7e0b6816717bd2f865f08c0f02d62f1a7c4cf9f1f122f327d4cc691dc6319a7d3c3d107ce0f5c7d2c03301153e8e37586629f4303640698ba09f3f091c1218c3a9f3b19647cdc6eb0c553e1e02881fd1f0d3e662b88c569f2f10342088f9598ae3b8c62a4f938c0a11a423784eb18b93e4606f80ac8d171bfc3454ca18a5a14c46504f8f866e0ff21f3c0831dc60f445ea83e719353d0606e80d917512a863028aa11e8216245554f8d88d62d2a7c5c16302993e261208bc89f0f00d40314f8598ae14c464c4f459e8a02327c1c6f90c653c1e78382869f03304c60f85311dc630727bfcf6b1d8d3df664d8f5319593dee28b8f158b6e3c543634f798b1216045b94f77836e0caa7a9c41f1ea53dd62c18b6c9ee7060c0b380ad01163dc631d86f70c613dbe03e8041012d3db6303860514ba160c52c4f6b80ae3da60368f378082010c0be46178066188403381e50c4e003430b869b06ed3c4e20a8f128d4710342088c988c471a8c05686230c89188633086650c2e188431386a11e6d3d9e31f80ac9e633cc413386071e6630546338c6b175e10442cf8b6914b6051c30ec0ad0c7618fc30b861d0c4e1a7c79bcf3700cd3d96375869e9ec7139c23d4f618cca1b0c3504f5f80a2014c62a4f5d838e0792789c07d1e253d6e199846f06f53d4e3028f529eb314c41bb4f57805208f27aacf2518553d4e23c84ea9ea310342088f4f98ee3b8c63a4f4d8ae20ccc25983c69e1701fc7854f4b8066033c7954f4980863b127a3cee3193d0a2614480ac9e8b18cc7a1c6f90ced3d063028aad154e163c5514f3f81ba0c847844f3d8b0620ba79dc05900dd3ce632586eb0c7d0a2632182890cfb188433e4f37800a0dda79ac571180d3cce03b807918293cc606f80d917713cbe03e81771e053cb637b864897c701f40b18165012e011c5f14f2b80c602b4782cf050c4d194636d8650988331045d5838f18853ca630381c904793c9e14c806e9e4b05cc78d406b80aa01aa791c0e306553c8637b869a9e3f069c0568f050ca93c76020806e9e37181c78cc07f02b93c5e07e81329e2b1bfc3734f1387ce0f42767c0831d9d3c4631086649e1f06dc2804f0d8cca02b431086429e17181c08281609e130a0c783c0ad0cea3c1637b863a9e07011c04b4eff9dfe01ba780c05500e11b8e22e812a8c4b18943714eff8c12172c2dd80450a4d3bf6070806c9df703840374ef981d201aa77bc6071deb01fc0b045ff8bba127c2ff41cd839607342eb4ef38bba182a778c5e10c211a0637d86808bd317a43084eef8bb217fa776c6050be2184a775c1b70a053ba63038303060a0b0c11b450f8a1e175a773c2ab052e032a287c0290056143a047c08f036a05ea2dec5cb0b7a182a222c279046d10f621e80b708893b9600a802b06cd3b8e041841b067a0f52770c5df059d0e5e1cb8d45072634ea1cbced91a920e5c69c4edf8dee19d2183c607060d3b76302860a9db702dc06381bc9db30ea41c88d3e9daf016c1c04ed5857a0b3a769c0bd018600ba768c05b08360dfa767c41d07a93b3602a80f100d93b2e074819703753b260cc84e29d8f03a40cb81bc9d8b03a4761c05500d9180e2ec86029d8317642f885fe9d7f13e420c84429d7b18143038a609d771a6c75cc6f70d61120e2f8856688fb120c2e3847c9d6f106422180b309cd3ad65db84b317793ace2ef85289d63139423e43cd81060cdc1e644e5882e016c19a838089c3139406384e09d5f0154076806e9d5b066427c841909cd3aae02a841707013aa602a80ed00d90f361f1841507993a9e20b837e8b7f17542df82ce9d4b1bbc364c6fb0d913a8e2e685bf1d4315f43054e9f8dfe1bf274ec44f08a200ba74dc5850b0e02b274cc1c904f207ba74bc2810491) (q (ReplayFast.packedGroup 6 0x19ac8088bfd05f215c411845918cc2029c5fa80771802060413e8329155216448054661818a02e430381c1038e08f45fe4639809a3fbc0cf8c01014e2fd45fd819917ee035c03b826f0302199433086c30dee190c33a86391fae0ca41458e9b155118e60cf8fef03322fdc06b80a717ea01dc5fd8c0104de060402686650d86190c05686630dd61a3c336863920222ff40e382f9062e164c1185011814e067c5fa807703322fdc06b80c50172181c11c824f047e3f9c5e1500f881a301a0f0c40d08220782806c57118c5402e138804d01b202b431d863f0dee1bac33a8663051607942cc8581154140260cc8c2ca00f071c17c9005847e08aa801c6050c0e0c241878a52a00318143038a93062228a27ffc04d03ee3fee01b80629f873f0c0324fef85b63fba7fcc0fb00ee3fdc0a54fc3806e30fa7d2c0c50172181c0e081c71f8506a60d1812f014e06843028fa5190e06a4640838f074a320c644847309ea13827d2c39507563fec6418473191106a60538c1901f601dc0d1812f0342035c0c080c7016601347fc81310c921bdc31886551ffe06a4276843f07ae0fbc7d28bd09fff02cc05c816502ce2fac5e880471ffb0fbc04c4ff9818e02fc302846909c213d4644846d1ff2320a7fdc0c7017e0e541d08c8319023fe619a837e9fef1814327864d0dd61be4325865702623fd60d48ff388d213b42704fef85b231427f3c03302ce02223dec5c30b9a01e403a807b18522f346348fa91dc63c4c23784850a0231ac27987bc9fc707c40f44fb384d609846394f9584da02b2186c40d194e3b8c2088c9e814f3f8c0ce80a705b2322a0afc571194d029e05381950302031c06280b9009a181c7f38fb318a2309c7ca8ff11fde31347db823d047e00a4016815f07aa30e40b18c5700f60c3437c863301122f2c1278c4f063e09941038f08861b18f432b80ad061a069a7f7c0a71f2a31447d9813d0f3a0604026807904d602b431f86eb0d3e3fbc7cc4ff1806600d45e58fab17c93fbe0538f951fc6031c05c804d1dc60f5462a832d066e11bc1ba838f18a53fb618f828a9fd70b646424fe79fc63f9c16c8fe09883031c05c804d00ba311477183d518860cb419b846f18820dd27f0c0c7018a02fc05c8fe119093fa62378a489fcf3f347f1813d0f3a15c47f2c2d918c53f8e053813d0f3a3c2c5fd8fcd17fa3cd406380c5017e02e47f0c3d5005a07ba7eec38f06ed3c1627984328f1707f40fb8c3c83c330cc7718c30814f078416f80a7077307dc61f41e1827a1e740ca8f0b009a18143038bf71802035c13781e106523f5c0fe831f07721e2c18887a687733c2c0ca8bf718020c7c0ce8c0b1fb2060430286071e1208fc7db8bfd04523c1451a41e19e163f845e18033033a302c7ec8c0104de06545fb80d7030201340628fdd015a18f437c86190c761bdc32a86270c6204f43ce80b30172181c03181f103c20ee40af8163034e022418c823f05590ee6785819517ee031c05c802b01ea03fc1ea800f17ba301c1dc816d01153f86785819d18163f64600826f032a2fdc06b8181009a03147ee80ad0c761bdc3138fab17ba00d40318fdf83ee2fe27eec07900ea2ff47edc24f17853f66205840f180e3b8c60240a7832a031405c804d0c0e0b7c7d68c2d01ae018c31386290dee1be431d86490c663f64053826304d231cc6318fb7049e08f411f8bd1005202240b1815e9fb3065461680d7033a322c0c0804d1fb22fac07b813108de320c7718c8500f6102c0564fd9832a30b406b819d1916060406380b9009a181c7d580ff17a2057c03a8163015a102c202840f1f4e32127ebcc7305be2ffa7eaca1f145d3f4e13a8c4c849f01f4303824f04713f467b880ac9f67035c0678c271f662f2a7e7cc6105f231ca7e6c0810cdd3f2e7ce81a69f930be40a54fbb809a033c7dd4fc781660ab27ddc08900ca3ed67cd86349e7f0be41154f2980f208aa0aec07f0c0e09dc15680b301ca057477b80ff02fd1bee13a823c8cdf181c337468d8df61a32337c1c904f208f230fc66f001e1b0c30f4f059e163ca276fc27703cd3af60568f0500c92a7600a804102fe057a3cec79d1f6a2a724d8c0e906511e7654e86071d7a1e7476f8f3f17ea26c407e8133033e183c6114f3f9e163b7c75e8a9d136203fc77b8f29833a27863078c0a9363181c2dd85cf13620b444f049b185ca26c276fc2d9153b2a7444185bb0b9e181c60c832700fe065476f816101fe0b4276fc9b105ca216254ec2e913611bc637986f093d7190c05649bb98323c2c60049b1905219de30389eb107e2a747dd8f0b1dbe31cc600804f0cee30b40c289b1018a031c0ce8c8b1376318c11e8f29005a31441ea8263190a01ec2058f3e9377104c4dd49b19e163b7c6008677185a06140278c73153a181c0b0815d005200ac07f817f1362318c4dd83ff081a3f161ea8c849377098403c8f3e93633c2c6008185009e181c7db823d012a032412f83d1190a01ec2068f3e8cef2a7476f8fc51e1630040278c730c0a181c0ca816102ba3c94014802b01fe058c5e88beb00ea034c01d80890c661be431e8677136208f4064825f07aa0a1c642859f081a321c0568ead0322322a4d8c5bb0b9e182412c89bb05a20b8c4d84fc598e6181c18c8329032a05840ae8f25005203fc0b18bd117d601d4069803b0112) (ReplayFast.packedGroup 6 0x1be432686ab1fc215c4259814d0513131c1e2428180be3f3463180a71e66031c05c804d006e0714007822d065a15c47e2427f86423c3402f81a306520a2413f8fcd1fb2029c02f8fcd1e6606040268281041a3c22140c6050b0a162c555427f85022a8414086050c0e09fc2c18a3484ff09fc053805f1f9a3ccc0c0804d04523a6c31d86f71876189c7fd42898346017c3028f0d06523f34303828906422ab45188aa704520c44631428980be3f347868fd903460ca40538181009a0c84799860505122ab42c98aa69e1b068c02f8fcd0c123c341948fd904ae3f9a7f6cc8b033e30027f3c5990346029c02f8fcd1e6606040268fed18923f9c0cf8085006605ec7f782432016306460081a902ce3eea805c605063e26d4144859313793fbe0d180a7010a05ec0cf805f1f9a06040268605182a318c5fe8167063e3fe4188890c9fdb013401b820700c618ac3758679050e3fb41208c629fcf017c7e680a7030202cc0268c49033e2fe461f8c1117922f8c61d82f91ff13f7e31d80ac9fbb3c4c6424fdb863e0be44d94f0d88261664053805f1f9a3ccc0c0804d1fb208347864fd99f6609946314f47815a3c1c31d86f70cea3fb46318241187d3c36056863b0dee19d4190828a8f173ccc60a81c70c7119b6205840f190a16467718c8280bf017c186c27104e631420b4c2a70651017e3368591014e017c62e8c8b184605a463782f9061a1e2a3d3cf47194d1e2e0b48c6f038e029c61180770302031c05c804d015a18f431f86f90dd619ac34f82310ae2329c77183d5193e0cb419b853104d33f7464b4169814e308c03b8181018e031405f80b9009a181c11e802d03820f546248ca703ee103431c85310702327a02fc66d04d2065c0c0804d0c0a104c786832900be1e9c03b80ad0c7e1bac34f81690f16309c6288c57189e183c7ec4f59863e2a4a3c5cfdb0f163d627edc1970652031405c86050c0e07040e18fa5047a30f43078c2918d23f6618f84b315253d662098181009a01dc05686410db61b0431d86f70cea065c19486390a623f6c3078f591fb230cc25990029fb7104c0c080c7018a02fc05c8607190a320c6318c73096608f411c802d047e0e1c14384690b12135a7acc60f1fb20c7c7ac90029fb301dc20986051526402c7acc4b318ed1e9e13481970652104c0538181018a02e43028607182630646078c17182a183c0fe831f047a1e9c0e0900a80bf09a40cb8f0d0652104c053818100f2017c6098c19181e305c0e381fd063e402a786c4130cda029c0c080c701720134786879d18263d647998c151f3e02b42b88ee307aa18fc7c08c1d065a0cdc3758c1b0d3e3f727acc0a70302031c06280bf01720134303823d049e00b40e08bc5182201d40fb86390a620e0460e4f0d882619b413481970302031405f80b9009a181c03b80ad0c7e190437586db0d3e1b0402f81691e1a30b46198c290c1e12cc11e84d7005211a409b4f0d882619b40c0804d00ee02b431f86eb0d3e017c0b486410db61b0431d86f70c4e18c41348197014e031405c86071e1a3d647ed860f1fb212cc6348239049e08fc7f38bd69fb701dc06280b90c0e318c11c824f047e3f9c5e84fd98cda09a40cb8181018e02fc26b84691fb20e146334fd9814e0314302824f02f625040b38fff17913d663028c5118ae313430784b3049e05ec5e5816712813c36209866d0302013403b80ad0c7e1bac34f805f02d2190436d86c11e1a314462b84f18c1e12cc27884d49e1b104c0c0804d00ee02b431f86eb0cc618ec37b8631018a02e43038531034a08f411c824f038208fc0f281f71fce2f220d2c60518c631a430784b316d905a606380c50172013430383b507aa00b41968337047a31946268f0d1f51017e209866d0302013403b80ad0c7e1bac331869f0c7a1be4355864d0c761bdc3188269032e031c05c81691dc60f441ea83d7065a069419b84231e263d647ec805f17aa059c7d34fd980ee314c5e5803902ce022a02fc077009a14c47ae837700be0e3c7b98bd29eb301346138c31185e3c362988fdc834b02e40638269032e104c0c0804d00ee02b431e86f90c9a1aac0b483d5065a3b8c31f86eb0d3e06946138c3518620e547ac41a58b2209a40cb85010172031c2098181009a01dc056863d0df2193435586410db61a440b483d107ae3b8c31d86f70d6218c430286071e1a183c17c831714ba29540d284f31f4e14c462c4f0d990e320c2798395085905a603b8413030219845548c85096615c40b44aa98c0a181c30782f9095e294a330c6070cc230b2347c571149919b613481970b22029c062860701ae036406780db181e30b461b8c2b178e30d41278f131852198661982f90ae212cc52642698b223fbc0538181018a02e4026860717ea2fec60580770cc23f641348bfd047a00b45fc81f704e219b431c80d9019e3f6c5ff466d818e02fc2988381180918e678681e484d33fbc5fd82690b22302c7ec80a717ea181431c8c07096615c45b9860f180105a61e3800b02d2053231cc661018e02e40268ee307aa301419683370a62300c1c783770d421b0c33281ff03c916467f7819f17f63f7c7f7819f180206645fb831d1fde067c5fd8661014e2fd403b8c0104de06645fb80d70302013431c81e50b222ffc2988c051dc6301c20680ad0c7618f437b86f90c62))) (q (q (ReplayFast.packedGroup 6 0x9a406280bf05f2052c004822b047e3fea61dcbe303a6029c02f8fcd1e6610440c0804d04e602b431d86f70d62195406380b918d630a41ca8fc518de12cc2798c69085a2fb61eb83d097c7029c02f8fcd1e6610440c0804d04e602b431e86f90cd6193405980c5017e02e40b184bb17c62f0461d82f9202a054400480f904562fb411f8049012d30ee614816517cd2f8e25d816303a6029c02f8fcd1e6610440c0804d04e602b431e86f90cd6193405980b918760be40a88ef100122ab4115823f012e2f8c1ca8bd89877074c053805f1f9a3ccc2088181009a09cc056863b0dee189c6358395187600dc0325019872a019280bc3d7085940165fe8bc317f22f7c7f4c1c520093c3602681309de3059c6148c25038a09141154c65818e02cc05c83d101322f5c2598bda955b017c7e682730822029c7998181018a02fc0258047202a2f4a278c33707a9074e053805f1f9a3ccc2088181009a09cc05686410db61b0431d86f70caa2ab48058ef118d2300c6148f0d09e20ccc31e86f90d56186431d86f70d2e189c20880a700be3f3479980b3017201340b1816517ce30ec02380371fd2026463283d7071e0f041a980670286074c0074ef1955a402c053805f1f9a3ccc2088181009a09cc056863d0df219ac17c9017045608fc7785017814e017c7e68f33082206040268273015a18ec37b862704d2031405f81c1000607a40f88c4b0736019a778cef1155a402c17c80a700be3f3479984110302013413980ad0c761bdc3138269018a02fc7fdcbe3073607b4625c04d03e2085c7fd8c4a97c7029c02f8fcd1e6610440c0804d04e602b431e86f90c9a18ec37b86270166031405f81ed03e2019c0008033006e052c6128be31791405602680ad0c761bdc3138039071e404e03381f103d93bc6556900b05f2029c02f8fcd1e6610440c0804d04e602b431e86f90d5619ac32680b30172065c0cc8ef12022325c6058ca7066203ec2b8814b045e0f0c0b1823f07ae021c04e8bda9de306640cb8aad20160be4053805f1f9a3ccc2088181009a09cc056863d0df21934778804b009240447f3cc0b17e62f6c07d816b02953bc60cc8197155a402c17c80a700be3f3479984110302013413980ad0c7a1be43358ef1038208c40af82f920213bc60cc8197155a402c17c9011155a402c17c8181014e017c7e68f330822013413980ad0c7a1be432680bf1de202e401780f50296058c7f486ab0cd6329c5ed833320253bc6556900b014e017c7e68f33082206040268273015a18f437c86ab0cd619341b785cb0b9a006419683451fce3bc417c8607202a067c30e8ca6a02b0be430382d90c3a301a809c571045e021c1e14ef185f23bc40cb90118c1e173426485c306de1214302860714a62924259846f180d402e02f8fcd014e3ff67cf879c9de3060405980b91de2058c7f48ffd02ce19827fecbd709663fbe2b883c69fd302cc05c8ffc9de30be4302860702960024115860f047e241c778817a9fcf172c1b78aad0b9a0d1400c80a700be3f3479984110302013413980ad0c821b6c360863b0dee195405980b9182a31a46018c291e1a0fbc04c816309e33f142788c6e9f8b029c02f8fcd182a06040268fc49e1b017c7e68c29014e30540c0804d179a05ec0b38f0d18de3f160cf8bfd1ff20c240d34f0d8c0a183c2598940980706040cb819917fa31bc237860f0966135a556c411014e017c7e68f330302031c06280bf017201341e883d507c63c4c1eb8aad18ca09cc74d80ac955b0cb400c802b005a1044053805f1f9a3ccc0c080c5017e013413580ad155a3a6c60d8bd30c1e0be40198c031ee6065c6174c0389920dbc2e186050c0e17342428fe918053a6e31d86f70c4e00b40268e9a955b029c02f8fcd1e6610440c0804d04d602b431d86f70c4e031405f8aad0332325c74dc039071e3f8c0334aad814e017c7e68f3308220604026826b015a18ec37b86970c6205ec5568c2f178e00e41c78351011611540938bc0955b09ac20880a700be3f34799804d1d36067c6118c97155a2f6a74dc26b0822029c02f8fcd1e66013416c8c0317862fd4556c0391ee52aae2348a3581f604c22c5d009191509a61348c7304d23d4402f8fcd04d231840538c1705f2181c2c58c751dc631dc30ec571096229321dfc26b05f2002c0068151077e08c22c5c0a700be3f34799826918c209ac0c0804d015a190436d8691014e09a460b805f1f9a318417c81810b1630ac30e8c7d033e0b645ff461d9f9a318413582f90c1e0c7418b458b86de170c30286070b9a065c0cc8bff090a31f42c2c46f0c1e292213fc04d0c3909a613f80a700be3f347998181009a3f642c2858b00be3f347ec827f014e3ccc0c0804d0c0a181c51880ad155618fc6078c2906521bac17c8a35145e1a7c2b88268946310345184aab8332065c555860f05b2302a555c0a700be3f347998fd90302013405686410db61a440cb858b062e0b645fe82f917e9162e02680a700be09fc7e68fd90636162a134ca31018e02e4026860f0b1e09a40cc8c331dc60f54618832d066e0ddc1c78c2e84d3031c05c804d194e3b8c1ea8c9f065a0cdc1344a3183c2104c5184aa18c1e03ec259814d09821352518c41103321e9a336cee3194d162e7e68f33030216168048c2d1832318c64581970cda300405680fb0c7a) (ReplayFast.packedGroup 6 0x60402686050c0e2fbc0cf8bdf03522ab47718269029e193437c863d18ca02b20a7c14d029e03ec17c8c0084d3017c0a08bdf014e3f347998181009a1a445e980ac835305240a080c70c0a181c13481a9062e3b8c632cfbd05f2294c2c98a4c862f30c4351840702ce0f9a0d4c16304d2017c0a08bef17be067c0a480a71f9a3ccc0c0804d015a18ec31e86f70df2189c326866b0d560c5c7718c3b01f6054417c8c2d190a06a47f78c41800a019261dcc01180e0efe1df8fee862f320c17c831684d32fbc0cf826897df017c5ef805f02820c740a480a71f9a3ccc0c0804d015a18f437c86ab0cd619347998181018e02cc5f7814f029a002c61d82f919063b8c7f78c849877190436d86c10c7a1be43558c631f5230a463783c10c1e0f5c26a84ed09e610fc6354bef816602e40b18bef1876320c6168ee302ca059c6428beb17a215c402383c507ae026261dc6050c0e0be418b8a53149a3b8c5f9c60f02bd2fbe3028c6317c731bc117c60f11ad05260a080a700be3f347998181009a05240cb819903a62f7c0d0831d05f202b431e86f90c9a08bc7718a31097603ec0a54a31981612cc603422f85b230120a4c14100be0604117819f09762f7c0a48be3155a3b8c7de82f9201e28c40268ff8955b067c0a080a700be3f347998181009a30c46028aad01f63fda5f1cfcd0d212f7e1368fcd04e6318a0a4c4bb045e067c0a080a700be3f347998181009a02b431e86f90c9a19ac5568ee317a605240a5800901f63cd41184149845e12ec5e9863f0dd6192c31d86f70caa13240c0860502920be45f18c2c97a718ec37b865500be3f346318fc518512ab66028c67190603ec7e4461b8dd6186a348c40d1f51162e1398c40862f058c618816502ce2fbc5ea8bdf1fd2310a134c05f1f9a3f945fe422f80be050418e8fcd0342029c7998181009a074c17c826b015a08bc31e86f90c9a19ac0a58001001208ac118823f04d2327c771815e84d3029c02f8fcd1e66060402680ad0c861b0c36e86410db61a4431d86f70c4e09a405980c50b76172c30286090c0e183c18b8319055a0ac40f882171896166403385230b2e14ec52b431d8826327c206866c845f058c02f8fcd028206840e9826b05f2029c7998181009a02b431e86410df21b6c3358691063a327c61b8ee302ca059c6538bf317b615c45ef823f045d0c760e9826b05f2183c18b831d18623b8c33041d39906322c77184b3190906867d484b318dd0506053805f1f9a3ccc0c0804d0822050460a8c3b1f2905060e9805f1f9a181c2c58141034229346318aad050315c464241a18b1605045e981d30302013414081a120123fe460041a18b160682601c0fb17f90a062c581430501162e5e981d306de017c7e685c30b9a068c0cc858b18c62ab4600848508de32142b884b3169505060a081d30822029c02f8fcd1e6606040268c0318ca2f4c0e980a700be3f3479981810c7a1be4326814d01f63002601c14103a61044053805f1f9a3ccc0c0804d0292300c632c0ad188309b46314c0383a60604302863b0c7e1bdc37586550c960684264900917c73fb47fa8f0c83432f4c05381a097a7074c20880a700be3f347998181009a04bc7f68c6304da02b431e86f90d562ab47a68c84955b029c02f8fcd1e6610440c0804d03a6318c13680ad018e031405f80b909e30f5474d8337190105060e9836f00be3f342e185cd028a050414081a3032e06642c58c01090a318c2378b4b0ae23f82140c16303a61044053805f1f9a3ccc0c0804d18c630b4136816502ce02b45f58bd10c7a2f7c37c8c3f047e1864335828083a71044053805f1f9a3ccc0c0804d04e602b431e863f0c821be437586db0c9a19ac34f86c103a630ec5f18197033227842788aad02963bc400480f901f608ac5ee823f1e5e2fe41228bc2955b06640cb805f1f9a031c05c804d05f2300c6358bfd18de31a41ca846f07aa0cb41ba49e19e6618143038aad14a6054407d89e0955b0be45fe8c6f0c1e11bc26b44f182c6029c02f8fcd1e6610440c0804d04e602b461d8be30332065c0e9863f0dd61a7c31e86f90cd619340a28ef109e22ab45e98c65047e08ac62081c517f1319606380b30172182404b809d003201241ea83f497a717342e1836f090a18143038fe70b0a2f0a556c5cd0b860dbc24286050c0e02140b58fe70b0a2f72278c0bf018a060402f80a71f9a3ccc2088273009a02b461d8be3032e0664778901503a618fc375869f0c7a1be433580c7017218246558aad200a3194620823f17be2f4c27883f89883029c02f8fcd1e6608ac11781c5189215c46204cab818a017c13480a71f9a3ccc2088181009a09cc0568c3b17c6074c0598609010a096c65581b1055a0ac410b85aa995702fc062805f06de029c7e68f33082206040268273015a30ec5f181970066066480a85cd0b8612140e98ffb07320e546558c9308ba12927fdc0a700be3f3479984110302013413980ad0c761bdc31380c5017e404a778c5cd0b860dbc24286050c0e2ff42c28c6e9877017c05380c7018a02fc05c900b07aa3a6c19b8c1a97c7074c053805f1f9a3ccc2088181009a09cc05686410db61b0431d86f70caa2f8c7788c6b185230ec7e28c6f0c1e13cc26a4ef197c6029c02f8fcd1e6610440c0804d04e602b431e86f90cd6193431d86f70c4e)) (q (ReplayFast.packedGroup 6 0xdec60380c108d204e232ec077009a02b431f86eb0d3e017c30283331792313c07c80c909d6139c234837507320e540eecc5b09ea316207cc0810c7a1be430c863b0dee19743138077009a181c11c823d047e005c01481c1187200dc103800f03ba019c07c82c707320e3c5f28c5b0dc6314a5e4c33301020134056863f0dd61a7c02f86050c0e14c4556837b08d213ac0648419047a31e40e0847e876f020403b804d015a06a402f860704ea093c11c823d047e007c0e08bc919560edc64c4cab8c0a107c27584e7019611cc07980ef0a050ede31e86f90c3218ec37b863100ee01346218bd5006e0eda5e4c077009a02b431e86f90c3218ec37b8631179200dc6598c5717960ccc6554cb3809a14c40fb8638979318f437c86190c761bdc3188077009a31145e48333006632ae655808898db09cc03b818b009a02b431f86eb0d3e017c6348c4d18da319c7a98c9785be2ff2636c05f009a1814199853106f62ab42348c6b083213aa5f7c41909ea139a3cbc26504de313a330cc6b09ea31b20d4c4af17de06a464582318cc201dc0c582f90461198606780db0cc108c61368c971dc6327c2088083009a02b431d86f70c6208c463e879714c632b4789841517da2f6a531c6050c12181c211859f0b5e298c2c78a5e8f2f09fc1038c4884633b8c64b8c9f082209b402680ad0c761bdc31f86eb0d3e1e5c02c863d0df219ac358805f04ee0504656823117a614ac6598c65842e07b2118c26d01060cb400683d304620f5c6328583085d1e5e64f841100be01343038c5d0a621e5c1bc82df08d204e460541a9895e2fbc7718c9f0822020c03b8c6f0cde317413885310352322c0c58fdc835312bc6378bef01b206a413a8c7c9fbb020c3378c5d192e3b8c64f8fdd04fe07f463e4c979dc6327c1c78395192e0f346564fdd9dc6327c041805f04ea02940a0839519593f6e2958a589f9316a46594fc598ba181c64f8f958a622962127c275049d0ede6178089076e32ae0a1800e97db090c5f645959956167c2ca8f8d810601341ca8f030b023e32781c395010601347814f8d886610bc26583d706ea0cb41e94f4d8c0a160457a4f0397a60de419684cb202e0f4a5f6cbed185d050604181409de30cdc74dc0e507f9050620a80f302820f52655c04d072a020c26884cd06ea10b419683d707a532462c185891eda05144a34c658c0e181451e41a98106017c30380cd01b2033c06d81a9047a007c065841518f2093c5ec4c2f80660232612c6050c0e3e1452e4a55994618143038501186613cc52a4c0385ae315a5f7c4af0962329a556c401009a0ccc5564bd3809a2ab61ca8376814b01343378c5d04de029462446bf81b2033c5e7468f8d6210ba23fc1fd0c71029e3038081047a007c053446b97ae09641218fda814f182430380810472029c06543ef86ea06862348134829f01340e08003038e019c7f18c568293058c05b80bd02ca059c5f88f0317ad050601080ca814f039c12e40a5815a07dc01b863f1f36019a02fc0a70282033c06d805f178a3084789900a80bf050406d80cf018e181c0a7819902920f9c0d080a500be322c140cca705f21a3a02fc0a50342050406780db018e05241f386050c0e017c5268a530c1e0a02144c4690261017e05280c70282036c0a481a1019e0f9c0a78199032e170c2e682f9180232142b8805f08fe3e34644405f829e031c02f814101b2036c0a480a505f2033c1f38c850ae22f446438fcd1f9e068405984fb15b210fc22183ef0b5232041d38c8c814b031c02f81491f9a02fc633838500be05047e6814f18c60664637860f032e2ff407d81a1014a0604026846909ae1afc375864b026106860a080cf01b6031c0a483e7029e06640cb805f1f9a170c30286070b9a074c0d0828905f22ab4653860f17a611fc652846b14912f4e0a4814f0332031c02f814101b2033c06d81d307ce2ab4653860f17ae328c63b8fcd03420be405986050c0e13ec51e843f08860fbc2d48c91074e32a2556c149029e066402f8fcd0342074c30fc2f90c0e15c44364149829e06640cb814101b6033c02f8fcd0b86181430385cd06de12140a4831d17a60be45268a530ae2183c30f8aad18152f4e2e685c306de12146458c01190e2f442378f1305022d2a18ec5cd0b860dbc242860518c62ff4637846f0c1e2d3a0a4c5cd029e06642e1819706de12140a080db019e017c7e681a905120c7417c8aad0292187a556c5850cc32f6c7898cac8b0b181430385848c3f4044653414980be3f340a080cf01b6053c0cc81a9063a0be40cb828901f6028c0538f33066612cc2b8814918910c766458c8717a212cc7ee428994622f0c7898c08835331bc5e68c6b09663c4c634414f8282035c0678bc701b630d47898c3300be3f3461485710c0e30b40a782f90662293461783b707de290a0a7c14101ae033c5e380db186a3c4c619805f1f9a30a42b880a3014e3ccc616866105f230dc0cf8bf701f630940a4c04d006e071430f82308283029c0a08149183a3b8c80541498282029c02f8fcd1e66060402681490352065c0cc8bdf063a02b431e86410df21b6c326866b0d561b04144814d029e300a144caad1dc62f4c61d80fb02a20be4642857105112f4e6318fa917fa2a846374aad980a319c64180fb04d30be40a841a98292029c02f8fcd1e66) (ReplayFast.packedGroup 6 0x1b8c1bc4c3181060f520eec4110c0a017c275846909ce01341ba837b073214c40ee43cb82860f2c2988c50879701341db81a90c0a017c275846909ce13b40a1839519220f2c2088077186210447b683791d7610ca1e5c41106de18ec31f86f70dd61ac434f842d06ea0de41eb832d07963e12648c39502860edc20881a90c0a017c27384ed09d611a403b804d06660dd434d869f0dee1bac358863f086610b41dd8be51863051c056827118a12f962cc86050c0e29842c48a44876f050c0d4841f1906050c0d48419076e321a52dc63f0dd61a7c31d86f70d620e54026860506662ab41ba853108d2313c270859f17c90ede0a181a9083a321461883b7072a296a618c1a9083a050c64283ff00ee06a41db826d009a051c056863f0dd61a7c31d86f70d620e543028333155a0dd423484e109da10cc2c48f4c94b7181c2b88a3a876f050c52081a9083218241db85af072a107420f83ff019202f409e8607148608e411f865d028e29142988a63189d29163038f6d14b519765228077009a197463b8c5703fa167c7834a4584ce09c46274a43809a01746308c4d03fa14c479843b782860edc520cfcd18c50ede0a181a9083a10641db8c850d662aac0a18bd08d67182404283dd07f218143038a43148a163c52043b7828606a41ff8077028e05143598149076e2aae1278c62876f06a420e83ff179a0edc5e546b3835210741ff8c6918ae0ede13883b6829300cc19983dd011618d431986eb0df21a7c3598690828706a402f86050286033406b80d9019e036c4ae8aab00fa05243308bd719223ab46188c271ea60b7c5fb4c918992053c51cc2df18b1198620c841f193505260d4814301ae033c06d8aab00fa03644ae890705f2033402f86050c0e19842738bd702923c4c1e88c3518b20fac27b8531029628e25ebc05904ee032a330c1a9083a1982555c60517b23ab45e341498c0a181c0a48ead1866309c2b88f948293328c2b8814892bb18146158ead18f1241e30289051d5a30a41278bc6920b2f641278c6a8cc3050c06d80cf01b206a43038419194631e45ec824f18d60be42b881491476036406d8c790c0e01841cd895d042e32ba0a4c6071f2a31620a1c66105f205240a18aab03521074302805f09ce020c20e83d11dc604f43028607080e0f9c64d80851d5a10e418b817b120a32444834aab8822050a0a5c399071e32520a1c1a90c0a017c0a4841d09ce13b4275846901060f5419b832d07a20f5c771866104d6062c03b804d015a18ec31f86f70dd618c4358869f0c96052c647803902863f743278c7515560f9c121808c95570e84216464f81060f5419b802107a2182413b81411d36032a0a1c149010606a420e83d5066e3b8c302805f09ce0f441eb832d09d611a4330826b00ee062c02680ad0c761bdc358863f0dd61a7c0a58c8f007218f437c86190c6213b40e382df001e30140a184751f4e32741d5842c82970134348837507320e3c64a84f51925052633082f9031606a403b805f009a18140a483ff09d6139c23484ed1556329464c805b1ea6301c07d81310c92192c37b86eb0caa193c0a58f45080e328c7568c330356059c18f8bd718ee01f413b8caa9e8b301c16f8c56994b19840a482f9077a3ee2629c31f145d2aae1b786a282931984135818b035201dc02f804d0c0a02b431f86eb0c9605242588c991ea6107c5558c06829f3df460441498cc209ac03b818b009a02b431f86eb0d3e18f437c82f90352017c30284b1029213ac27384690dc6053c1ba46e387320e5465284f51945053e3268077001612ec0a541498cc209ac03b818b009a02b431e86f90cd612c437180590c761bdc358862705f206a4064841919460e540a7822b047e052463b859f097210ba0a4c3950192016403b818b009a02b431f86eb0d3e18f437c864d0c761bdc358862702922f4c29581ed042e32a20a4c0b7019201dc02680050016019c0a581f102c605241578c330b323b6c5f2c4ed08651b8e1b7866104d601dc0c5804d0962315c7c281c703fe18e2348c04d0c0a0e541ba8ff3085919860c581a900ee181c34880831dc610741e883d507ae00b419b86610dc619bc11e823b04ea08fc2088c5518ea323c20381fd00720f9c7a28be48dc70ed42088fa88cc3181402f841d09d611a404183d5066e0cb4010802d1dc6013430386610cde08f41868275015a18fc375869f0dc6316c62a46e3809a0dd41bd838f0a62314a330c41d01060f5419683b5009a3ea4330869f0dd618fc13980ac8d2306a402f86e308221a8c3488f53010219bc7cbd00f05be3e5a371c273031606a403b805f009a1814056863b0c7e1bdc37586b10d3e192c3718fcd18d231946338f53083e2aac5fe4c659f9a013430283330cc210646328c6b18c2167c1ca84331fe60dd2330c05f009a181427584e708d20dd41cc83950cc1319613b8fcd00b210646358aad0a56319463846e384e601dc0c5804d015a18fc375864b0352017c63683b70dc63f742588c991ea63f8616f8c069fbb017c026860518aa3d4c20f8bfb15572aac2754c5b810218ec37b867500be181c63a81fd17ca08fc11d802905be04cc6024be584e618141418287063e167c6188ead19351b8e040827300ee062c02680ad0c7e1bac331869f00be181c1b7865d18ae3e1463b81fd03ca070400682df047a)))) (q (q (ReplayFast.packedGroup 6 0x11a403b818b009a02b431f86eb0d3e09fc31e86f90d5618ec37b86b10c4e139c2768c5505be301423a8c9d075610b41eb837319320ede04183d086e7050c03b837307ba3fbc5ea824f18cd09fe0268395147504ee0c580a5028601dc026841f083a0c34056863b0c7a18fc37b86f90dd61ac4355869f0276315462b833315561a4209dc07703160134056863d0df21aac335863b0dee18c420e841f019202f40a1860702760e5464c83b7078a0f042b88005078d04ee03b818b009a02b431e86f90d5619ac31d86f70c4e107c20e8143027632641db83730781051e2988a4a827701dc0c5804d015a18fc375869f0a6209fc55681f7188902960a18077009a04ec0528c4117a6322c6288c83031a016c7718c85061a02b431d863d0c7e1bdc37c86eb0c4e1aac32581a9065a002c0a383ab06fe3224234847702623002620c40508021e9a5e9c18b014a04ec0a1807700be01343028607061a02b432086db0d823c1402d8bd318ba183c52987d509aa0be42798c4d184e09d407780ca97a73b8c03b818b009a02b431e86f90d56050c302860717a6310474d86410db61b0431e86f90d56062c0a180771961310602d832d07012f4e31e86f90c9a18ec37b86270316050c03b804d1882329417c815100022f4a652cee30c7a1be4355814300ee18146528cae9e0b18143038c9f0c1e2db45298b730fa6160417c8b7718ce3aee13a82a280070134056863b0dee189c03380030c710a8e303808104720a8c06543b981de06f2052c13b028601dc02680bd01920ffc0528c8b190606347718c85061a02b431d863d0dee1be431886ab035200141dc8c6307b715c41ed83c48773181c127823917a208fc1ee808c83533fbc1e08c6307ba093c5e84147809a00141dc8066814b0ffc09d814300ee017c02686050c0e062c18680ad0c7a190437c86db0c9a1aac36089e11dc6051c05281a919623a6e17c8fef14a6183c6534cb1884618143048caf0c1e135421283c1161e3ea412783f8995f329c63783c1049e0f745ed41a9827601340a183ff00ee062c18680ad13c2017c31e86f90c9a190436d86c11dc6051c05283ab01860cb4005815105f206a423483828353062c1ff80c9018602f430382df09ae302c6378cb1047a11dc0d4414783160ffc03b8c5d18ae135c2348aa1028e2fea052cee30c7a1be435581430c0a31040528ca58c1e2b72052c18b07fe02f40a18077014a329c7f78c6e89af183c26b4c418c761bdc313804d000a2f4e0ff806693c3032405e81430c0a181c64f8c550c1e294c5b98b6d05f216046338b7704720a7462181f713250f1e633824f04722f5411f808c876f09bc05b80bd00ee0f5c1ec83dd191e2f54127804918ce401c04d4373809a001403381f7188504ee0a18077009a18142018395076e0c3409d8c8b18a2063429880ad16da2d9c31d863f0b061bdc37586b10d3e10cc2678a3a82770edc18683950806050c03b813d00be01340c580ad0c7a18fc32086f90dd61b6c326869f0d8228ec23483c701de0dcc04183d5004200ac0658275027627821b9c63f0dd61a7c31e86f90d560dbc201814300ee0dcc5e98f850a620f04555cfef07ba298e626824f17950dce302833306e6329c520c60f16d90f1e20183950c7e1bac34f863d0df21aac31d86f70d62189c0a18605078e020c1e883d507ae0cb42178f7917a50f1e1ca840306de050c03b8a4117a63e1429883c718ba309c2c08f04948301346204a3b86de0dd41bc832d066630c47c243b7872a100c0a18077009a18141db8c8b18a206341868531015a2db45b3863b0c7e160c37b86eb0d621a7c21984cf06f119165558bd0876f0e54201807700be01340c5830d015a0edc234814700ee062c02680ad0c821b6c360863d0df2193406480bd028604f430389e1014a08f42378bf9038232cc5fd43b78c7e1bac34f863b0dee189c1ca8403009a19120d4c0290269051e0618138828706a40a1814701ae036c64a4147876e29047e681470286320c6398ee31fb23ef451d43b7876e290402f864f02863ef45314c9381f63c32520c1470286320c5208ee31f79298e5ef8a3a94830c3451dc1470352181402f83b709d611a40a18077009a16366418f53180203ec0c483cb815a3ce409841478352181402f83b709d611a4273814300ee01342c68147082231cc1e58c9504ce0e640c180ad0c7618fc37b86eb0c4e1a7c322c065000a0dd21e5cc8709ea32220a3c58d0352181402f83b709ce13b42758469028601dc0268403072a0f2c7e68c6318e609b42cf84330d6a1adc37586930d3e19141bc80ad028e298a2c6c36f0352181402f83b709ce13ac0a18077009a3294327858d19221a8c520826d189602b464285711475312e0c18c2c94770ccc13b805908d2017c026863b0c7a18fc37b86f90dd6189c355869f07860dd41eb839b071e312c0f48017004a00b45eb80f30a06324c24e83668b1b329402f83b70c9e050c642804d076e06a4302805f09d611a427384ed194a0e5420180770c0e0ccc1ba869b0d3e1bdc37586b10c7e10cc21683dd077616340568147147516367e6860504da16345e687ed01ca2f5a652c3b7028606a403b804d08220f2c18681dd0d3e1bac31f80ad030632566168c918c0a3ab464341dd88220dbc302805f09d611a4273804d03ba0cb41998c311f0a) (q (ReplayFast.packedGroup 6 0x2966278c3d038632ca000c14300be1814052805904ee00041ff8407081a04fc07980cb0faa164c3e6413f8c9e328a000c001027e135e0c58c4b1922053a09fc13f0002029413b8fcd00b2050c03b805f009a09a45ef80ad0c7e1bac325866109ae05242c84661990e03cc0a086ad019516463028c6318d6183c07987d5019509a6330826907b613c60a4828087b7321c20b8c8282931814303814884d331ac20b8c66827f000405282771f9a050c03b805f009a18141ed858b015a18f437c86ab09e204fc134823109ce193c2c881a90dc504fe03b804d014a3f342c5813e87b700040528fcd00ee01341ed858b015a1f24643841919151f2631e86f90d5600040528fcd028601dc3e48231083210740d48ca287b7000405282771f9a050c03b805f009a162c056863d0df21aac1ed84f198c6321c0a081a919090f6e03b804d027f02b40a186050c0e04fc0a4c2f90c1e294a09fc6410db61b0431e86f90d56000405282771f9a050c03b805f18d6183c0a084d518d20ccc25f83c08003029413b8059028601dc02f86050c0e00041ed818b0312312c077814f1802032c275847900fa020c3c98c8317a2321409f814887b70004052827700b2050c03b805f009a13c45ef80ad0c7e1bac32583db09ae322c6418ee319561ab63488c8489af09dc7e680590286017c3028607050213ac32784d705f229343c985711956326226bc469009a319c23c8a3517f90a063038c9f18de3b8c14043db80ee013405284f117be02b431e86f90d563f340a184d707b513c600080a51f9a050c03b805f009a0e54278858b015a18f437c86ab04d2318c0d4864f190909a631f86eb0d3e18f437c86ab0c9a02947e6814300ee017c0268605046213ac234864f06ea164400582688463050c03b8c6f046206a465344f18002029413b8fcd00b2050c03b804d0b1602b431e86f90d56135c63181a9190a020c27844d78002029413b80590286017c30284d701de032c30787d489af190436d86c1014a3f340a186050c0e183c52984d505f213cc61441a986663fba000c0010352062c0a7841f190506a600080a51f9a162c0a18077009a02b431e86f90d5606a41edcc6319063b8c1ed8c84835302947e6858b00ee013405686410db61b0431e86f90c9a000405b814300be181430381a909ae18ae17c858d949a294c2c78a4a89af31bc20f8c6683533f3402c80770c0a181c30784d714a6135423482f909da13cc7d48aa118522ff409a81bd01ea3e2a000c0a51f9a050c03b804d0c0e0e54000818b1896053c631841d190a0ccc2b881a9149a1ab409f86eb029224ec3158bd102ee2fac01a8064800302947e6858b028601dc02680ad0b1a18f437c86ab0002322c20e8c85066606a2000c0a51f9a162c03b804d015a18f437c864d0c761bdc313858d072a09dc02c81430f920be40a8800120251f267e68c6f083a164631f86eb0d3e18ec37b86b11f9a3194634458d872a01dc02680ad0c761bdc3138fc300ee013405686410db61b040a1860f09df13bc26a414f8316063464540a58286017c052814f190e03cc2c683ff1f7a19b42c8458d814a053c64380f3028601dc02f804d0c0a16346458c950832060c275830d0cda11a40568c830c7e3d4c3758c010c96324a2c6c0a5029e321c079814300ee017c026818d0b1a0c34056863d0df21934355866d1906016c7718c850d22032c13a8c630ae23fbc1e2800b098e0532348c081201a1f32336cc510c0a181c29887c50f922d9c5258b6d0196160c13a8b6918c60a4411489ce8b1b02940a78c8718a2050c03b804d0c0a105420b8c8519060c341998531015a2d9c5b6863f0b061bac5b4869f0b520ddc1cd8c8c829f02940a1805f029e163420883171dc63d4c7cb431787fe181402f84e7028604f43518c9b1e260f3475684f502f6323c18b8c9d074a244a2c6c3ff08261044206866d1e09053e0c580a500ee01342c68691061a02b431f86eb0d3e192c0ee8fdd0b1a0294348818b00ee013402f8143061a02b431f86eb0d3e077431d86f70caa189c30284e709da132416f814f1d5a1f4c7a98bf7200606aa3e9cfff18851a460a186050c0e02f40648419083a198462c8ca30a622d9c5258b6d0ae20c2c2c18c6d15162da415082388b1b02940a1805f0c0a181c2c6869118ba316430780f314a61f4c3ea80cb05f23f4a348c18b00ee0134052858d061a02b432086db0d82050c30286070d223b8c5e982f9149a2fcc5294bd380b6017c5e98bd5995a31bc07983c697a7016c0c581431557135c23483849477181456e46918286017c30286071e0a14c43e28b6714962db417c860f0b0631bc75d8b688b1b062c0528077009a0c34056863b0dee189c2c689e1082e31647ff8c468b1b062c03b804d015a190436d86c10286181409d837398ba183c26b8b6d06e22b7209dc1430c0a181c2988a4b06222db2052c40702763144052814300ee017c026860506e613ac273846909da0c342c68605072a09fc298869b16da2d9c37b85830d6210ca1b9c14300ee107c20e8c83190a14c41998aad03521a7437c86aa8277101c0c580a50846050c03b805f009a181409d84eb09ce11a418680ad0c7a18fc37c86eb0c9a19ac355869f0c9609fc1b98fdd00b63b8c7a9847305be30ec2818c6d01de0f1e040827501950dce302805f09d6) (ReplayFast.packedGroup 6 0x2d9a0a8c0f90286000406c80cf01b602945e88f1300c332142b8806115b1053e6288c830a622d9a09dc14301f20be409d40f98286000406c80db01ae181407c895d18e608bc63e40f98286000406780db01ae1814483864501f23f345f140f98002033c53180d701b6241c02f8143019a181407c814f1e0a016c5ea860f0faa032c0a88993052600220a8c001028618140308adc829f181429887c516da183c5ea40f98286000406c80cf01b60294302841713c214c45b38b6d15ae160c307839b1f92051a052c6050c0e31e4643862b1209002e1928009a0064002000c009014a00040a1860508263d440058411081a1e9c7568317065207847718c85014f0c7c800400b8012104c0528cad0822103418b8ee3194500260a780a50002050c03b805f009a135c0538fcd1fb202b431e86f90c9a19ac35580f9035200246438c831dc6321434885711fde0f14005800d07ae05341168163047e090c5e880e7013900261348fd909ae01dc30382f9149a054400480fb0456090c1f38c3b029215c41408f53193106a607c80a509ae01dc026814f0002029c7e68fd9015a18f437c86ab0c761bdc318814303ba321c0d48c8501063c4c20a8bed17a1077607c80a509ae01dc026814f0002029c7e68fd9015a18fc375869f0c7a1be4355864d0286017c302860705f2293452981510016077413d81490b1e08c41bd846909d509ee303814305f2181452984190c1e08c20eec6050c0e294c52686090b5e1ab207cc0a509ae01dc026814f0002029c7e68fd9015a18ec37b86750286318c7ec8605064a0c6c1068a8d1526160c14540a7814a135c0a7814300ee013418680ad0c7618f431f86f70df21bac33a864d0cd61aac33180f9014e07746438c831dc632147f7833109ca32020eec143014a089c134830d09ae01dc30382f9149a0544004822b04860f9c7cc814305f2181c3028a53009a07f42c68f5c814f03e405284d700ee013418680ad0c821b6c360863d0df21aac31d86f70c4e053c000814300be07746438c8307b63144631805b1dc6029c0fe8c85016a139464080390662019c1e083a507ae0e14644843f08d211cc27684d31915077607c80a509ae01dc026830d015a190436d86c10c7e1bac325814303ba31547ee8c5900b6105c5558c5c83bb03e405284d700ee013418680ad0c761bdc33a814f0002050c302860703fa0efc13d808103ba0dcc06080c908f216345b985811e0e08fc1c0802d04751636303858f0b122934185828a88f307f431d86f70cea181462d8c9f0c1e2dcc2c0847884f703e40a780a50002050c02f860504f63ea46338269076a016c63682810c1e1f5406580f106523d6461443bf8c0a182463585af06e63de40a34373810202b431d86f70cea181c31c81c1200608ec11f828283bb02040a78607077d03e605284d700ee013418680ad0c7e1bac331814f01f2077417c8c5103fa14c47ae41dd828604ee30286070b1903e618680a509ae053c0a18077009a181430380f918a2318c0fe80810a622d9c31c8b6d0382160c11d823f1e0d03e60a18001014a193c26b8077009a0c3405686410db61b0431f86eb0d3e053c302813b189a03e40ee837281f3032420a80f90666315a1dfc3bf0471193e302860918b216bc298864f16d111e6801828a877f08fc337414f814a000463c814300ee0134639818b04e602b431e86410df21b6c326866b0d561b040a78c751e9e11e47e683bf18c111e620b805b18e6062c0a18c4f08f22aac63e414f800231cc0c58077009a09cc056863f0dd61a7c31e86f90d56029463c814300be18143c88fcd18c2053c09f839904622fbc63d479198f21e4420c81dc814b101c0a18423000218242d787cd014919be03b804d028607f48018f0889ab18142cf860f16ed029621180010c1216bc05281430c0a31cc63a87c9010219bc6278a3508f231f430787d309a911e602f860509d611e47eb44d5831601dc0268273015a190c36186dd0c821b6c36081430c1e13542cb842b147528d600080810cde313c139818b028601dc02686050c0e032420f823d187a31f40e081f70c1e18e43e9cb730b022dda327cf7516cd029621180010c1216bc0a180a51f9a1f343e440a58846000430485af014a050c03b804d061a1f4c32780ac8fa7108c30485af00be181431f86eb0d3e09fc23484eb0f221f362cf81468f2318146398c4f18fa0686307853116d9053e03b804d00023ecc056863f0dd61a7c31e86f90c9a089c0a1805f0c0e3f3c3c8815101ea002c07d837503422ffa052c4230002050c30480a51f9a16bc3e487cd0316053c631841d0b3e32142b88b6e8f9b050c00080a51f9a108c30485af0f92162c1ca8077009a02b431d86f70d62167c21984bf085d1f2630286071f9e293452986ad8b06293a32ecc7d08de2ffa052c4230002050c30485af014a193e0c581470b3e31ca0a3c60516ee2dbc2c78b68814b000418680a5044e01dc02680ad06de108c30485af072a050c32e81470c9e3174628841d05f2296c7c28a44828f181c6278fcf028d1976000830d028604fc327814918a1193e03b81fd0a62000a09fc14918e5029600080c9017a181c09e8423072a04fc11c823d047e00b41b78077009a02b431d86f70d620294327865d0841193e1ca83d307ae16462cf842e827f0dbc30485af1485))) (q (q (ReplayFast.packedGroup 6 0x17342e1836f090a01ec6038ca71f0a11bc3df41c783fa01347848f070a620c247b64141854601fc78581510c0e017c0b0802905ba0dbc351804d028208bc63b8079038e3e1423f42dd8c0e032418b42a380020b5c609429b810200040268607019208f40e0863903ca0294310839507cd09fe000805f0b8618142e6818f030e02945fb84eb09ce09b627b848082a3017c06b80d91eaa1afa0a0c333081201ec3cb860700fe017c0b080f51e160134056863b0c7a18fc37b86f90dd6189c30c864b02820544101cbfb1f2604c20a8c60700fe017c0b080ff01ea3c2c02681c7001e00d416f8bdc8283181c03f805f02c203fc6308be71f0e313209fcfb31fb2318207cc151009a2f9c635803520310186000879d00be01343038061183226ec03f81611f5a00ac07c807904da15c46428ee307aa320c1ff8415083a05446438c8b072a064475e40f980c2033413a8c6280c3017c30480f900c23f3413b813f0282057c211808307a20f547788bd680c303e4000805f0c0e018410180831dc60f5460e802b02c1080e030830d01f200043ce805f0c0e080c03f8161027e0074015827504fe15c41c08c9884ff31a4115cf0b00021e742b8822e840700043ce805f009a18143038c1d1826307c0af805b00f61034040824f04ea08e41518cab18222f1406580a51846070c0fb80cf0536183c31c85811355018618680f90002017c02686050c0e0184275846904560ed404183d107aa0f5c016802b065a0cdc77b8c1b18263e0401c838f08220dec34d869d0d421bdc37c86c30d2e1864332835306a21bec000879d0a0e01347998c15038e3d74007820303ee0b8416e84491ef508ae07c860500be0184275846909ce0dbc18680010f3a170c2e6822b1e1604fc240827509ea09ec1ca86e30ae231aa13dc6050c0e227c188886284570dbc3518001009a304c60f853106660dec60886a1038607dc361866503c9018618680f90002017c0268605014a01841da808307aa00ac19683371dee306c6118f81071e104430783770fca1a7c375863f015a033c0a88f13178901862e1836f01f200043ce805f0c0a1734030822b1e1604fc2428275045e15c47c28ca7180e183c1e2422b8002017c3028c211826308c0af80f30c1e14c404082750fc6032a030c36f0d460004052830d01f21e7402f804d01b60184785813f04ea08bc13d8079015a18fc375869f04fe11bc79a406181b60dbc35180011826307c2988060827f181c09f415f80023ff207cc0f9045603240618fcd0282181c05e805f02bd0506000879d00be30840a08f9e8457000407c83e7019202f402f8607045610847858161005208f41b98ee30282326a210cc21082e30721f3c0c9017a00043ce805f0c0e106420e8c21194605842b88029047a31aa115c5c306de03e4064800100be18142e6822b0282308462c8cad0a623c2c3078c09090a0f162378b5484570004052830d019202f402f860704563c2c0b08029062f08f41b9422b87fe032405e80010f3a181c6098c1f1f3e01ec127823d18222f140e080cf196503e606480c3017a000402f8607045603e405283c504e6057c18b43c5800208ac07c80a5061a0f1207cc0c9018602f4000879d00be32ac20e80f90ae232621e2c0c9017a017c30383171e160584014823d06e63b8c62a83bf85be30121b9c0010f3a08bc2b88f44862f036c1ff80c9017a00043ce804d0c0e30747718f9f183e093c11c807b18222f1411f80ad006e0f747b8808c845708ac0d480c30c0e02f402f8161005203240f741a98c0e032405e805f02c200a411e8f0b00021e740d4841d062e0cc60c78c07063b15c45fe431784e600043ce8317046214c47cc431781b60ffc0308f4483533c2c2e1836f0c0e032405e805f02c200a411e827300560e5406d842307fe00043ce804d0b9a0294210848507a60f5c13d81a9063a01e4056863b0dee1ac4217842d0b0218145b684cf169109ee62e82df181506a613980db00021e7402681a9046201e4056863b0c7e1bdc37586b10d3e3e32118c531189906a613980db009a08bc03c81a8845f325c626422b81b60ffc000879d009a09cc1158fcd1e663e7c20e80a5184602b4307863b0c7e190437b86eb0db61ac434f86c11f1a13ba115c00104e60e5406d83ff0f3a1814609853104563e7c20e8c2303ba2902115c001009a093c6088bc503ee185a0eec001182614c41b7827301b6108c1ff804d0c0a02942108c230c1e1f940d4c0ad0c7618fc37b86eb0d621a7c781415f82c200a40f7413f80fe3c6c0b0801d01fe04fc06541518002017c06b80cf01b630d45ec8f251841050e2378130827f0394077817e82770dd47908626819b000402f86071832318c03f80cc81f3000402f8607183a319c066cf5702c102960c7819318163c2c6114061809a01ec3118aac8003000406d80d901ae050c07c806112ba04fc63e406181f2017c0a1800101b2033c06d80a50276016413b8141019a198464283db0ae201844c88217191a14ac5b340618286000407c80cd01b6017c09d827701b2033c052814100c1033602f81430002036406780db014a04ec13b814101f2033430382f9149a1e4c5eb84190292057a09dc0f900be050c00080d9019e036c05280cd0c0a04ec5e8807d1e2632142b88b730f96053c20b80cb02a2264414a8b6f0b12) (ReplayFast.packedGroup 6 0x3ac0a180cd819a03ac02b81330046005406582931df1050e07a80eb0c0e052c6428c51190619b429885710285052e07580570c0e0be40a58c57193214c4522879901960a54039414b85f203ac02b86050c0e04ec27384eb08ea140c07c857114b2328462a852b18bd04ee17c86050c0e15c4530860f1f8904e605b805f01ea04ec0558139083e105c23b84fd1efd04e607a80ab016e015c30281391d5a136476381bf1e6e3be410d82a7029605446288c87191a32842b8859b1721054630382f90ae22f9452f413b8276052e6018c848277017c07a813b1ea602dc303861f18a2320c2988571029e050e52c81451ed6251a0a0c2f90c3904ee09c836f082e04ec6428ca705f2183c52a413b8a0204ec64584b1050104ee2598269029230b4279857116b504e609c8c85194e0be43078c24827304e464582f90ae23f1209cc4b3029215c40a740f9843616a477f856881eb00043038bad17662edc17c8571149a3ad47a98f95176903367b58eca8157015c09c406180823b1202fcc4d05ae318a003cc6704620692001c04101d6015c7b5806f051a3dba000c00100be013430380610006306463989bb00fe3c2c0b08151005200ac07a8007190a3b8c1ea83d3190603241ff8415083a0f5c066823d0b16322c03c8191028602b2003c00100061e7400380a598a202867e6900c800f01ec000800313763064303807f00be058407f8beb1e36058c03081511f5a31cc7c386290df218cc0038191030a322c6168c951e4a2f441ee808a800f01840018c73000226ec60c860700fe017c0b080ff17d605447c386270dee192431d826300f603d40268605015a04c41ff840b08d213ac645400380c2000402f804d0c0a03e40418ee3000601647e6813f000e02840558187014a107427584e718620f4413f8469065a0cdc1eb8f0b08ea305c60e8c0f029613e41ba8c210d363ae40af40079dc6020c1da800100be01342e186050c12181c2e680071e9e30747d480d91e16058403c802b07aa0f4c1ff8415083a0f5c0568c9b0b5e1e9c242863b0b3e135430786f716ae1ac42658430800f3b8c041805f009a170c30385cd0276001c78d816102a200ac07a80ff07aa0f4c1ff8415083a0f5c2428141028602b403c807517fa31bc5e68f250f79050e026863b0c7e1bdc37586b10c96057c60481431959057e1ca85908283058c000879d0c0a31f45ff865d17d2318463c860f0b0a00d403c839504523eec4e68095179d001e000805f009a181460b8bf51e66036420880ad0c7618fc32186f70dd61b0c358869f0dba001c618832d066e306c1c7837508d211bc2758c228277000402f804d1e16305c79980d9082202b431d863f0c861bdc37586c30d621a7c36e8007186200ac196833718360e3c1f740078002104460b80d90c12105420e8c210b5e308c2ca84d4800703e477180610002017c02686050006028405580a5083a13ac618827f08d20cb419b8f0b08ea306c60b8c1d1826052c01c81fd0276019a001c0f91dc600040018c1d18aa3c2c1df400380c203e4041805f0c0e000c785816100560f540d4841514723022001c797076a00040268c1718263e0420880d903fa1e2c0a08c31066e306c1c780030c42001c0f24141800210441da8f811826105420e829b184207743e340f980021e740a08fcd02be3c2c19881411f9a057c303807f00be058407f80f5005600a403081511e1600043ce81c704e603e40268605040632646038bf118d200d403c81e7015a101c20985931946329c756832903c20c7c44441e780b2013431d863f0dee1bac313864b03cd080e0a08fcd02be181c03f805f02c203fc07a802b005201840a88f0b04e603e4026807b04061034056420380021e747e6831d00b2013431d863f0dee1bac313864b0ae2319c5f3803503cf018c09881f108d2079c064837e828303e4030800100be1814304830d02823c2c101818f030e02945ff8c0717ee3ab479285af18120fe45e1859f07ba22a2101c06101f20c340a08f0b1e8a0c3403080f9028208ac2068fb700f60544785804d015a18ec37b8627040609ec7f88be100c509ee03d804d015a18ec37b8675047e00043ce81fd050e160431c81c305be2fe2101cbff05be313a0a0c00100be305c60f8c1d182601ec2068141031e02947a98bf48283036402680ad0c761bdc31380d900023ffc60840f980c200043ce81411f9a057c78581510662057c303807f00be058407f827306de1a8c0268605040603e46348bf100f200d4056863b0dee189c03283950dc60f9c27340f98c0e01fc02f816101ea3c2c13980010f3a0134302807b063a02b431f86eb0c9603e414484ea81f309cc026807b015a18ec37b862700021e74303807f00be058407f84190ae203e2101c15f0c0e01fc02f816101ea3c2c1b786a300021e74026820300f602b431f86eb0c960c742b8804d028631ba101c04d18d2301c653807908de0f2a0e3cc770ae231820a0c36f00020a8c7858141014a09fc0d483e68283018418682a30c0e01fc02f81610052170c785815106de1a8c30285cd05ba050427584e7090213d413d83950dc6316403d8bc9045505061868061054601fc78581510c0e017c0b0802901ea0b741b786a3009a0b84056863f0dd6192c1018061061a0a8c78582e102a20dbc35181411fae3edc11f81c685c3)) (q (ReplayFast.packedGroup 6 0x31c42ce87a31e8d051e614817b028e2f320a5c6050966052a038c00302760ca409c8fcd00b206a417c814f081a3bf40018fcd02760ca40d482f90c12181c1fc80710f1e1e6c1dd878c80e3000c7e6813b065201c40f881a905f2062c09f8f33034215c45f24071800604ec19481391f9a06a417c814f00b201c20d4c6090b5e31846148c6b063e167c2588a8e834306840d28c2b01a62f1a0d2c0dd01a22f3a0d0c0ad0c761bdc31881a1185630f45e78167007a091404441a19f123c1a0a7c6090c0e010c0208f37008a2f041fd890112060eec47f41399f9a000409c8bb08277000c02c800104ee002c5d98215029e002c64280031f9a318c2b88001176603ac10a8c2d00b23c7409d414f83d2005c757400b801600045db814f0005002e001814f001503e602c80f903d1053e10a814984ee050602c81ec80173f34000860702822eba001c00318260b5c60c4003800600040058bb3190a053c0d08199029106860008bb30b76173c64584b31e9230fc1678beb059621420a8c0451d51053e0058c51000631cc131805100ee1814616818301ba3ef4056863b0dee195433a814f064207ec14585990b3e321c75b84ed0355053e616818300ee31cc06e8c5100a2098c7de80ad0c761bdc33a8329190a322c259814f187e070c190863905161604546414f83e630fa0a4c32501d201547b481ba825f181c17c812e81c300043038baf17720be42b889dc8017002c60140cd80022ebc75a81491779003e007804101c20332005c0030962002a0a5c60f1525051e0b384b11211050e04086090c0e097411c41398002181c5d78ba90ae20be462940cd80023b0c5db400f98d231dc304860708d5001e2008f908007000430380030172031405980c70302001c60c8c1f174e304c03d805104de3ff41278239047a10346088bc5047e005c01e800f011a03540688c211d9a303a007c001174e0f5c1ee8c211d5e0a7422040078006060406280b90002181c03b8007001e2ecc62880511f4a0c347de813918c6191411e8c3f005a03346468eab0a5a07e464380d50c7104e6007800318a23214003857102723efa09dcc87190a18245e883f902f60f740b38922827331440008bb306de02cc0cb819f03a6069410d8c8d0a5a2d9a07cc01700dd003e60186070006031405c800f047a00b400380c7017e0e02007c003001e06640a380f8825f15c47ea40f98c0e08bc17c8571143e0c9c517400f828e001c1b780030302031405c8607001e093c11c823d047e00b407c8eab00bd03e603b81a9019a052a007c151045d001e0018007190a003c0a140f585b63142007cc51190614c409781971fda30b4259814f0ae2318c322824f02ce05ec49c40078006001c62b8fe11f0a18140cb819f194e183c6128b6d05f205146348949049e05ea003c13900060c343518f5f00ee060405980c5017e02e43038147000e066407a8227049e08e411e823f038203e462a8bfb184e298c61c833301f6059c01e80d1001e079c04440f980020b7c5d28c0517ee2fe45e180f90a62034460681f90c7103d6303805f01f203d462a8c4d18be0be42b88fda800f051c00180b3018a02fc05c8607027606840038239040608f20a3c003032e0c9c25880088273000c09c8c571f0a3f846518605032e067c6198501194e13cc3078b828273000c3038139028e06640ee8085049e03d40a08a6281eb0b7c07a82f917f90776302860907f205ec1348c591796309c1ee86b302ce0c444944147827204ec003824f05b2078209cc003061a1a8c7af8077032e067c09d8007064e00242598c49195a30dc127813917b5001e0038c6e82730f7406a803d1ee5000e0018c131832077416f8bf48007181c001808104ea08f400f80010c1204e45d980eb019608c41b78cab045603340e983db0b5632342cd81468463000c11381390c8a30fc01e8c5100a23ef46428077061a181c0408275047a070464183330a62077460080fb0312003c30c86f90c7a1a740568f5b01aa034464a8c8a827301dc3038003010209d411e801f047208fc12786050c12062c09c836f195608ac11881dd019a16ac0a58ca918ae328c3d3859b0a5a183c5cb414b8c1216ac0f0814b05be051c62c859b18bd0336075801f002e0332118c00103522eda115c0f3082e032a0d4c001081a2eb402881a88273181c001808104ea08f400f81dd046208ac7a2824f027209a630483f90c0a0b7c6048bc3180a0f74359853106222c62118c1dd1e8a181c001808104ea08f400f824f047208fc03b818b046203ac0ee8203802e052c10142318d463d7c0008bb703520684115c0f30832032a0eec6070006020413a81dd047906860008605175a2ed475a81a11779080e793800883fb003c0f3c61b0c69078630483f90c0a181c5188c0917860f7451f8311161d0776014801f026506a60008bad17722eac5d0826f007a0f7406a808d9fa20232001c00302be050a0d2c00117660dbc02d81d300de010c0208f37178224ea0afc2d702710546278814b896628c416f8c5c82873efc628413985b22fea07ac60705be301418e8f94819b086c037405f80022eb416f8ba48007017c7fe80f5027203ac066805f1ffa04e40a18f5306de03d407580570296321461681d30d2215c40658f6b000624ec0b38bd082973d4c1b78ffd0c3e2aa43d3414381ea) (ReplayFast.packedGroup 6 0x1bdc7ef43518dee1b62198c6f70d510c7634a8684862f1a5433943138d2a199a186c6c50d750c1636286a686071b9436a43018dca1b32144c6ff05110b8637f86d285bb1a4c35b42d38d261a62168c6c30dad0b3e36d868885471b6c32d429b8dd216da144c6e70b6d028606b804d01410a0602c8ede84ff17cc2ff427b81021112137c05b1d4d09a60788ebe813f01f404f409b80fa026a131c5db0a45093e04183ce847b020c1e941ef80b207ba0f5c05903d507a602c81e88477020411e4237810208da11cc081047108c6040823a845f1814309422d8c0e0c0a101c6050c2907e62ee84608267015c099407380aa01ca04cc07d0131025e03e8096813b01f404e413780ae04da09ac057026907b62ed852083cf176c29441e18bb614920eec5db0a4d074e2ee8466838f177423141a98bba117a0d2c5dd08c9068e2ef82d08343177c16941878bb217f20b0c5d90c01057e303830482bb181c180415b80fe056a0acc07f02b1053e02d83828297016c1c24147876a000a038c08100e1050e2ef8ed4827f0cf4768413d808a3b1209dc0591d3100060008bba827300045db412f80022ec207ac001175d03860008baa81a700045d040cd80022eca056c001177d029e334822c814b15e430540a19f96018a046c19700ae3c5a037c057032e04ca036c57d04ad01867a1866a80bf066427b81bc801f016c1c3400b833213aa004c2d705b23712003c6930d5d000e0018f0b028e000c09e879d000e02840018007027a03d44dd4007800e000c0ca8f1b02e23c9409e8f0b0f3a002c1928009077a0eec0078fcd027e0b643048fcd04b201ec302860717fe2f745e18bfd063600ec069824300da26f44d983130119003e0018f0b02bd001e001813d0f3a001c7e080a4800f003c0f88003001604f43ce832500120ef40038fcd027e0b6403d8f0b17ee2ffc030831f00d9001e001800b000e003e001800f0006017c02a80a7016601ba053c00300be015403f86071e36058407f8efb02fd003e785800117660b645d2400786523c2c007800700f607c409e86770f2e00241de83bb00c2033406280b301c2063c3cb8f0b001e04bc05380dd063e02b4784863b047e1bdc7b7865502c6069a097c1a5028604bc18f8f891e1104be5e78c3d18c2091401e808c819b3c2c007879700c20334070c2df184d033678d8163031e1e5c785800f014e037418f8f1e814f3f5c62740619e162fdc5ff8bf9030e037418f8f09047e09047db8bfc800f01ec0f8813d0cee3c2c0008bb317622e940038265009e063c1948f411752018418f8fb7047e3c241de80a6800f01ec0ca8f1b02e2058c7928f0b000218145d88ba51f422e845d18265009e063c01d80cd011218cc37c863d000e02b45dc840b1d5a2ef2066c001047e090c7db8bae80db3f3418e87a080c301ec785800117623d045d28ba9009e063c18f8061174603dc036819d177a102c056863b0c7e1bdc37586550c9606ac09884cb001101b60008f0b174a013c03d86051e36058c0d386590cb61bac36d864b0c8204c4056846907fe102c2758bbc80c300045d78bb10c123eac07f8ba104b23bdc12189b9033a12b45de400b800604f4005806d107e0854030406d80160164001807f0c0e01b40ca816100523b7a036c00b1f9a0164001813d0c120c9c0ae879d1dbe096c030801701ca01ba030c00b1f9a0182005c003001604f43ce819500fe181c0b0802900e2018400a801d01de01b2038c6070df501860008bb70ae22eba005c0031e16003c09e879d0002002c4dd8bb3190a3144616818500f601840f8821b187e32340e1900d044e1914068830d1f7a14b431c4061800201845d9400b8006002c075805f1d85018602f80eb00d5017e021807f0c0e2a72007c04f00a22fea005cf0b00bd000e0018fcd1ffa000c7e6800f00163214631806100e215c409c40718016000c007806118e63f346318c850c1215c461f8257048208144a64061800201045d9400b801e068c0018fcd0b76170c30286090016018417c80cd00e208642fe832504ae04bc0708ead0b6604ec303831b10c104ee3038c7f038e25742cd8a5e825f181c63b813b188903862e785bb059e0be409780e10c0e312409dc31b048226ca097cc7d01c312cc09d40cd80c2003c001805900e20334070812f028f3fac60340e19d963cdc77c40cd80160c92038c00b001e000c7e6800117622edc3028609019a3ab42d780e080c3000c7e6800b027e062c0078f33000218245d78c6118d201c40f8832504ae0c6c0308bcd1f12034c4da89b90eda0ef47844071801e00040018fcd175e03a402c8f1d00063f340058c61001e0c6c1928c690c0a18245e6814b18de3ab42d78c6b07f2167c1ee8a728083085413b805900e2010209dc6071452294417889de80e3005c0f44041842a03bc79d400f80063f3402c80010c1204ec0078bb3190a31cc631857100e203b409c806f0086010479b82571f122f0447e41399f9a318c63980011766182410c85ad191a30fc12b859d0482276a038c00f190a000c7e68c63027615c46168c73065218242d78c870b3e0c84553400f82760ca40018fcd000201c45db800f186501c6001813b065204e4038814705f2053c076805900d9051e076818b06523f3409f8f3300b218246308c29081a037418f8147008201bc0f882190b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab61cc839507363a4a0a3c5770c1504e60618055004230c40a381388d5735041ef8cc28d531aa41d583ad1d151aa674183af1d0d1a9e1c68d308d47030405885a50ade15ec15743bf80ee0efa34fc5050a2904560b681148d3b15f404a83fc86e7076428e411581160dcc08a469b9ba60b6c717469985d21c2234ac5f1030d1a4e02d8693072a0e846d4469380b60154666838919951a4616d8cda8d1f17cc0c346898e5610ac39c46878e5612d439346858e661c641b887228d071c2417487128cef15ec27cc4f91dc119ce2bc84d28cdf049c0d0466d8e120b94387420580b2081410682091c01081602c80551a020814677466b843601ca334c1c304e309c40284667835204aa332ced31dad198e06380b7037d07360e681e88cc30c6c107828a8cb7040400b82bf024919562ef8ea08c9f05ec0bf80ff1de9192e382871f02261c3a323c1e9004a032a321c6070c1518c61a6861f8a0e14522f0c5e10bf11856160811b0345003e04386150c96003c3b1861f0be216243b5461f8c2a061c00780870bb20964318861f07a61d8230fc5110ad10f4e2bd860a801f1cdc04384c903c6021c30a8647010e02f405d83d30c861854325802503d2186c01385f30be2003c32785fb0caa160430f46559b823894714858108da1f02327c08100fe38846f582f91c59191e12c86468c97132412c87df0fd2163c3f885f10c8f15a40c34615810e096430a873f05da1d8c2c087648c87021c12c86430ece1f7c2a487ae8c87190c3b185410eb5190e2ac85430f5918563f782ed0ecd132603e80810af6096a043c08707a70f4c3ca86210e8e12ec3c943d3896a1e4a043c4c90c42190c04386151dde0f4c3b946158e8a128c262876e87a717c43b8858f0ee9021e31087070c9e1924310861b017a02e403f8729028a021c77785f109d619541e982290f8213443f643d3810201fc6f382d71bd9021e03f807d0c96021c01180130946049c30a84fb0e3a020c03e802700260f4c1fb46438992191c3e8862109761d4a264c64709921f5c25a87d08993132432d86430f7612dc3e146438992190c32dc27f0e49195e2d283248993196c26486570cbb17c4101465b88d202f405c865b0be2138c101465b88d2193c30d80bd017213a432c83110e8519666e782db1c55195e32b87c3099e1f5232bc4cb09a21f6232acdb905b637a2327c0bb004a07ba326c2af0655192625084f08c8f191c324870709761ca2325cd6d05b635d2324c6210e59191e26086430e0e01f403f817d0242191617387108c8712f43904641854e16ca31fc5d31dc118d62ba86348c7b131c25d87b28c570c04341425980fa020415082588c4301f403f862a89af127426b461580fa01fc31086148c7709141208d848c7335fc1218e0c8c6b020c03e843907f118ce28385168c63020c001462b836e05ea310c62105be365c6da816d1ad9188e01980628c4301f403f8de31b3605b46ba42598aee096230fc3110fd918762a8854b0ecd185603e807f02cb059430a461b804602e4099416582ca36840b58d7c8c2b18546f2461988860fe230bc07d00fe05ea30acd9d02da35e20b2c16502ce3572309c279039207a2307c5730c151806024809a83a3261c4bb834b12d9073e0e781d10bad17fe27b84e88bfb03bc0cc80ca8b7716ec68e81ff1c4516ee10781fb041a343a2dbc54f0a962bb22d1c53f0a8a14e4573459b8dfa1bb228dc5070a3516561d583a11bad02267da80888217042c77a45938ae23382130c26105060184794458d882214ac1bb40f9819202dc07c447388e6162e20f814a8b0b09dc10a82ae844f089c0ae452d812a05fa294c5050a2d04b617086c6825304b400a81288a4f06a4292c5c71ddd0db62be836586ca00641b6452381ce026a290c04907d60cdc1b344f98ba60772278c5f31ddd13be15e830689cf0af40d144db86ba069226bc44d03f113561ae81dc89a7177c30544b1836e0c9a256c50d005d02962ed80a488ff047c0d244798a1a142c01741b58a0206be0da81af019511d609081a288cf04840d043db85320c92004c46700120b6c713418f834e0f6c044418b876e3e3c61841898316062423a418b831636dc0c88dee8317063c0c581931b7111d60c6818b1b9d11ae2358e55074a3942235c38f0732394a233c0091b9901be082806e88cb15f41fd44638bea08ba0acc0ff032a05c40ac44618b72182a22fcf2f02ee011c1298ef30801112607583bc888b11340d4443f8b4a182a217c19f026510b60098ec2884307c4035440b8b4e182a200c127025a040477043ef81d63b0a1f3c5750c150f6e7c1865687ab0054761437386e618d217dc2b905f50f4e1b5857907f10f462d1860a879f00b41b443cb8bb2182a1b7c36f0d1d0cee19a800e83070cbc1bb40a18306059401a80a0814f01e412081c5014d0ce619d83390bad0f162fa84db04050f0e078843e87833d841bb40a784c2029a1dfc0d11ee50ef60218ec2877701e479f43b580ea3eea1cbc535072d08ae02d822a870f01d4617438587563b62033c04d00cd018e026806280d301340344065809a01920a6c07702990dde0298376811301d4044437b80f60f0a1bcc05306f50796029837880a301440f24131809e04c21c1c07b0781022e03a808a87031bcc35e437f8de61b2a1bac6eb0d0d0dce375864686df) (q (ReplayFast.packedGroup 6 0x18cc238851a940329cc42984751dc229cc5004a8f86ae0692539c4b514e529ee1738a7a94e729cc53d8a7f85ce21424b3c96710b929ee25a894711a911c61c6847094e711d4525496585d62592537c22d02e2068a531c57507f929865be84bd1669297e17589e785ce279a52dc90b142929665ba8901161929561758876929b0bac45d4947929a251c46e4a53919a12dc4584947929a251c4a686070fae3bb439047bf8f7e2cc24fcc2890d8e18ca390c72113f22e22525c4b5097a22ba4a6c4b514962532528c4b51071292e52586070fae12d446984b50b062342527c4cd099e2d32525ceed1495293626684cf117d292e25a88d6930f0b8c4c34489897a12220eac1d51025266623f835713312916074817e94872d944e88b6f0a3a0dfc1134a4185c627da19cc33906d128ee50c89fe947315fc3054a0d941a2232514ca29112528d605b84e88213042409b4a31883a0eda517c415076d28a624588c0941b123c4564a01940212dc506498f85ca263a4c2c2e51309287e024817c94330b8c53d4a0f896a12f459549f98b022e0a4f6c9ed097a12fc58049ed965e130c58a424f883a093a3e0c7c113d927ce00b802d06cd27b64f684bf096a2be24f6cafb09722c8237bc4970932224a048c57901221bda4f0c08d1d61277e356889c85e70bc41798816892b238444e84951175276e177882c8dcb259c3724671817219c24b1c2f105e6258a30cc07d010602bc05e8618891312d4593415782ae122424888ba82af27844ef89da818303040ab49e1963a2cbc2498ac293bf123424c8acc93bb01fc11649db95c2122c5a949cd857a11d24dec4b513dd03060608236937715544f947bd8f7a27b24dcc4a90351057e116815f010226624dac07f0102057a4d9c95903f11246248849b111d185e05780b9037e185a0abc999005e055c11649ab9126124c460499985860b14017499380fe01f40be498785ca205a4c0c22d12db1724117496785c6259a3b2cee3076e1d94242496785ce221a4b0c17902fa038c0df47678ece0fea4aec2e310f925662e3822e928f251c466460f8bb6183a4a7c1710459253625f88a4929315cc1e549478972229a4a2c44d093e06a2338c0c51dd1089e33882271d2d1f563ea84bd096a2c923eac7d5165924d6708846f1b7924b619b823c92570b8c54649278b1e2c1a2dac5b50599247e023891d81ca025a485c2e3152124264848b5f09762512484c4b5098224fa483ca19096a283a482cea50bf1240e48484b5121524062ba864291ff15840f348fd8a1a098a41fc347022206923ffc7ff124e12fc4a247ff898e130458a47f18ae60d0e1a1823c8fdf1fbc25a84bb12591fbe59084c112551fa625c8a6e8fcb12e458047e3965212d459747df93fe12e44fb47d9896e2dc23ebc57507951f4e26287d2869f0d3c1a68abc8fab12dc25e8b5a8fa712dc25e89348fa3163c5b547cd896e130c58747cb896e21423e4c4b7098627e23e3c4bd096e2d7a3e2c4c316191f0625b84c3097a2c123dfc4b7097a2d823dec2f512b11eee07180968f5f130c49142d185a21a82256c1e704c60d8425647ad854e0c923d3c4bd170d1e8e21c85aa8c63153c31847a185c629fa3cec5650d291e6e2e481868f2f15940c347958bb2190a3c9c2b705990d0e1a1833703b91e463c88793123a12fc49647938982131c57d4791898612f4262891e8f1f0b8c541474785ce1d1a315c62b05991e3617989668ee30bc43b8478b853a095a3bbc2ef13011dd617989608ee710542d7477185de26623b7c55b0a8a266a3b6c0831d3a06a40fc8337023200ba3b3cc31082a0ff223fc35f08fd198633082e305ce1e923b2c0c702651d8e015801902551d6e17a894e8ea70bc417989688e8f0bac4f247458b86182a078c0f108851c9659f8589166d1c862c1858f16fd1c762c1858f16710e5e089880e870b0e5c1c246ff89a219621b7c0df06dd1bf62c08b3c8df71b1457946f9890e3bba37bc36107f91bce2a686308dd70a8419246e9839209e411d4489892a125c2448ad08dcf1254244888e8dcb2174365c2eb108d19863bb82eb0f0d18ee13286608c7318ec31c46bf81da0ef2358c4230d951a9e1cd86a68d5f1abc35845b78a7216da2ffc1990bfd0eee13583ba876b00cc1da40d184ee1afa01dc03b01a116160cb81348a6f03ac2c245298a6e14a22f4c30f0bd10e1e06783868dc7031c0cecc31000504360ce810c8497076412546dd84fa0c9236dc53d03aa14a236cc2bd04591b5e36984b70dab130c45246d3915e12ec3ff46cd8a9a15042aa8b8c8d970e5435b46c58b12160c57545438a8614fc2ab89728a8725d42a18aee8d53227429f8896872f1aa41cb46ad90e60bc442443858d5235241c28d4c8d531ab435445a3869e0d344b5418f8a6e15342a58aee82cf2ba42d18ae4811300cc04440a9866a09ba051c0a90146059c122803d031d09ee0e4827a8113033c0448062821b043477a46c381d201ca360c0d700c51afe10b81408d7b0ab42bb82b2828f03bc156814705651aee02480968cd70114761427181d619aa0fec53104e1064619981fc8263064423781308d6f1adc1d083a71d0d1ade73783ad1ce903460b680d10115045601d80d102291ace2e881a48d4f0e4c35346b18d6239c41d78e748d630e941d38e8a8d5f0e3c1cd83991d01) (ReplayFast.packedGroup 6 0x54e25e8498821f054c0bc8197021d1fa61848a648fcb000426947bf818a032476b8f628f7b0e3469d42f585e20bd44ab858f12a91dc618787708f4b0cd43c747a192be0c244b44491892226aa3c4c4bd0eb7258c3ad89e48ea7283c3df46018c7e098a1f5c7890ea60cdc1f58601016e30c23c7c2bf058200ba217c35b085d0c3618684948f1b0c3c188895a892f223424b88928f1302544968752885f04842174481890225823b8c31114651d4e2b985db08fd10be30a81a3057e00ba180c42f060111fe001860a85df11fc3a989ad05de2aba24cc49915051c0e04a83f88df3222447b82f110bd1b9e2f185f88dab0c2443846b9949a233426888c08ce31b9c50645ef91ae17a626588ca8bcf21744ed88868b770bd44094525910e146e174882c8a0f0c44512449993160bbc5034103820612362dd8211041e08046804103930e204a080c1010206175a240c19902f111fe3de8a2088f70c4432c445781fe05ea217c7710f1a2a62180ca1b12a60bd44f442c5917a227c24588ca803f0c0400f4173896e20e200fc0c1090e11c400f85750872240428184fd0b8208b40b983f903160f24767401f803e0b144e681ae861b20d424c8832858b007c06082c5061a22dc24c8898861b141c24c86ca858b06bc15e847508e20f14161c2c3096e223424988ac85870b0c24c848d15950b0e58d84931581007e18689670182121c23886070796007c37c85c70b9207e40d4894f0fd1007e00f82c301820b144e284b713a10b1623886490f1e19c2161c4710c0e0f2c00f80c1090e10bc32482c308e2181c1e586490d710b0e2ea82c3058a11fc0d4835707da3b4c27e845709d510be2388649003e0c34060842f08f612dc2f7848b117d11ee25b89ef0916282a217c7a114761b5450285831411007e00f84811085007e18680c10902121c2f3801f0baa0ad40fc81a90bd204441a387030fd6146c3c4430d8a4a030421787a511e2149406089cd085e1e94186442f890e10bc238847b086a0af411684ff02aa13aa3c7c837091620ca365c89b0b06227a292c9cd0702120606084871d8111ee2388503085f0af453743399baa33741ca8dd2846b0b9441640c186020302113c481085e11ea0d7c2e70d95030606085f70f1e1b92060c78f046a06bc2e480c0835f1e3c30382270bba1f942388901035e135c08f8235089a06a44b385f3067106be11385dd0fca24043ef81af046a1f941138525129e11c427f850308ae10dc27547e58fca23c40d787e511ea160c47b47e5846a1f642388607079615fc11a8227045a1f9426b894502e21fa61f685028fcb11c41138607079608d42bf81af0d7308b435c815509d610d428181710a4b14940fc47df91aa12e44554235844e11c4251878f12cd06be3c78eed12cd03067778966803f11c44ee894702ba007c11a822f0b8e06a423f83570181007e00f81ae8d731ae40b884fe8fb3172477741af887613f428184dd035d1f3619a814e8f1f273411347478a762e5235cc1d307da13f200fc01f046d089e18087470d720af43c782268e8f089c35c82bd0e8d1e3e25b8a5e8d73089c17582271dc21ae425b89e68d730b9c4f24671938e160c4e445079172160c45e4227844e141c18082bd0bcf179c3c784b71215179e50a84b7140d141e23886490a0e11c430383cb0afe0af47768671036e05a42f346718a0e1f3435c82bd096e19c235cca19057a1ae23e6c507057a1f263e487de8a0f11c432484710962141c15e87a10fb20af43e647d9896e24aa3e6c4b714211e863d08a028a0f11c425885c112020af415a87cd096e141c379c2e310f517be1718a688a0f141c5058a1313de111c2f78f150de51f362e08901057a1f323e8c44b05111f363e689b705c626ba3e6ca3b109a1b561718a7914ce2a04225854d0f99089e11387a511761f6436a88bb096e1f445bc430d917612dc1868b788f4b192423846d5878a11c22f4c7a50f0d089e11386d48bcf17a425b85e713120b9450145e78bce260c17289fc8bcf112c3f485e7097227044fb89770fca2ac23f4c9c9159228244c685530f9b17bc4a645e98f9a17a44c882e5142117a62f4898f141517a62f485e7088e130c3e489c312f22ad43f2c55312991f364c289fe8d731fa425c8a408ce328ec26187c905c629c22f4c7cd1655089e3f282270701115e0aa8670870323541bfc4b711750c362c18b74844f089c180c4b108e1089e11384b7116e12dc30387d7117a160c54089c7163e179c268844b158e17a41c081d91dc22812113c6070fae089c5a589d1151a2c945b7844715b20d342a6830d0222115c35c830106e63b84508430d93a2290c0ec81a31421089e11385830c0e1f5c46942278c0e1f5c5a78b7313a62cac5498b77088e2b741a686f30d9e0dfc18684570222089c0ec81a3142d253628381d9056e27e2450c0b709d51f964a686d48f8b1f1425b87e48f8b1f1459446d58daa12dc25c88a08dab1b54457494d88e23bb42588999096e2534541499987ae2dc411785b914b216045b545299e2a14a24a3c15504591e9617187a4887710ec21a80ca8e0717544cc4471928e1c0c23882bd10a5251e17389470e06238228dc1d90c56146a381ca7b0e051d9651887648e0711c415e84b510a11c0625a88d488e311c41738a0088e329cc4a388e087031c0438186c90702))) (q (q (ReplayFast.packedGroup 6 0x114e00c8ed6885b10b4704821119dd10b6104820b1a1d0fee2dd8658872f0e5c42f42df948e0c24542424594920c2454341bf872a0e2469b405d898a131c57e4027854e0892012c1211325006e00d824500ba1f3c2aa87a88037006c12283fb0859006e0d08245037e01f403f84bb003605ec3a8401b89760fec0df805d003601f40138023002600942aa82df0ef604843a443438af20d0a122c1bf07f6006c03e8027002600942ab8453048a1d3425c84b50c35114e3bf8453096a18d43c0461b8e9618d43a74557898212ec31e86350f850fee02e82c70c890d0e1ae83fa837f06fc02e873b0aaa1c6a154c2a90f6a12d43d942a9897212fc3e141bf837e0174154834288a71dfc25c877c8553186c229805d0a6a155c05780130551186e229805d054e155e38585510e61114e05e80270bb615cc0ce434388a61c5a0dfc557017202bc0df81bb1326048430d86350685186e02e861b0e62152c39d461b817202bc2ab81bb132604842ef8343017a009c2bc819d833a182a1a1c3430f7212e43d8455789de0174043808104b2132430d87610aae1f6a30dc61d00b90b7e09382450255017602e80270046004c0128664810313bc456405d817600940f7808105be017429a8220885b1e143c185410ef50c1e29a839b0d6d020616f861b085a020403f85350d2a061c2e485f3060e084405c80bd09d6008c09a80bb003602bc32387570ed61d543af875d06121bfa30dc2df04221da2297c5790c3110b64da800e85bf0b7c057842c8a2735542898d5e85bf1fe429a82df0c3614bc0c387e08c3702ec01281ef0106342404088f50a561f722c9c59319b10b7e16f85f10a561f8216fc5c9017600940f7808100fe0c1c16f87dd0fda1e7c29783111a050b7e30d80bb004a07bc04082df116e23d429787e706221e6247ac57119fd22de2b88d1085bf02ec01281ef0106348c67082df1a1122b61ed808689df020403f84ee8ff302ec01281ef1a0e0b5c69044ad8af212b20f6c57903d91fc62bb83ca8d670d7435984a08c3f241430f47ef92061fae26084bb15111fa67d7817e870f3ed41c347d38986223235cc1b709fd145678a85148d2f3c8434b45ef83de08722d6c6b90bde238a17fc2b904520bfa0a4c1490b591efe0ca83b88f7b0d04618479b99ee0e6470a43cf802e0f3a027c04d009e014c66f478989ae12743bbc04b03511dd63fc82eb10191dce55283111459156620b814a86970d2c28a45438aca180a103c2070a8615644ce853f1335156629c854b1345150e2a385510aae2e2a103c20712ea267c2a689a8840f081c57b8553171d081e2ac8542830b00dc1034065830a0192103c20700c51d6e05980c708811d1603c80771aed09860e2824104c11c4631583728df315c470f41a785b6069a371c04302550f56055813701660f522f3c5730bcd1abe7d7821c8cfb03f409b46618f363b82321c5730c0118ee3a281868bcf0a9c2b085ac8bc304ec10f459181be16422e8c08104f2032a0fec411038607f20d3c2d91c49019606b81a71f3a01922dec38f1cf916ee16c82d71b8d04b609685328b370d3449a45858aee0a842d645218af61acc0ee41618be60582232c09508c913563e987ee894315e426a449981fa16121f5c6070dc50f061f68ef2853f09944f5867d0c7507f629883c103f90a3e14f828f01950f8e0258ee5024d0586250816086c30b040d142918b361782069c57301a61584300857301a615841f587a301a60fac1b085730ac223f41f1829106ba10bc0f685d1034a04641fd8661005d0fee03e808307f50a462b9829111fe034a23fc6af1a661ef46a6429181a60fac1f183610ae6158447e835908fe17142e884ab0522055c270814f13be1be435c8e951d1212641c981511d210aa6761822485231efc0f782910552087a24cce951d120e6c6a5447f8ae6034c2b0826286c315cc1b088fe87c715842b985db054e16f430585b303da0f8c00143eb8bb615cc1f5445385e21c42217c50b06b607b21fec1b702d10fae3f8847e868712dc26187b285233b0c11040e1836e05fa069c3eb0ae6038406981431dc20afc148430d86c610ba180c1951de90bd6025812a85e71fa455742ef88a60d120fbce1d1a9a07dc720429184b60974148823a81c3038423380d381a6179c3f582f30b75038629080e0855b0bb440b415382e21b62070c0d307d6054c156857308720fe41fe835901c230c2156c0d3055a12641868300855b0bbc3ad82f509860ab2186c4c30eee27ea180c4c314e90ab63ba89e282a7034c180815301a61e24180424582fe05ec08b8244849308a412440e181c21dca123c35b089e0692122c07f005d090e04188b6836706cc7218d87048a383a0d9c1b30482091c6c141b39b02090c705412f883213a2070c0c901c103d60628fc681c302dc15640d38962034c2ed85730c16172c26a83430005034e1f585730bb622b4321860b0b96077446b81b3095601cc00080d301c20c341238245025e03d414b823891af04e40bd817f00fe1b8c07f804b000622de19b802e915b0a8412e45218ae6176c30584db8b9e3b821f5c3eb0a42176c2b9860b0b9a0c9c001817709b61fc2290c5730bb6182c2e581dd0a42000a371c02d00521b8c77a48ab824206942ea81a2914302cc45043eb87d615cc27c82ef0bce0bd43f5c2f3108d) (ReplayFast.packedGroup 6 0x99c2088f2a892f13342658ad288db39342b88e7688670b6c6e8442d898e130c48844219572131c48b41139016044c42d40f5832e0c9c07a441d81e6110a14fc49111390a6e14f829a869714ec282834a8837158c0c3440f861e28f2202c0cf0c45100e45d880d022621721efc4bf098e250a1e9c4390b65045607b81148777085c37482548707187431a43818b9217042e785d500c10de6215842716090dde1728272837f0e4c0df436f8c0e235a00fc511003d030628880c0841b05dc106415b82e2056a03ac0750e890d462268788867f158c33042c385860e02190c2eb0a3508d61738234863f153c3b7431b866a0cfc0d242ff95962b742678ad48333297c52d41818302125c1cc8391071634c20c0c18103320e941ce8d38833339bc1d58d2c8303060473841858332061217cc4a303f10b762be8ef285a3066c1b44285850a06a2166c5dd07cd06060c08e82854704ec0ae429f853e2e542c78b9a853f160c2c48b9285372e645cf858117390a2e03a804d1e950a1e3388a2911610a1627e89e109fd0a0e28f856884f71f6477042798946180a105c1d90d921a042da851683e707cc105427385d2211a135c5050bd60a6a132c05b0f49090669883dd1a5d074612081d112f909861748872849f00cc01e803f19e5092e00b8029024d07460e88241069225c2120c5a303a1038e40388b50226215a04ec0e3013908a6184831114d9086e0bd804702f1085623c80f882b703fc0ad420d81c6011c04c41f3840210b2033c0670d9a07cc2a78545171507ce36681f3171d082e21681ff03ea33f20fec5b90b863a820f9c5110d9a1d1a0f2c47903c107260f085d3034507161af81a4835715f412e419f898a244a0cdc02b003204920c9c4cb16ad063e5ae8a4f16ed061676d84e88307176c1e94181892e0e8469d415b832a056a0b5c5770afa11020b3c3470c3d053615c81d905fe08a4125816b059904161608117034503e62bd81dc80f712a40fc40798246068a035c7c70fc501a62be8702800f16ec187831110c1001620280d507ba12cc0a686530ca2001c31b8383000a022a033c1670b6e063c57b4053816a07ba028c0eb00e5003600680f88083100c1c48182801b00340208132801b357410d8067001a356c13b81fc801b01446ab800d196a08340828d5100ce357413c8d5905f20c6c029400d820a354403380511aae357413c8d5905f202d400a84211aba00346a9831f00a7014c1308d5480cf357403382d71aad019e01481ee808301040fe4061839e08ea020c079030201046ad8215196a01ec02680691aba35a47cd80671aa6035c0358d4f0336354403b806108263d9a037c0c70166110a033c19704350106020805381ba03646a9800d19690106020831b1ab9010603c8181008219e433d8f9b054601a465a800d0432354c6b581ab00a6019c6b0405389da00346a9827d0302031c0598d5d064601bc6b484f300a635942cc844280df067c10d405380a6103c38a829e80cf031c062806703dd01060208d5d04ca0a0c11f80c500de3552034c07900d235ac10b81851ab501a60208d55006e01a20c2c0d9030901a6031806901b60e9c1cd8d651abe13946b0407980f2064c65a4079838a03e40cb8d5301ae01340cf8d691aba01040c080631f36184c6ac841300f1071601b8d54808301040f88193816601ca020c041196901ee0cf80f880df09046ac81c9046d01861398d5c808308246aa400d827a07f436180411ac201840068d6b042a356c6af832f03c901060208061801a35ac1058d54808307f403080411ab501860068d6b01f204f46ae859d00de0c6c030406f9ad61674132827d1abe0ffc20f8417083635a46b285b11ac60fdc1ef8193073e01ec3db81f280c307f46aa8d5d04ca065c07480550ba235640378241038a354414280610775086e16c8d4e81f3353c035c2d91ab90036035800d1ac101ae07480511aae086407c801900d5083e00c8ec283cb16740f241f38b3e0dba07cc0f91dad01e603c826b1ecd06160c28d5480cf00b476b400d80ce00346ad406784361b0a006c0e90cd6357c0068d5500ce355c10c807280cf07cc1bc85310d423c44334400d81d211a40068d4f00ce19ac1978d5e801b11bc1078d6904e210646ad800d1ac9019e0748197026a0054754806b1aca019c10d8d5a841f11a4236846f1ace35a427b8ec883fb01446ab400d827a357c197800d1ad61b0c033c1fd00ce32d20f2c52b1abe144c1c6858d05a2157206fc41d0f79014616b8d5c801b083c29583930b3e037c201800d06ee3d94028400d8b3e037c1c98403001a014635a828a801b00342cf826701be0794143823f0a563e8c0288d571aaa090413d8d5883cb14ac1c982670b3e037c20186790cea19fc7b2835105ba16340f285970b2210cc1968333099e0f5c6b1824f1ad1019e06f81f1072a167c2018d55006e019c31782dd0517164425f843283fb099c2cf81f101be08646ab8d550a6207f433483891f46357c33c813d05160c846a943798a620cbc208837884db09b42424497892e34cc1ca8e78892f0e241c78d44892b125424b86f7093622c2322c5770f1518f63b9830914b918d654f830914ad187618783111455186e18787728b771b544444557844a0502179c77105e50e5e1cb88bc87bf155c6d983df1ac9155e1f083d91ac5)) (q (ReplayFast.packedGroup 6 0x4ae24e84448217135c24e828481fb10e4281406780ce069c02a40b185fe13342688acc80cf2274095810b112a03f4058812110c609a424381f903a6083403385cd07e6134a134c89b0bc617e4377868d04660c441488583057612bc56c4233806e227a07ec54b113502fe05f80fc845308cc1148a2284670c2420741cf839e08c201bceed006d07062958872806f227402a8037034f1eb40c841978a8e2b920c8c2ed10310436086891a8217042c3fd417182e2245425a891282f3245c2608ade82e313044494037821600da086c4bb15b5042e25d8890806f00dc3fd40df81be131c2608ab681bf245425f890e819f15fc76e407b832e02aa03bc0b7018e06ea01bc233006e02c403b8327136605c44c040779dda08cc1938233036e118c254406783f2114403240379dda00da00ec01d0d560f641f08cc0806f08cc058803700f6042c03385c708b6137c2e3820301be09a41fb406784660c9c08580b1046600dc03d81190962047c2ee81a707ae1814305816302b23d2411785f50906021c33e84a9053e26e403387cd1bc237cc6a68e8b1b2a0d5c1f4804f00ee03ec0678033005e3a3c04581c10321042e0588233006e12c44ac86050bba182c1f98463137101ee30285dd0c1604340bc81a500f60fcc2fa817d02fe06b4180810b0a1d05e630285dd0c160434228806507e61372032c06502f904360db80e102f20fcc1f881a5021a3c3a106c1f903a611442278369082201240324037851e10f411980b10632058c1af811f045e171c2fa84830cfa12a414f89b900ce3a4c6f083cf05923a3c01b8d9507ba222a01bc20d1f5e37f46a680371c39137e0bd810d04050d7e14780b106be08ba26ec1a50a2a074a1afc5c70bea01ea147c0b1051e18142ee8a38851f02c411986050bba182c1478f0f0eb606dc1af864e851f188426e84df051e3dda1afc2531eed08ce1af847104650d7e28b835e8a2b113425444ad879210721afc233016227344ef4233913602c4256889510c60d7c15c851b04fe223c41981d9112e08cc225889086bf0d7c29485148a3714a405885dd0c0a3a8428d452b85c62122294c4ad0a2f02c4240c4a31d810d7e25680b10242145c32e8481021a0d7c28dc893097e222a28bc4a306a5104620883688a2b26f44f844ad895a277a1f7c22107de087a022c221043e01141f744ad88ce02c223cc13d0fd10d7e09081a5004a2a3c1af843b034511d612581a2885b154429c897283cb10b455840118022079210ac011042906d600881b4888f004423c428f80220a3a121c011048510ee008878e861b004418643c7802210ea0afc01102bd0c5e00884ac859300443b6426b80220f1a126c0110bf909260088ee681970044065402f802200ba120c4c50986243a119c5050bd614a20fdc011018e1d6c0da41a78afa3b720cfcac509862ae209cc5751db904ae173884881fb244425d8ac08187181410240b18162223205fc4b7033d02160428632816312dc448409b8afa025412d408584921b42032c30102fd016e1ab81a880b300a4119830080af03bc13a82b280ab21cc175889c804303f409a401d848232f2008c011034e07ec343801d034209ec25184b10801007634381fb0c921a1c0d381fb027202c400e801100ae0164251871900aa13d409581870e1e1c8c010871f08ea111c32582cb05920f2c7bb80e104fa0214129809b0e1a15e4126872f0e660c5c135405980ae07ec06180bf1d8213aa02bc68703f6015c2e38011003a069c02a86b9024a0be438f864b00b61c8c38c8685091636c202ac1fb00b201542fd82210cd9015e34381fb00b2015400e8011030e3bbc251812b0e321c3c391871f0042015c28a870900ca334c1658cfa8a2b07ec0d3805b00b2015410e856305321a14397870d03b2386202bc1fb0e1e069c02d805900ae0154336821d0ac60a64397870d03b2166a010c1fb02720084008836b0a27147c1e544e9871e38c20fdc51303f612c40d341fb8e561cf427481a703f60a9c13e87390e321a242aa849b0b421b8437886e68a271c1425d872683f707ec38444f38af61802274c325034d11d602d80550d2636bc6d5838f19a107ee0fd81f10272016402a847509a61a8c0f9447585da0b943c3435382420d4c23a4065841207fc7034037806e0192102c57509a507ee0fd81ff0409139609081d2835702540d544cb8af60f2a0d3c1a70e260bac39e4433888e17ac282834d0a29069e38981a70866159434c443388661ce42c4873288671d040d386830ac61cbc76081a70d06158c38c805b00b2015c01080110d0e1924251868506d61c7c1a6869a834f1c4c02d805900ae1394265843309d20e6c0d38dca89d3016402b80550d22340a265c05b00b2015c02a84cb05b20b5c66b839b1b85139627287ab05c60ba43bc833f0eb1139638c87330a76132c21941fb80aa08140fa81fb19e1133e2bb84d28997016402b84b385b20b5c6e4443380b2015c209c4331c5910460258a1e829b1b1c368868b062e0c740a6440d881a10445c6855315dd10462a4853d15d110364ba899f0a7626920dfc1bf1a9216f474344079c4207fc68c43538baa07e20dfc6b1037e34fa197ce690ae2391a124c317049101062038413081a3a3201fc3e1007e0e2419780410d2e0d4a1efc7211709099e1ef892509822c4a026c0d9009a) (ReplayFast.packedGroup 6 0xa125c5c3079508ee0ff8035806a0e841ca8e2e806b13a471b4033806a00cc00641bf997a330c1c48cbe817f23d46844047817e011c3304159860e06fa023c27b0a1e011c06dc4fb064d035668985711a5d011e287824103420ef418c81f1058e011c1ba82f680eb15fc26940478632143c0d0824b067e09042008325042e0a4c04c8019029e013c0098ee10b9e011c018823b028608c429484ed03e20b1c19381b109ee056406584d303120ffc2bf83d700ea018e17b82cf0c5a018c20280db1b260e3c6c8407580ea1ad421880d519720b5c65d44319a160b5c69240d581aa3d9c2c384308a530cfc28d836b005619ba28dc04b0341143e252827a8a17173c1e545099a8215c468b45039a8615c468c433b89fa0e1420f833a893715fc48e83f689273b0c09181a088e73cbc106809688971174144c3570511111e470848f119110be2df81a906ae0c34770442d9e020682210c35d0879103e06480b71db619320c9c2811dc2196c0d0418f8326063a206c54111c90fa626284b710010e0626284b7127d0d8e20e80f10655063e5a88b8909a2063a0c9ca4f0326063a1afc41f09c50d4676d80f0864311cc1a240798cee117403c43178cee0b561c081a084770a640d0814304761002156c6fb15e9079616a81e5055a163c25d89288607140c58384b516210b5625c84c71282163c49c41e583ca2482156c927161d091e12384c7097223ea123c8f90976270a03cc4c900f2068c123836308750a2618681a28187108417580c284870c5c3fb40c381860a241e288890b1e2202061c24301850a26061849310e5090e43e849b10e5030e061811e835f12ac11340578356015c04d417980e63ebc7808a44823f17dc19082ac8233047c08c844682cf1a741218068818710840bc82eb0512059c06181af042a0b5444283030b06143a0bcc2d502f1044e08988b886070f143f742d585d6059c0618289035e07b416a8303150a163c53e4303896e2a2c2c78a9285ab0f1416a8303097a160454a4303897a10b216aca810b0229f20b3c0c30ae6158430081ae8187103c00d85e3018617e437781670d9218c411940c382ce06bc06182eb06be163c44440c381860bac261887482cf29540d782eb0bc60a2400d840f05aa0d0c3f5816702550b560b388aa853b15dc14e810e84bb09dc0f742578ae63aca0fdc0c503f5043e12b825d02761aba083c1370156041c08742898bee01542f1801b0bf21bb437a830305d60d7c44188790a120dc429982d50512112c43d43438bee1dd218bc4bb10a10856250834306a21aca03cc615042a03e42e98078861b17542174197832e103212dc18d062d07b618688aa831b142c0f640718c120974038825a800b06340024215899208521c0c04b0801026633e8361026d01b60d0812302860a64036838101321ba41f4430d804a0c3228bce671a560e3c72f423b808e010c1dd821c81330a640d0846702460e041dd8f230131024e2be81a11dc20afc14684010126097411d825a851b026c0d5823b851a08ea036c06d0dd20e06770821d1f5e3b0c12a80b507010fa61f482548a2b131c4514493892621e2287c90d098e29da286c50d098a2022286c93109762c9226fc61704c511d625a872888af098c1ab88aa889f0a140d0442f857e0a140e2843a88430bac44142a9855224ec25c8922855312ec2638b0883a70aa40d481d3089e0a121fec1b708ae0382135c26b02b90f7646c84c1100909a613488b2863f0c7c3d78930863f13142638afe8613186c31e42238aae088a0d6c325064e06b412442f18baa0b0411342639dc2068408e843a83cf079c49984c31251079e26284c7160505e617585f70eea131443b4067857e11d200dc01b00ce17dc1ee4067803615542a288ec803717dc00d817900ce13740cb83fd112e14e4184406782f217dc00d847100cd05e613181790a6a190a0bcc01b02f2079c29c842083cf24642638aba82f3006c29a82bb112e14e40bc401b803617dc26e81970f5a137a02ec645053a178200dc05d04c6006c29a82f10ae610bc0f3843b1dc10bc62a2854f11c901762a282f100ba0c7c49742f185e213521afc2eb1101098e131835e8a0712e425f8b5886bf0b9c1af406789ba019a26fc54f06130bac18444dd8bb615cc76e80d289af135c49284b91279135e26384bb161512be450850089073b841adc35b057e0a12231c2e710b50c1e18386a71a5a0e7c69c445b85ce204a222c43b050a068a216c2eb152d10464ca84b51321103e175887e87d33ebc11243dd8d52226a1ecc0b7056107b61ac81ec8203040409343d386ba07b21b4c5db0af23b721afc35f0a7e26ea1afca1d0a8a27d21a8c50b0a1a0a120f3c01503cd079625d84c7160d01760f2854500b90bc629a82ba84c70d441af85e70d5a0d441af85e705e1079e00d853503ce098c1b1844685e3151442b82f111010d7e1af85470ab6225a1afc8190a8a209a1a8c35111ca151444a43518a9e14e444b431f89862482184ca9b0a8a29aa0cbc31f085a0c7c0cb8970860302cc51a42c98926207a142c12305090aee2ba87a2851f0d4414742918eee07e2147c36908890a1608d802e84d3131425b89368467226c3628232848306e4106c2a50655079612081e4821b019c0868067041a2b8425a8ada841b12c402a41a78aea0f4a085c44d0215)))) (q (q (ReplayFast.packedGroup 6 0x3a4a05fc5730abe027e1258186804f00240138467013d009e0138009017e180c777855f0b8617243eb81a302420d9205fc00906a6002426e802705860d940008204804f009c00488ab013f12c425240278012027c30188ab0586000426985750dd6137477080bf057e11fc2ac8367004e07440f982810b6102fe08680c1033d027e00488ab09620a1c13740999136222c214889280230724091801080eb377c1d08dd8803734841c48d248013006c0048493085a0a944d840479db60c9a01bc4e1006a16b47484035848e237c21388a68013006c01b8ee10342070c2e782bf0246134c222800906ae0d6c2bf87ad0286068400d803703863b84004835b08ba09ec086809903d615ac0f98211032e011a004c03500363b8400481f5043a01d42e784d3044216942ea81a9094617242b382151462080c0f282a880eb077c00481f500363b8401b81a1024611cc2ea81c3057e11142e985c901320d142c5820304020fdc0f24009864a07d400d80351dc217540d484a30b9e134c01b82bf028608c404c80db00ea183c2d2810d03e605640cb813f10520cbc00482d7067501d677085c9045e00dc01a801b1dc217540d480db0946174c2e781a1064e117c04f81e100e9027e01a801b1dc217540d484a30ade085426b8037006a050c19381b9055e032400d8ee10baa06a4251856f042a0edc0fa82bf0462026405f809f105102fe104859305b602fa104c2091e7907d600d80351dc217540d484a30b9e134c0d081230ba6050c01b81df03d60c94153821703c20a7c08641eb83260c920efc01b006a3b842ea80db0351070e2778086837f0dd444c40318062027e17688f080eb081c05684d30afe0fdc09f803982b208ca01ac0370036177c77081430342173c15f80870246111401a82cd0072117419a835b04f604342698657070a102c11d40399dc2006c01a85d503523b842e784a90cc2195c1e5403580363b8415f81a1024600dc0a18087088a173c01a835b06ae01d201acee10baa006c0d4801b1dc20afc0d08123006e050c04384450ba6173c2ea80990632177c16384a90bee198430582ad013e0cfc2398325042e15fc1fb813f02e200d401c82d7086234841c48d1e813f3b842ea85d300360afc0d08123006e050c04384450952177c2e7860b055a17dc196809908aa0c64163840f059e15fc04f8511029607ac06f8035007213a40df81f50386093c0ef865f05a60b6c19c8ce307c20d5217bc49b1f610b3e00d84a90cc208542b442ad887a0d8c1f28417068908ee1958edb078500e601a823b00710a7e156849a817715641f2834480c7018c14f406d815e02ec15740378036177c0368ee10286068437580990b9e0afc0f580370c16060c2b4866103e6065c0868211064a011c22e8251064e13ec0ac813f105211b4197850307420b5c71f40379dc20afc0d081230286003c22282cf04f615b42798037021a1f341ab843d07090b3e03c84a90ad21982164c823096a2082156c13f02b10846164882c81631b2c15640378c06065c01b8063042100de01b829f0162138474a4247884a10ac45440638922111a01cc2f7059e18b40318405007107de683838b1a0907a655f8a3708f62afc55a84d1156506ce5788acf09a22b5a0d3c58b0a01019e0338d0b074a38c2033c3ab073a341201cc03905b635c200ec7f3098a207200dc01d0036019c0b4809d9e920682033c42d003700743d68143064a007403383810cc207dc2c2809d0c86006a04ec2310586129c14081e901de069c04e81b3048d07de1c086610586129c194401b8702198400e82c3094e043400d81f7070a1f341b381d10aea16aa1b3ce811cf20eb469941f780020d9a00dc1f70aa6006c474432980ce0ca4330809903e6011c00d882c87030e0413d82c3003a09be192800104dd0e0600e865707010ca614083288097012c08043ff99f2386c1ca8e168703129c2858ee086cf177c205435f9a1a38cc1d08e3c86771be416c85711b7d06f60de8d0c84df16942694035806a0ffa00ec01d0a1908061fd88c511a21344479401d8bbe007477081a10b9e17242e980430201007616a801c83ff0d9c21e83350709007600e81ff0c7e078200ec20103fe00742fb84a705860004119826f06ca134c1f6833a84df07fc00e85f70586129c00d82331a9a3a0423f83a11d2609bc0158317803219ba100c01d003607fc100803705aa17dc16184a71a9a3a0423f83a11d260d4420b841d065108466a68e8108fe0e842ac8e92840300742fb82c30036129c0ff823305aa3534740847f07423a4c037835f0b5a3a520ffc01d01aa068477084010b92012c27c8579045e07920dece33071e38e2077c0b5018a06f206ac5f70acd011e6f082db1c8100fe20b841c803b00741c088ba803b011c216801d0cc100c60188503040202fa018c21103fe101c2b88e3a803b011c2b4851106323b8415f804703d609ec2e485cf0baa06840a185df058e0c9c192845f01de0c5c2528401055e073c33984fb003200c402580c9029e30c424b803f0a1202fc00e80d505ae07d44b583891a41125e1048063092d00fe67a8cb719de33dc6798531007d13a667a8cf7071233ca1ffc3ff1a15125e4b784b912d50bfe1ca8e04841308240ff8dff0ae2380a058c0b105fe125c57143ff9a0a0e2468343759136160444b43078316) (q (ReplayFast.packedGroup 6 0x14e06187de808700fc2808a31064100fe2ac80608013002423a872c802301f403f800702ca1c1a004c01100123b8415e80930f2100260088ee10b9e175415e85c900120a740d08123007e021c7778042807f00440d08ee1057e0a1409185cf0baa0af42e48009053a000403c845d00a6127c0b8803f09c216b40038e6b1cba0e84694403f9dc2175414e85d3087a00fc2be810e80a73b84021c2bf00c5004626a80110002030c02185431211010e000801101860684770845d0b921e5c02180371f5e03b404b40439dc217243cb81a108ba0afc2e781230002177c02180530186025e53187fe80870f4420582248023050c0008ee10b92004402140878baa0d6c0d440439dde00e6061829a80233b8430a85d30342048c00080c308ba010c01b8039094200442b187fe80733ebc2e785df0baa17240e7800101d60afc05a81ef07de159c24f8301000e00e42d686391c89010e0d0845d1dc20afc30a844f0002030c02180110ac60a6a021c04302e1014e48f809700a60872021c00103423b8422e82bf0246010c10e806303de127c05a80c90886052c04340438002175422e82bf0ba6048c01f808700c6127c0a580c907b100fe21e803f00861072004c5df006e3ebc07580b50011023625284ab0be61e5a043c0070035020640184bf0ff901d6693838f1cc501b615885ee80c7159c06a83ee80c328bc1a2404787d21b4a021c3c9068900e6528883a806f3b0c02181a08013018412a4001800206847a4832b000211240d04001801212c426d8009000200dc267803903da04142bd8677099216fc7708263066a17241e581ae8073000401c80370d1e0f6c2b44039806e0f6c00485df1d42119c01c4037864a070c00480010bbe119c0d08ee104c6045c2ea85c9006e011c1be81ac80972ccc1a48b16808f06bc21f8186806f002477085c908ce08bc018c0310ea6160c3ea403189120f7a004c4db064a002400080310542070c19381b10492136408584370266177c1f382a70c92050c16a860f0ad6065c086803701b6074416c8e5e80630c94023818300123b842e483270baa00040d0808d04da011c32a85df006204fc2e986490ade081c01b80630096074472f82d71c69018e24e812b066a0a3a023c32503423b842ef80310b92175408e81c30ba600240008327011a09b407a812b08a60402018c32505320a4c0d0891f1dc20afc0048241010217242ea8001078a0c9c04681b104da032c1158ee306fa03d4227803107ee135c2c181e680630fdc18f402f8c120c1a004c4db0011003e2b780ac80130024000827f09a9002626a8009040a003c771802f000206847708215024603d4186837d06c60fd41fb857d05ed00be2778063010d003e0048205008e15b4000844d0286068477082150c2a003c08681230b92174c15f82f1005e112c01840638afa1862023c009040a0204217844b000211340a18ee1042a174c186810d0ace00c61a28325095a0562004c009000209fc3c840098f2200042268047064a0024149808104fa00c477080630b9203d429a81a9090e08bc06f829b0dce1bd431282670b4210ac1bc84bb1005011e3c88009064a0a4c018804700c73b8411082bf03dd011e000844d0102159c0d08ee10906048c2e485d308760644177400980121e4201cc4ab092a018a01bcee103e60afc1404009834200c42b6832502360024279806d1dc20d6c0084009806215b41928193087a00041038ee10b920af415f800f021a0a140f98039066a002401b8e3f1a9211dc16d8074807315b408d844d044e11740088038806300c400085f30f2e09fc19282a11dc2070c2ea82c1008e0c5c14b82a104923b5c06040318f22011c19282a70002113415582a103860a5c06580310346172406081a501eb146c13240c181ea0c9c126848480630c9415382a1052e0aac0e180cb01ea064c00080c1064e065412686d9076e067c11c81c902ae183c269810d0b4a00c40cb841101b60b6419741c99dae00b419a81d2833f11f40ab860f021a15ac0ac40c1864a177c060406780ce0d7a099c08d06c204ca056c2070159018e2b7806283231d94015823c8303239c1a688b882af11741f1413f84ee073208ec0c9016e0aba060c40b087900de01b80c1075e0e8c1d48d308037047400d838f0742398208ece591a3e0e5472b40db80ea339a031c43d06ca067a01cc56b087a00e201bc0c1006e0e941ce8d48806f34dc1d58e7c80130024212842b12fd00264cb842712f500060d08001001204747a48f01041a3b0a000c0090962002400084670949000613d8000804f37742ca8ce4804b009409082888003002406d8063004e12c40d08117000214bc12d4001806e146c004835300c6050c161800101b60dac0868335070a0fb426940db806e00241a989f300c6009c258851b03fe22740c8804501ab09741124063806e009c00484b100c6036c1ac852f04c5018e004803701aa147c25880630fc903561a98364806f0024272813f1dd6055c00080d50ce6009c0df800909ca04fc7758157004e060477085c90b16080c01b413f801212c400484e502ae0004013843d0ce6035600484b100121394161802701aa04fc0cfc0c1046504fe06a800909ca0b0c0138363082e11fc11940d58012139401380d500d5036e013856681830d9c060839f07423532060cd45074e) (ReplayFast.packedGroup 6 0x2b4258860304f21a5427b841f015e00140488007010e0702057c0b701921af42d582b2815b12c404dc1330dc902467d7811880cb01940c385c902c21a542588091136a08b40ae8155027613ac28081b502b609d4273821f02050246258806502c2052c34a8007010e098440c8873000a14aa043c087022639841cd8d2480cb09e47d780651e923c04002811880cb061c2e4809100c9025e42b82e311010246048817880cb3ebc0bf8ec5002a0192048cfaf02fe05f40ca80e9054609ac10f4013800e004a046c53b024e15341718aa281071034473406990b601062ba80410dca0ddc409824b0f2d01062ba80910106023442b8855064a09f414b82a1054e050441880d310261b6c020853d03c61b4403483130b52084c17f88488107020c42e40918122025c42e4091887215d42ec8649109e1bac04888550abe18ea048c83110ae0244153881300820dc442440918aea16ba046c55f030e180c2e285f307a61292042c7cb1099020e05686e480e3261c08d40698292382202cc5890b06268202bc3f102d6148a02ac4fb00aa01bc0be84711de9015604687970b8e0692017c1d90dba0212014c57b0bb602540148ea11d4602cc04c85cb06de04fa014c0950af6176c034802f00aa00a4016802b00320d640b384650c1613ec1a086070cce0192014c06900aa00bc2bd85db005210d40ce405580aa001402b402980b200a404a805500e2132c3724059812a15ec1fc809101061a741ae8ed3013a026c02c817c810715ec0c5402f80d2015433180950bb63a84078802e80d3015426e87f10abe06340018c310576198a02ac069012a01542bd85db0c1617342e185cb0b9e01c41f58ee1027e00a417a817c80d3020c05780bd0c4209642218068827f176c0ee86090bad04de4618589118d04ce0028042825b216c17188848257072c0ae41278a9a14ec50e41238966104a090c2e5103104761ff879b07560e4467a411b84e6204a08cc17f02f603fc37140258a4a00143724009804a0024692839f1a3d045e3c687a082270eb41c98d20821f00140bc40f18cc603c2086c8b90916231a085c14b029e02dc10740f581ea053a082c89f11de0dc446540e382260e5c2c480e280ab0d7402a4101881a225207dc81d0986206a07cc58311b9034e069881103ae20c207ac19b063503ae262809281bf292c52940db8e022382044c1d9011103563fa84c51069034e0ec81d48187130440040c1903a12dc41040bb8982208a05ac6c9041620fc1b940b38b9e170475040b18002025e01b80ad0962025a056c7ad00a5025e04b84630b020b9c483409d8ec60bd43b340998b86118201bc03705ce090a04bc2e710b1023e04784b50976250a047cb5d098224f2044c14d0c6501f641080798972206a03ac1f905220b440d440418a0a0102036c005085901ae2c0885880bb04d422881a480ab03e408c852080a70bb422d404b870e1012021c11f0a4901062f681e30a7a04b436d403f85da208a002c005007325b47704035806a026201bc001068612ec175887a806320ec26087f4804b34ac72f83a11cd9008e06481ee8037145c00d8d1f0736395a00dc3a7071a3482008c01b002201d200dce571a3e0e6472d4011874a0e2c6904009874e0eb472c40058012001477085cf08ce17243cb80010bbe0042002c143001200140188262800b068477080250012008c3248037024200ac09b833f005a00040b181f10b9e0ad42e483cb030e14d400d828d00a63bd4047806d0192097c0a584eb031200e401f833707e60fb4058807d0126010400284b7051622fc6c5846f1add00fe2e985d50176037a002cd2319b633a46928cbb01f6001201cc07907060c2404b84330451006e01280230b92061c77780090b9e0f2c2e985d50c9200dc090802b026e0cfc000816303e20d9402180d50afe00fc0bb84f7047e0eec10e82510036030401c87d303d100e61b28093007202246c483a11b19006e00d8899015a06cc2c7889e80730d946888d231a3e15c41a7804a806f00dc04e86bf095d00c639d87430b121cda012c1430012000426f8025006201740008009006202cc0698055004a030c179802d046200e419b846714c2036c075853b065e1e9a01cc001018622ac12b803900aa0bcc53080db069a03ac29d8e5e807302342a14025806200040048565018600e405a802500d503ae25e8b80816b00c400480010186159405a40db96822cec2c78b468073002401880010ac2159401c80c3115627b2018c00901b603ac00488ab006103ae01280308127024c38e872481bf006c05840db8012008c19f80db0073119c1b24023800200e2009c0230026395c1cf8e608047399c0118e6c81b7002445587c081ab01e426184b714e228fc1858b0e8183020c19e826281731f5c2e18796816b22ac03540b38a861e5c2e481a302420232056cd29076a363a04bc24506220c3c5134093968a1bf45a140879a5639b41ca8e6680fb34a473283951cd501e616f830f0a0d016e112825d0441014e06280b300d9008e1c48e5e80270e4c1c68e5880230f9c02d40098286002400080530026008c05780b9017a06ec008812700f2128c32484eb09fd01e602980010e2e0bac39f405b81861f12029c04700f209ec000807903423b842ea82bf050a016c02940798012000425180c300c72034030c4bb11a9))) (q (q (ReplayFast.packedGroup 6 0xb1c0088023096213c476082c505f20a4403a81fd09620b1c09280ff033614d40af880f00b62114475808911e5008e77785c30a26180a009c589002d004677785c700860b1c3018eef002e0b9400880470b8e3b0427884b1035216640df82c7025200741ea810b0432008c1b880128047369c16d8d98803304146d840118b3206fc00b80471dde171c3018ec109e216242c08011029e15640a58023005600640638067026a0b6c0138667038e0b12008c1bf009a00dc01682d7002100de18c813b134e085c02a810519ea346c68a8ccd014e126401b4055842e01542358399071e036472580a71c25015610b846b01b201541d28e49014e384202ace4f014e385a026c1bf020a016402a804d1bb501660df804d19bd01561d283991ba6013616c8010805b06f40fb83a5073238ba011c14f029600b401140179dde171c00b804300aa180c02c804d0aca01b4301804d0abe15941a38055008e14d403482e500a901b6172894a80d301a44cd404d8c06013414180171dde170c77980de809b01641a3801700aa011c30185351d8213c40f8856300da013425a8b62809b01341b984b5139d013639a86c70d9e1b2474f83050dbe01c40ec81db13ae272c4ec89bf091e184421583b3062a168402683b080e31b4418e879280db2dec4ea8069856e0764388405987b63bbc2e181830c0615a477785c30fe1005e02a82c71dde170c2e384b100d2005c16e818300e9005e0368eef0b8e01a40d484b100aa0b1c30184f100e2158c3e68075064e005c03988e500b2076408e81be80e701a477785c70c0601c42588055058e158c03a81a90b860f02038ceef0b8e01a40d4860300da170c2ec82830c1501b677785c700d212c402a82c70c06170c2af87d700e901a6258806d096201a2036c4c5096e24e2034c92f09762c8a023c1111dde171c03480470a86044477785c703f212c42e481a31d82038a023c0471dde172408881a30b8e07e402082e51039011e03680470962115477785c90222068c76082e5003a150c071406d9dde172408881a3008101ae172882a80d307e406f405b90da016c438858f10d5016e433806b00d221a4240805a80d712dc4324069896a219a032c53b003501862a6801a80b700fc437405980b2192441b405980b205cc41a405980360164420854d094620f415b805b0d8e1a7c1a3852680b717ac28287d11071016600180538aca0b9400e401b80a6226c00d8873000201043d68120803714ac029889b06320014130801a80af0014020401d803a20bc060805709020b2200ec8290b1e209a005c0c1001601f43858456803701f400581790002205c2ef813907ce2404417881506160332005c01d0002047c41687f30016006c26088230ad209e2005c001102e1fcc13f881f1dda20bc00580ba80af00fc416401b904201e400d8369105d006e164801b00b220aa02ac0010081002e30687f308d20c64263801d1036128c21c84fd01fa01dc00540538b3206fa023c45501bd011629a8006808706a406f40418086215c020885b0b12217a020c0410f920104425884910be12fc429801b10aa00fc42b885d0bca14141a5853b094609fc363884f05c20dc42a1853303c6204a021c03f0086217201fc5f7007d010e42b806b10b601a43ce884b010a002425f848110a500fe058809a806f00dc67680dd1a3500de06c80d71bf1006e01b80030002158400d8008806f000c2b080430037157c00140179d8a3d240e240158cfa042408340078006001c470803f05ce00144294007800e000c4ae88db05ca208c34a88e30f5a162446f4007800e000c42940078006001441182e9000221f2001c003002a001c4068279008d0056001801504f21b5c00a82790d2a0aec0754015800e0182009c1371195001e01b80038962026c0c385c91dc201c4258809b030e172477080030c06019427d8279000e024411240078962026c0c385c91dc2058400380c50156171414a8277037e01140f08123011a020a003c0030962026c03281870b92001c07980ed0025001e00184b10136019430184fb030e026400a807f0d2a058413c85c30296172427a80cb02aa005c0bf86bf00a606fc0fd83ed000e006a029c09b0d2a169c05982230aae123440c81170035005e7d7817507e2068c22085a701d100560bd821b01ce015a004c053046a2172001c4b1002a002421b80c9017a031c1e380b7013609e400182b30282123407d40038012105404d80030c0613ec00a8437018e02dc064822305620f2c02d822104a2094c095864e802b002405b8faf1d860ef40398151021e0054070809b0c0609e402a8118801302dc06480ad030e170c2e4800902ba0f2c09d806d1d8601cc00b821f04a208da036c0ad030e12c406485c90012057409d85c3079602dc03682210d7901b603680ad030e12c406485c90012057409d8161043e1234074881909ce05640a981a680db02b40c384b1019217242e183cb04f2034c009cee101d1002605684b102c21a5405b80c9015e004c2ab8223091a045c40c80870f9a0022009c4b102c21a5408583bd08f201b400981c081d3155c1118102815f02b40c385c30bb2182c05681870b86032425885d9015e14040a3800502c209e434a81c101a6004c0a7810b005a016a009c4b10025034e05b80c901660ac4265836c81671f5c4a48364815f) (ReplayFast.packedGroup 5 0x7c01080f509c200ba021c327005200741ed8695002a007c0108edb00f606140a5832507720a9c037800f005e00a434a8021030a003c29b803f805a0fea017c02d005d005600a8007801e12d4003403784e20c9200ac029002217ec1178015001d00be0178d351a8e014469e402f807e00dc0178e72807f39ec0268e84802b00a400f8021005a138400a832501a20fea016c02d0bd2238a016c4d1099a230200dc5891109001600280de8027010c0238013003500ae2ba8640804309fc0144005805212c40028041003e000c2b1853500ae3bb4010802d04d2024c01580710a3900b625880050082007c001856307b609a40ec80d4804300b4258801d000a00fc01080578aca000a010c327003a001401684b1007e004427d81b900be0082016c01f00510066014802d017e007400287ad00ae006443f405780ca025a016c02d004614d404f40558832138a00dc3b10035014e1d9801a80a30e2400d404d871e006a023c3710035011601286c0808710ac00d403f807e100a01cc0090bfd008677684a31e1e038a00bc02100b9003e007804310f5003e0078017097e233200bc4b10071003e00788a5003a02e400b404380160062009c5410035003e007804300260094173800112a1010e012800f033200144b24039801600e43798040807300e40058a7e8073003c0088039094622bc26288008073030c466400b800a009400540378742006a017c395003500ae1a6801a805300fc007400980120f6c2f880090f3a106c2ec80ce803b0074012c025000200941748881007222242c78882804b0b94020401f8946004200bc8d3119e1604468400980723bb4004400f81b61f7c012888709da23c400b804100c6003c421802911d2007c0154029814a172c46a84a106fd003e0db81ab0afa00a404a852d05420a6402883fd001e0b7404e402d8a6a000a015c05b008a00ba013c4c1000d009600b801985c6010200bc0010049004e17380568023000402080131dde171c0d480110032226c278810d0022006430180171136158c00982c7008e009c25881290055009e00880190c06005c2b180131d8213c4013402b830236b2013c89b031e13840c08e7e802f005c00cc0530c05004e30180190abe004c2b282e51049006600980110c06005c2b188e6802f004403540138c060b9400985650039004e15b80170a0a0d1c02386030a6a004c315851880270044172882b03b20f6c420401180263b0400c88e309e23b042cc80110f9a00640df80170856232c1b8848f1d0601bc09785ad1d11008e1f6843c8033008c27880110f9a011c76080190cfa04146ed82d91cc5008e77785c70c06)) (q (ReplayFast.packedGroup 4 0x1e5402d8041002a0d440098027006601143148f8301ae00340b7808a804f00a4008800100820ae4027801708ba0d1c22a84870632014c352868d004e33340068cc9198a333c01e840905b20bf417d80a3077d009e1658cd5022a32da009c01319d60b2c663401380de02ac21e83d7004a004c0068da31b3e3694202804b0666102431381d90662239c472858106f5004e01282cb1af637d46dd840501ee189c796813100aa37da004c01d001200a400a801f0061002601480090026159401540138052002400a801f011e00a4008801f002a005c1a3800100820d7401385fb08b2121c117802d00420f7405a86a5005e00d446588ef0026238a01ac4c101f1009e0148695011e009c017c8070b12203a016c02d11ce0194476402d80c20402004c0290022005400b801f004200bc76d80ef007201ec00487ad006a02040168563079e07bc01f800e805b00a400b813d002a007c0778021030e088c2e487bf045a003c02d802d028a37c2017c0290022005401080170f9a117400f8169006a02040178303008e1452017cdaf1b2605b46fd4017808600dc0148043002217ec00f8021001e00742b2802f00de005c02a82030052007c010856500de01540168029003e159400a83510646085c1fd402f8052010c00885fb045e00a400780150002) (ReplayFast.packedGroup 3 0x1800b001e010425a80008007000c00e800700090006000895c800f159401440058016010417180290002002c440812d000a3b042c48888800b00040148007110217ec00d822f1111000600e80050002005400b80090d7601243dd80e506450006000800987b60072000c0290022000400b801f001200740a887ad00461e5402d802100de02ac21e83d708420f3400a83510082009405480190846117418c8013004e00cc02286291f06003416580a100763c646b9400d8052004400b845d0012108c0a88019004202a400f8001003a1eb421083cd087a0f5c03780ab0046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27236 : (runProg 6 (evenMask 217) (s27236,get4 s27236 0) p27236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h27 h28 h46 h55 h64 h76 h82 h94 h95 h100 h109 h115 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s27236 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4743 u12 12) u76 76) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z979 28),Z5375,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1981 7),(R Z6200 u95 95),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3121 u92 92),(R Z7490 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4833 u12 12) u76 76) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,Z5614,Z1197,Z1197⟩,⟨Z2239,(R Z6572 u95 95),Z2239,Z2239⟩,⟨Z3564,Z7813,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z421 65),(R Z4971 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5715,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6807,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3882⟩,⟨⟨Z705,Z5146,Z705,Z705⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5845 u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u55 Z2826 55),(R Z6955 u82 82),(R u55 Z2826 55),(R u55 Z2826 55)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4760 u12 12) u76 76) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5417,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R Z2024 u119 119),Z6276,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3326,Z7576,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4849 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1223,(R (R Z5643 u115 115) u117 117),Z1223,Z1223⟩,⟨Z2274,Z6648,Z2274,Z2274⟩,Z3649⟩,⟨⟨Z485,(R Z5007 u115 115),Z485,Z485⟩,⟨(R u28 Z1623 28),(R Z5761 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2607,(R Z6849 u95 95),Z2607,Z2607⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R Z754 u95 95),(R (R Z5183 u115 115) u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1831,Z5956,Z1831,Z1831⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7073 u95 95),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4781 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R Z5537 u115 115),Z1077,Z1077⟩,⟨(R Z2079 u100 100),(R Z6372 u82 82),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3386,Z7628,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4869 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),(R (R Z5664 u100 100) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6725,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3754⟩,⟨⟨Z605,(R Z5035 u109 109),Z605,Z605⟩,⟨(R u65 Z1703 65),(R Z5784 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,Z6869,Z2672,Z2672⟩,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨Z811,Z5258,Z811,Z811⟩,⟨Z1893,Z6032,Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R Z7218 u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4608 u117 117)⟩⟩,⟨⟨⟨Z160,(R (R Z4813 u12 12) u76 76),Z160,Z160⟩,⟨(R u7 Z1132 7),(R Z5583 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2185 u110 110),Z6452,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3498,(R Z7777 u95 95),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4887 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u27 Z1359 27),(R Z5691 u100 100),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R Z2448 u109 109),Z6758,(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3828⟩,⟨⟨(R Z651 u109 109),Z5116,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1757,(R Z5822 u109 109),Z1757,Z1757⟩,⟨Z2705,Z6894,Z2705,Z2705⟩,Z4168⟩,⟨⟨(R u27 Z919 27),(R Z5336 u117 117),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1937,Z6112,Z1937,Z1937⟩,⟨(R u57 Z3019 57),Z7288,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4704 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z984 28),Z5381,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1990 7),Z6216,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3197 126),(R Z7499 u82 82),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z268,(R (R Z4837 u12 12) u76 76),Z268,Z268⟩,⟨Z1206,(R Z5625 u109 109),Z1206,Z1206⟩,⟨Z2243,(R Z6588 u95 95),Z2243,Z2243⟩,⟨Z3585,Z7827,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z428 65),(R Z4983 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1554 27),(R (R Z5728 u109 109) u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2518 57),Z6812,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z3978 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5153 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z5851,Z1819,Z1819⟩,⟨(R u55 Z2830 55),(R Z7001 u95 95),(R u55 Z2830 55),(R u55 Z2830 55)⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4764 u12 12) u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z5513 u109 109),Z1032,Z1032⟩,⟨Z2044,Z6304,Z2044,Z2044⟩,⟨Z3352,(R Z7601 u95 95),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4856 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1227,(R Z5648 u117 117),Z1227,Z1227⟩,⟨(R (R Z2293 u76 76) u100 100),Z6668,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3661⟩,⟨⟨(R Z489 u76 76),Z5011,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5766 u109 109),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2612 u82 82),(R Z6853 u95 95),(R Z2612 u82 82),(R Z2612 u82 82)⟩,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩,⟨⟨(R Z780 u12 12),Z5190,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1835,Z5972,Z1835,Z1835⟩,⟨Z2923,Z7145,Z2923,Z2923⟩,(R (R Z4484 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5558,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2093 57),(R Z6392 u82 82),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3422,Z7660,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4874 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1291 28),(R Z5671 u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2401,(R Z6734 u82 82),Z2401,Z2401⟩,Z3776⟩,⟨⟨Z618,(R Z5050 u115 115),Z618,Z618⟩,⟨Z1723,(R (R Z5791 u109 109) u115 115),Z1723,Z1723⟩,⟨Z2676,Z6876,Z2676,Z2676⟩,(R Z4076 u100 100)⟩,⟨⟨(R u65 Z849 65),Z5276,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,(R Z6048 u82 82),Z1898,Z1898⟩,⟨(R u121 Z2957 121),Z7225,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4632 u109 109) u115 115)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4819 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u7 Z1141 7),(R (R Z5590 u100 100) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z6472,Z2189,Z2189⟩,⟨Z3517,(R Z7785 u95 95),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4892 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R Z5696 u100 100),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2452,(R Z6770 u95 95),Z2452,Z2452⟩,Z3841⟩,⟨⟨(R u46 Z656 46),Z5126,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1761 u100 100),(R (R Z5829 u109 109) u115 115),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2715 u100 100) u115 115),Z6898,(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩,Z4184⟩,⟨⟨(R Z966 u115 115),Z5345,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1956,Z6128,Z1956,Z1956⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7329,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩,(R Z4712 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4751 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z990 28),(R (R Z5393 u109 109) u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z6240 u82 82),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7539 u82 82),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z291,(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),Z291,Z291⟩,⟨Z1212,(R Z5630 u109 109),Z1212,Z1212⟩,⟨Z2248,Z6608,Z2248,Z2248⟩,⟨Z3610,Z7843,Z3610,Z3610⟩⟩,⟨⟨Z440,(R Z4992 u100 100),Z440,Z440⟩,⟨(R u27 Z1566 27),(R Z5733 u115 115),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2560,(R Z6820 u95 95),Z2560,Z2560⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z5168 u109 109) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,(R (R Z5863 u115 115) u117 117),Z1823,Z1823⟩,⟨(R u55 Z2837 55),Z7011,(R u55 Z2837 55),(R u55 Z2837 55)⟩,(R Z4390 u109 109)⟩⟩,⟨⟨⟨Z35,(R (R Z4768 u12 12) u76 76),Z35,Z35⟩,⟨Z1049,Z5518,Z1049,Z1049⟩,⟨Z2054,Z6324,Z2054,Z2054⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4861 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1232,(R Z5653 u100 100),Z1232,Z1232⟩,⟨(R u46 Z2304 46),Z6692,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3689⟩,⟨⟨(R Z515 u12 12),(R Z5017 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1666 1),Z5773,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u55 Z2632 55),Z6858,(R u55 Z2632 55),(R u55 Z2632 55)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z794,(R Z5204 u117 117),Z794,Z794⟩,⟨Z1839,Z5988,Z1839,Z1839⟩,⟨(R (R Z2929 u119 119) u128 128),Z7154,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩,Z4516⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4791 u12 12) u76 76) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R Z5564 u109 109),Z1106,Z1106⟩,⟨(R u121 Z2119 121),(R Z6416 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3446,Z7705,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5678 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2413,Z6743,Z2413,Z2413⟩,Z3783⟩,⟨⟨Z625,(R Z5080 u109 109),Z625,Z625⟩,⟨Z1734,Z5799,Z1734,Z1734⟩,⟨Z2681,Z6885,Z2681,Z2681⟩,Z4112⟩,⟨⟨(R u65 Z856 65),(R (R Z5288 u109 109) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6068 u95 95),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),(R Z7263 u95 95),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4825 u12 12) u76 76),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R Z5600 u109 109),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2210,Z6488,Z2210,Z2210⟩,⟨Z3530,Z7799,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1407 28),(R (R Z5701 u100 100) u115 115),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u46 Z2458 46),(R Z6795 u82 82),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3860⟩,⟨⟨Z679,(R Z5132 u100 100),Z679,Z679⟩,⟨Z1773,(R (R Z5833 u109 109) u117 117),Z1773,Z1773⟩,⟨(R u55 Z2735 55),Z6909,(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R Z4236 u115 115)⟩,⟨⟨Z970,(R Z5356 u100 100),Z970,Z970⟩,⟨Z1966,Z6148,Z1966,Z1966⟩,⟨(R u121 Z3045 121),Z7389,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4756 u12 12) u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,(R Z5398 u115 115),Z1006,Z1006⟩,⟨(R u71 Z2012 71),(R Z6260 u95 95),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3319,(R Z7549 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z295,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),Z295,Z295⟩,⟨Z1219,Z5636,Z1219,Z1219⟩,⟨Z2256,Z6632,Z2256,Z2256⟩,Z3641⟩,⟨⟨Z473,(R (R Z4997 u100 100) u115 115),Z473,Z473⟩,⟨Z1606,(R Z5746 u115 115),Z1606,Z1606⟩,⟨(R Z2584 u58 58),Z6827,(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z740 71),Z5176,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1827,(R Z5868 u115 115),Z1827,Z1827⟩,⟨Z2878,Z7046,Z2878,Z2878⟩,(R Z4404 u115 115)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1073 u117 117),(R (R Z5527 u100 100) u115 115),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2070,(R Z6352 u82 82),Z2070,Z2070⟩,⟨Z3378,Z7614,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4865 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R Z5657 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6718,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3712⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z5031 u109 109) u115 115),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u65 Z1694 65),(R Z5780 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z6864,Z2668,Z2668⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨Z804,(R Z5239 u109 109),Z804,Z804⟩,⟨Z1877,Z6012,Z1877,Z1877⟩,⟨(R u121 Z2949 121),Z7185,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4560 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5577 u115 115) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,Z6432,Z2164,Z2164⟩,⟨Z3471,(R Z7771 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4883 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2432,Z6752,Z2432,Z2432⟩,Z3818⟩,⟨⟨Z646,Z5087,Z646,Z646⟩,⟨Z1744,(R (R Z5818 u109 109) u115 115),Z1744,Z1744⟩,⟨Z2685,Z6889,Z2685,Z2685⟩,(R Z4142 u100 100)⟩,⟨⟨Z882,(R Z5306 u115 115),Z882,Z882⟩,⟨Z1925,Z6084,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7270,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4672⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4829 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),Z5608,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2233,Z6516,Z2233,Z2233⟩,⟨Z3547,Z7808,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z392 1),Z4926,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R Z5709 u109 109),Z1461,Z1461⟩,⟨Z2489,(R Z6802 u82 82),Z2489,Z2489⟩,Z3868⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5140 u109 109),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1790,(R Z5837 u109 109),Z1790,Z1790⟩,⟨(R u126 Z2815 126),(R Z6923 u95 95),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4266 u100 100)⟩,⟨⟨Z974,(R Z5365 u109 109),Z974,Z974⟩,⟨(R Z1974 u110 110),(R Z6180 u82 82),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7437,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R (R Z4738 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4744 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,(R Z5378 u117 117),Z980,Z980⟩,⟨(R u7 Z1984 7),Z6204,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7495 u82 82),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,Z5615,Z1203,Z1203⟩,⟨Z2240,(R Z6576 u95 95),Z2240,Z2240⟩,⟨Z3568,Z7823,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z422 65),(R Z4975 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5716,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6809 u95 95),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3883⟩,⟨⟨(R u7 Z707 7),Z5148,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5846 u115 115),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u55 Z2827 55),Z6978,(R u55 Z2827 55),(R u55 Z2827 55)⟩,(R Z4296 u115 115)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4761 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1021 u92 92),(R Z5509 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2030,Z6284,Z2030,Z2030⟩,⟨Z3328,Z7586,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4850 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1224,(R Z5644 u115 115),Z1224,Z1224⟩,⟨Z2280,Z6656,Z2280,Z2280⟩,Z3651⟩,⟨⟨Z486,(R Z5008 u117 117),Z486,Z486⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R Z5763 u109 109) u115 115),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R Z2608 u82 82),(R Z6850 u95 95),(R Z2608 u82 82),(R Z2608 u82 82)⟩,(R (R Z4014 u12 12) u76 76)⟩,⟨⟨Z758,(R Z5184 u115 115),Z758,Z758⟩,⟨Z1832,Z5960,Z1832,Z1832⟩,⟨Z2916,Z7075,Z2916,Z2916⟩,Z4457⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4782 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R Z5538 u117 117),Z1079,Z1079⟩,⟨(R Z2081 u100 100),(R Z6376 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3388,Z7639,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4871 u12 12) u76 76) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R Z5665 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6726,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3756⟩,⟨⟨Z606,Z5039,Z606,Z606⟩,⟨(R u65 Z1704 65),(R Z5785 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2673,Z6872,Z2673,Z2673⟩,(R (R Z4048 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5260 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z6036,Z1894,Z1894⟩,⟨(R u121 Z2954 121),Z7220,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4814 u12 12) u76 76) u100 100),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1135 7),Z5585,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2186,(R Z6460 u95 95),Z2186,Z2186⟩,⟨Z3501,(R Z7778 u95 95),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4888 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5692 u100 100),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R Z2449 u109 109),Z6759,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3829⟩,⟨⟨Z652,Z5117,Z652,Z652⟩,⟨Z1758,(R (R Z5823 u109 109) u115 115),Z1758,Z1758⟩,⟨Z2707,Z6895,Z2707,Z2707⟩,(R Z4172 u115 115)⟩,⟨⟨(R u27 Z926 27),Z5341,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1951,(R Z6116 u82 82),Z1951,Z1951⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7294,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,(R Z4706 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4748 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z985 28),(R Z5382 u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1992 7),Z6224,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R Z7508 u82 82),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z269,(R (R (R Z4838 u12 12) u76 76) u100 100),Z269,Z269⟩,⟨Z1207,(R (R Z5627 u109 109) u115 115),Z1207,Z1207⟩,⟨Z2244,(R Z6592 u95 95),Z2244,Z2244⟩,⟨Z3589,Z7828,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z430 65),Z4984,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z5729 u109 109),Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6813,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z3980 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),Z5155,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1820,(R Z5854 u115 115),Z1820,Z1820⟩,⟨(R u55 Z2833 55),(R Z7002 u95 95),(R u55 Z2833 55),(R u55 Z2833 55)⟩,Z4371⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4765 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,Z5515,Z1044,Z1044⟩,⟨Z2047,Z6308,Z2047,Z2047⟩,⟨Z3353,(R Z7602 u95 95),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4857 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1228,(R Z5649 u117 117),Z1228,Z1228⟩,⟨(R (R Z2294 u76 76) u100 100),Z6676,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3663⟩,⟨⟨(R Z490 u76 76),(R Z5013 u109 109),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5767 u109 109),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u55 Z2619 55),(R Z6854 u95 95),(R u55 Z2619 55),(R u55 Z2619 55)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),Z5191,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1836,(R Z5976 u82 82),Z1836,Z1836⟩,⟨(R (R Z2925 u119 119) u128 128),Z7147,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4788 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5561 u109 109) u115 115),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z6396 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,Z7663,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4875 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1302 28),(R (R Z5672 u100 100) u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2402,Z6740,Z2402,Z2402⟩,Z3778⟩,⟨⟨Z620,(R Z5068 u115 115),Z620,Z620⟩,⟨Z1724,(R (R Z5792 u109 109) u117 117),Z1724,Z1724⟩,⟨Z2677,Z6878,Z2677,Z2677⟩,Z4080⟩,⟨⟨(R u65 Z851 65),(R Z5280 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6052,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u121 Z2958 121),(R Z7258 u95 95),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4634 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4821 u12 12) u76 76) u115 115),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u7 Z1143 7),(R Z5592 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,Z6476,Z2196,Z2196⟩,⟨Z3519,(R Z7788 u95 95),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4893 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 (R u27 Z1401 27) 28),(R (R (R Z5698 u100 100) u115 115) u117 117),(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R Z2453 u109 109),(R Z6779 u82 82),(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3854⟩,⟨⟨Z657,(R Z5127 u100 100),Z657,Z657⟩,⟨(R Z1762 u100 100),(R (R Z5830 u109 109) u115 115),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2716 u100 100) u115 115),Z6899,(R (R Z2716 u100 100) u115 115),(R (R Z2716 u100 100) u115 115)⟩,Z4188⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R Z5348 u117 117),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨Z1957,(R Z6136 u95 95),Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z7330,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4752 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R Z5394 u109 109),Z993,Z993⟩,⟨(R u55 (R u7 Z1997 7) 55),Z6244,(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R (R (R Z3259 u95 95) u119 119) u128 128),(R Z7542 u82 82),(R (R (R Z3259 u95 95) u119 119) u128 128),(R (R (R Z3259 u95 95) u119 119) u128 128)⟩⟩,⟨⟨Z292,(R (R (R Z4842 u12 12) u76 76) u100 100),Z292,Z292⟩,⟨Z1213,(R Z5631 u109 109),Z1213,Z1213⟩,⟨Z2250,Z6612,Z2250,Z2250⟩,⟨Z3613,Z7844,Z3613,Z3613⟩⟩,⟨⟨Z459,(R (R Z4994 u100 100) u109 109),Z459,Z459⟩,⟨Z1569,Z5735,Z1569,Z1569⟩,⟨Z2576,Z6821,Z2576,Z2576⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),(R Z5171 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1824,(R (R Z5864 u115 115) u117 117),Z1824,Z1824⟩,⟨(R u55 Z2839 55),Z7017,(R u55 Z2839 55),(R u55 Z2839 55)⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,Z5519,Z1054,Z1054⟩,⟨Z2055,Z6328,Z2055,Z2055⟩,⟨Z3373,Z7608,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4862 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1233,(R Z5654 u100 100),Z1233,Z1233⟩,⟨Z2310,Z6704,Z2310,Z2310⟩,Z3690⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5020,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u1 Z1672 1),(R Z5775 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2637,Z6859,Z2637,Z2637⟩,(R (R (R Z4030 u12 12) u76 76) u115 115)⟩,⟨⟨Z798,Z5222,Z798,Z798⟩,⟨Z1844,(R Z5996 u95 95),Z1844,Z1844⟩,⟨(R Z2930 u128 128),Z7158,(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4792 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R Z5565 u109 109),Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z6420,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3449,Z7708,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R Z5679 u100 100),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2423,Z6745,Z2423,Z2423⟩,Z3784⟩,⟨⟨Z626,Z5081,Z626,Z626⟩,⟨Z1735,Z5800,Z1735,Z1735⟩,⟨Z2682,Z6886,Z2682,Z2682⟩,Z4116⟩,⟨⟨Z868,(R Z5291 u109 109),Z868,Z868⟩,⟨(R (R Z1922 u109 109) u117 117),Z6072,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z7265,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4646 u109 109)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4826 u12 12) u76 76) u100 100),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5605,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2220,(R Z6500 u95 95),Z2220,Z2220⟩,⟨Z3534,Z7800,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1409 28),(R (R Z5702 u100 100) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2463,(R Z6798 u82 82),Z2463,Z2463⟩,Z3861⟩,⟨⟨Z680,(R (R Z5133 u100 100) u115 115),Z680,Z680⟩,⟨Z1779,(R (R Z5834 u109 109) u117 117),Z1779,Z1779⟩,⟨(R u126 Z2809 126),(R Z6918 u82 82),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4240 u117 117)⟩,⟨⟨Z971,(R (R Z5358 u100 100) u115 115),Z971,Z971⟩,⟨Z1969,Z6160,Z1969,Z1969⟩,⟨(R u121 Z3047 121),Z7393,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4733 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4757 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1015,Z5401,Z1015,Z1015⟩,⟨(R u71 Z2016 71),Z6264,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3321,(R Z7557 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z296,(R (R (R Z4846 u12 12) u76 76) u100 100),Z296,Z296⟩,⟨Z1220,(R Z5638 u115 115),Z1220,Z1220⟩,⟨Z2259,Z6636,Z2259,Z2259⟩,Z3642⟩,⟨⟨Z476,(R Z5000 u100 100),Z476,Z476⟩,⟨(R u28 Z1611 28),(R Z5753 u109 109),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6832,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z5178 u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,(R Z5869 u117 117),Z1828,Z1828⟩,⟨(R u55 Z2884 55),Z7055,(R u55 Z2884 55),(R u55 Z2884 55)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4777 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1074 u117 117),(R (R Z5528 u100 100) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2071,(R Z6356 u82 82),Z2071,Z2071⟩,⟨Z3382,Z7621,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4866 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5658 u100 100) u115 115),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6722 u95 95),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3713⟩,⟨⟨(R Z545 u91 91),(R (R Z5032 u109 109) u117 117),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u65 Z1695 65),(R Z5781 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2669,Z6865,Z2669,Z2669⟩,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5243 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1879,Z6016,Z1879,Z1879⟩,⟨(R u121 Z2950 121),(R Z7188 u82 82),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4564⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4796 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5578 u115 115),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2171,Z6436,Z2171,Z2171⟩,⟨Z3472,(R Z7772 u95 95),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4884 u12 12) u76 76) u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R (R Z5685 u100 100) u109 109),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2433,(R Z6755 u95 95),Z2433,Z2433⟩,Z3823⟩,⟨⟨(R Z647 u109 109),Z5102,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1746,(R (R Z5819 u109 109) u117 117),Z1746,Z1746⟩,⟨Z2686,Z6890,Z2686,Z2686⟩,(R Z4144 u100 100)⟩,⟨⟨Z884,(R Z5307 u117 117),Z884,Z884⟩,⟨(R u46 Z1926 46),Z6092,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7274,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4684⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4830 u12 12) u76 76) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z5609 u109 109),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z2236,Z6520,Z2236,Z2236⟩,⟨Z3548,Z7809,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z398 1),(R Z4929 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5710,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2498,(R Z6803 u82 82),Z2498,Z2498⟩,Z3875⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5141,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1791,(R Z5838 u115 115),Z1791,Z1791⟩,⟨(R u126 Z2816 126),(R Z6932 u82 82),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4268 u100 100)⟩,⟨⟨(R u28 Z975 28),Z5371,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1975 u110 110),Z6184,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3105,Z7469,Z3105,Z3105⟩,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4745 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z981 28),Z5379,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1986 7),Z6208,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7496 u82 82),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z247,(R (R Z4835 u12 12) u76 76),Z247,Z247⟩,⟨Z1204,Z5616,Z1204,Z1204⟩,⟨Z2241,(R Z6580 u95 95),Z2241,Z2241⟩,⟨Z3570,Z7824,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z424 65),Z4976,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5725 u109 109),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u57 Z2509 57),Z6810,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5149 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5847 u117 117),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u55 Z2828 55),(R Z6983 u95 95),(R u55 Z2828 55),(R u55 Z2828 55)⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4762 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1022 u82 82) u92 92),Z5511,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z2041,(R Z6296 u82 82),Z2041,Z2041⟩,⟨Z3335,(R Z7598 u95 95),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1225,(R Z5646 u115 115),Z1225,Z1225⟩,⟨(R (R Z2290 u76 76) u100 100),Z6660,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3653⟩,⟨⟨(R Z487 u76 76),Z5009,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R Z5764 u109 109) u117 117),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2610 u82 82),(R Z6851 u95 95),(R Z2610 u82 82),(R Z2610 u82 82)⟩,(R (R Z4016 u12 12) u76 76)⟩,⟨⟨Z774,(R Z5185 u115 115),Z774,Z774⟩,⟨Z1833,Z5964,Z1833,Z1833⟩,⟨Z2917,Z7076,Z2917,Z2917⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4783 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,Z5541,Z1082,Z1082⟩,⟨(R Z2082 u100 100),(R Z6380 u82 82),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3390,(R Z7657 u95 95),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R Z5666 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6731,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3763⟩,⟨⟨Z609,Z5040,Z609,Z609⟩,⟨Z1706,Z5787,Z1706,Z1706⟩,⟨Z2674,Z6874,Z2674,Z2674⟩,Z4056⟩,⟨⟨(R u1 Z817 1),(R Z5273 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,Z6040,Z1895,Z1895⟩,⟨(R u121 Z2955 121),Z7221,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4630 u109 109) u115 115)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4816 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),Z5586,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2187 u110 110),Z6464,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3505,(R Z7779 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4889 u12 12) u76 76) u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R u27 Z1396 27) 28),(R (R Z5693 u100 100) u115 115),(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R Z2450 u109 109),Z6760,(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3830⟩,⟨⟨Z653,(R Z5119 u109 109),Z653,Z653⟩,⟨(R Z1759 u100 100),(R (R Z5824 u109 109) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2710,Z6896,Z2710,Z2710⟩,(R Z4176 u117 117)⟩,⟨⟨Z940,Z5342,Z940,Z940⟩,⟨Z1953,Z6120,Z1953,Z1953⟩,⟨(R u57 Z3029 57),(R Z7298 u95 95),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4707 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4749 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z987 28),(R Z5390 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6228,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨Z3211,(R (R Z7513 u82 82) u95 95),Z3211,Z3211⟩⟩,⟨⟨Z270,(R (R (R Z4839 u12 12) u76 76) u100 100),Z270,Z270⟩,⟨Z1209,(R (R Z5628 u109 109) u117 117),Z1209,Z1209⟩,⟨Z2245,(R Z6596 u95 95),Z2245,Z2245⟩,⟨Z3591,Z7834,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z431 65),Z4990,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1558 27),(R Z5730 u109 109),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2542 121),Z6814,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),Z5156,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1821,(R Z5855 u115 115),Z1821,Z1821⟩,⟨(R u55 Z2834 55),(R Z7004 u95 95),(R u55 Z2834 55),(R u55 Z2834 55)⟩,Z4377⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4766 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R Z5516 u115 115),Z1046,Z1046⟩,⟨Z2052,(R Z6316 u95 95),Z2052,Z2052⟩,⟨Z3355,(R Z7603 u95 95),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4859 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1229,Z5651,Z1229,Z1229⟩,⟨(R u46 Z2297 46),Z6680,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3665⟩,⟨⟨(R Z492 u76 76),Z5014,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1659,(R Z5770 u117 117),Z1659,Z1659⟩,⟨(R u55 Z2620 55),Z6856,(R u55 Z2620 55),(R u55 Z2620 55)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z787,Z5192,Z787,Z787⟩,⟨Z1837,Z5980,Z1837,Z1837⟩,⟨(R (R Z2926 u119 119) u128 128),Z7148,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩,(R (R Z4496 u100 100) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4789 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5562 u109 109) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),Z6404,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3443,Z7665,Z3443,Z3443⟩⟩,⟨⟨Z334,(R (R (R Z4876 u12 12) u76 76) u109 109),Z334,Z334⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5673 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2404,Z6741,Z2404,Z2404⟩,Z3780⟩,⟨⟨Z621,(R Z5069 u117 117),Z621,Z621⟩,⟨Z1726,(R Z5793 u109 109),Z1726,Z1726⟩,⟨Z2678,Z6879,Z2678,Z2678⟩,(R Z4092 u109 109)⟩,⟨⟨(R u65 Z853 65),Z5284,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1919 u109 109),Z6056,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2959 121),(R Z7259 u95 95),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4822 u12 12) u76 76) u117 117),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5597 u100 100),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2198,Z6480,Z2198,Z2198⟩,⟨Z3521,(R Z7789 u95 95),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4895 u12 12) u76 76) u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 (R u27 Z1403 27) 28),(R (R Z5699 u100 100) u115 115),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2454,Z6786,Z2454,Z2454⟩,Z3858⟩,⟨⟨Z663,(R Z5128 u100 100),Z663,Z663⟩,⟨(R Z1764 u100 100),(R (R Z5831 u109 109) u115 115),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2717 u100 100) u115 115),Z6901,(R (R Z2717 u100 100) u115 115),(R (R Z2717 u100 100) u115 115)⟩,Z4201⟩,⟨⟨(R (R Z968 u91 91) u115 115),Z5351,(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨Z1962,Z6140,Z1962,Z1962⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7334 u95 95),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,(R Z4720 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4754 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R Z5395 u109 109),Z1002,Z1002⟩,⟨(R u71 Z2007 71),Z6248,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z7547 u82 82),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z293,(R (R (R Z4843 u12 12) u76 76) u100 100),Z293,Z293⟩,⟨Z1215,(R Z5633 u115 115),Z1215,Z1215⟩,⟨Z2253,Z6616,Z2253,Z2253⟩,⟨Z3620,Z7849,Z3620,Z3620⟩⟩,⟨⟨(R Z462 u12 12),(R Z4995 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u27 Z1572 27),Z5736,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6822,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5174 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1825,(R Z5866 u115 115),Z1825,Z1825⟩,⟨(R u55 Z2849 55),Z7032,(R u55 Z2849 55),(R u55 Z2849 55)⟩,Z4396⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4774 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1060,Z5520,Z1060,Z1060⟩,⟨Z2058,Z6332,Z2058,Z2058⟩,⟨Z3375,Z7610,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4863 u12 12) u76 76) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R (R Z5655 u100 100) u109 109),Z1235,Z1235⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6713,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3691⟩,⟨⟨(R Z541 u76 76),(R Z5029 u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1689 65),Z5777,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6860,Z2666,Z2666⟩,(R (R (R Z4031 u12 12) u76 76) u115 115)⟩,⟨⟨Z799,(R Z5231 u117 117),Z799,Z799⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7173,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4528⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4793 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5571,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2136,Z6424,Z2136,Z2136⟩,⟨Z3469,Z7714,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 (R u27 Z1343 27) 28),(R (R Z5680 u100 100) u109 109),(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨Z2425,(R Z6750 u82 82),Z2425,Z2425⟩,Z3789⟩,⟨⟨Z628,(R Z5083 u115 115),Z628,Z628⟩,⟨Z1737,(R Z5810 u115 115),Z1737,Z1737⟩,⟨Z2683,(R Z6887 u82 82),Z2683,Z2683⟩,Z4136⟩,⟨⟨Z877,(R Z5293 u115 115),Z877,Z877⟩,⟨(R (R Z1923 u109 109) u117 117),Z6076,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2963 121),Z7267,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4827 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z5606,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2222,Z6508,Z2222,Z2222⟩,⟨Z3545,Z7801,Z3545,Z3545⟩⟩,⟨⟨Z387,(R (R Z4901 u12 12) u76 76),Z387,Z387⟩,⟨(R u28 Z1412 28),(R (R Z5704 u100 100) u117 117),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2485,(R Z6799 u82 82),Z2485,Z2485⟩,Z3862⟩,⟨⟨Z683,(R Z5136 u100 100),Z683,Z683⟩,⟨Z1787,(R Z5835 u109 109),Z1787,Z1787⟩,⟨(R u126 Z2812 126),Z6919,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4252⟩,⟨⟨(R u28 Z972 28),(R Z5360 u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1971 u110 110),Z6172,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3056 121),(R Z7404 u82 82),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R Z4734 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4758 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z5409 u115 115),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R u71 Z2018 71),Z6268,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3322,(R Z7562 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z297,(R (R (R Z4847 u12 12) u76 76) u100 100),Z297,Z297⟩,⟨Z1221,(R Z5639 u117 117),Z1221,Z1221⟩,⟨Z2269,Z6640,Z2269,Z2269⟩,Z3644⟩,⟨⟨Z483,Z5002,Z483,Z483⟩,⟨(R u28 Z1612 28),Z5754,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6837,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R u71 Z746 71),Z5180,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,(R Z5871 u117 117),Z1829,Z1829⟩,⟨(R u55 Z2885 55),(R Z7059 u95 95),(R u55 Z2885 55),(R u55 Z2885 55)⟩,(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4779 u12 12) u76 76) u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1075 u117 117),(R Z5531 u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2077 u100 100),(R Z6360 u82 82),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3384,Z7623,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4867 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1268 121),(R (R Z5659 u100 100) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6723,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3719⟩,⟨⟨Z599,(R Z5033 u109 109),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z5782 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,Z6866,Z2670,Z2670⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z5246,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1885,Z6020,Z1885,Z1885⟩,⟨(R u121 Z2951 121),(R Z7207 u82 82),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4595⟩⟩,⟨⟨⟨Z141,(R (R Z4797 u12 12) u76 76),Z141,Z141⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5580 u115 115),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2177,Z6440,Z2177,Z2177⟩,⟨Z3488,(R Z7773 u95 95),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u27 Z1352 27),(R (R Z5686 u100 100) u109 109),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2435,Z6756,Z2435,Z2435⟩,Z3824⟩,⟨⟨(R Z649 u109 109),(R Z5111 u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1755,(R Z5820 u109 109),Z1755,Z1755⟩,⟨Z2689,(R Z6892 u95 95),Z2689,Z2689⟩,Z4156⟩,⟨⟨Z885,(R Z5309 u117 117),Z885,Z885⟩,⟨Z1928,Z6104,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7283,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4696 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4831 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z5612 u115 115),Z1182,Z1182⟩,⟨Z2237,Z6524,Z2237,Z2237⟩,⟨Z3550,Z7810,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z415 65),(R Z4933 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5712 u115 115),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6804 u82 82),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3880⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5142,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1802,Z5841,Z1802,Z1802⟩,⟨(R u126 Z2818 126),(R Z6937 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4272⟩,⟨⟨Z976,Z5373,Z976,Z976⟩,⟨(R Z1976 u110 110),Z6188,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7484,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R (R Z4740 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4746 u12 12) u76 76) u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z982,Z5380,Z982,Z982⟩,⟨(R u55 (R u7 Z1987 7) 55),Z6212,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7498 u82 82),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z267,(R (R Z4836 u12 12) u76 76),Z267,Z267⟩,⟨Z1205,Z5624,Z1205,Z1205⟩,⟨Z2242,(R Z6584 u95 95),Z2242,Z2242⟩,⟨Z3583,Z7825,Z3583,Z3583⟩⟩,⟨⟨(R u65 Z427 65),Z4978,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1498 u94 94),(R (R Z5727 u109 109) u115 115),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2512 57),Z6811,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z5151,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u115 115),(R Z5848 u117 117),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u55 Z2829 55),Z6988,(R u55 Z2829 55),(R u55 Z2829 55)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4763 u12 12) u76 76) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5512,Z1023,Z1023⟩,⟨Z2042,Z6300,Z2042,Z2042⟩,⟨Z3351,(R Z7599 u95 95),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4852 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1226,(R Z5647 u117 117),Z1226,Z1226⟩,⟨(R (R Z2292 u76 76) u100 100),Z6664,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3658⟩,⟨⟨(R Z488 u76 76),Z5010,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z5765 u109 109),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R Z2611 u82 82),(R Z6852 u95 95),(R Z2611 u82 82),(R Z2611 u82 82)⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩,⟨⟨(R Z779 u12 12),(R Z5189 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1834,Z5968,Z1834,Z1834⟩,⟨Z2920,Z7100,Z2920,Z2920⟩,Z4467⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4786 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,Z5550,Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R Z6384 u82 82),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3415,(R Z7658 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4873 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1288,(R Z5669 u100 100),Z1288,Z1288⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6733,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3775⟩,⟨⟨Z615,(R (R Z5047 u115 115) u117 117),Z615,Z615⟩,⟨Z1712,Z5788,Z1712,Z1712⟩,⟨Z2675,Z6875,Z2675,Z2675⟩,Z4068⟩,⟨⟨(R u1 Z823 1),Z5274,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z6044,Z1897,Z1897⟩,⟨(R u121 Z2956 121),Z7224,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4631 u109 109) u115 115)⟩⟩,⟨⟨⟨Z164,(R (R (R Z4818 u12 12) u76 76) u109 109),Z164,Z164⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z5588 u100 100),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R Z2188 u110 110),Z6468,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3515,(R Z7780 u95 95),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4891 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R u27 Z1398 27) 28),(R Z5695 u100 100),(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R Z2451 u109 109),Z6762,(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3833⟩,⟨⟨Z654,Z5120,Z654,Z654⟩,⟨(R Z1760 u100 100),(R (R (R Z5828 u109 109) u115 115) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2713 u100 100) u115 115),Z6897,(R (R Z2713 u100 100) u115 115),(R (R Z2713 u100 100) u115 115)⟩,Z4180⟩,⟨⟨(R Z964 u91 91),(R Z5344 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1954,Z6124,Z1954,Z1954⟩,⟨(R u57 Z3030 57),Z7320,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4708 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4750 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z988 28),(R (R Z5392 u109 109) u115 115),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1995 7),Z6236,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u55 Z3231 55),(R Z7518 u82 82),(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨Z288,(R (R (R Z4840 u12 12) u76 76) u100 100),Z288,Z288⟩,⟨Z1210,(R Z5629 u109 109),Z1210,Z1210⟩,⟨Z2247,Z6604,Z2247,Z2247⟩,⟨Z3609,Z7838,Z3609,Z3609⟩⟩,⟨⟨Z436,(R Z4991 u100 100),Z436,Z436⟩,⟨(R u27 Z1560 27),(R Z5731 u109 109),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R Z2556 u115 115) u117 117),Z6816,(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5157 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1822,Z5860,Z1822,Z1822⟩,⟨(R u55 Z2836 55),(R Z7006 u95 95),(R u55 Z2836 55),(R u55 Z2836 55)⟩,(R Z4389 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4767 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1047,(R Z5517 u117 117),Z1047,Z1047⟩,⟨Z2053,Z6320,Z2053,Z2053⟩,⟨Z3359,Z7605,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1231,Z5652,Z1231,Z1231⟩,⟨(R u46 Z2299 46),Z6684,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3670⟩,⟨⟨Z493,(R Z5016 u115 115),Z493,Z493⟩,⟨(R u1 Z1663 1),Z5772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6857,Z2623,Z2623⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z788,Z5198,Z788,Z788⟩,⟨Z1838,Z5984,Z1838,Z1838⟩,⟨(R (R Z2928 u119 119) u128 128),Z7153,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩,(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4790 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5563 u109 109),Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6408,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3445,Z7669,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4878 u12 12) u76 76) u109 109) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R Z5675 u100 100) u115 115),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2407,Z6742,Z2407,Z2407⟩,Z3782⟩,⟨⟨Z623,Z5078,Z623,Z623⟩,⟨Z1729,(R Z5795 u109 109),Z1729,Z1729⟩,⟨Z2680,Z6884,Z2680,Z2680⟩,Z4096⟩,⟨⟨(R u65 Z854 65),(R (R Z5287 u109 109) u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),Z6060,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),(R Z7262 u95 95),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4824 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1146 7),Z5598,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z6484,Z2207,Z2207⟩,⟨Z3524,Z7798,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4897 u12 12) u76 76) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1405 28),(R (R Z5700 u100 100) u115 115),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u46 Z2456 46),(R Z6793 u82 82),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3859⟩,⟨⟨(R u46 Z667 46),(R (R Z5130 u100 100) u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1765,(R (R Z5832 u109 109) u117 117),Z1765,Z1765⟩,⟨(R Z2718 u100 100),(R Z6908 u95 95),(R Z2718 u100 100),(R Z2718 u100 100)⟩,Z4216⟩,⟨⟨(R (R Z969 u91 91) u115 115),(R (R Z5355 u100 100) u109 109),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1963,Z6144,Z1963,Z1963⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z7367 u95 95),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4755 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R Z5396 u109 109),Z1003,Z1003⟩,⟨(R u71 Z2010 71),Z6252,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3318,(R Z7548 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z294,(R (R (R (R Z4844 u12 12) u76 76) u100 100) u115 115),Z294,Z294⟩,⟨Z1217,Z5635,Z1217,Z1217⟩,⟨Z2254,Z6620,Z2254,Z2254⟩,Z3632⟩,⟨⟨Z472,(R Z4996 u100 100),Z472,Z472⟩,⟨Z1577,(R Z5739 u117 117),Z1577,Z1577⟩,⟨(R (R Z2582 u54 54) u58 58),Z6824,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),Z5175,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1826,(R Z5867 u115 115),Z1826,Z1826⟩,⟨(R u55 Z2850 55),Z7037,(R u55 Z2850 55),(R u55 Z2850 55)⟩,(R Z4402 u115 115)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4775 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R Z5521 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2064,Z6340,Z2064,Z2064⟩,⟨Z3376,Z7613,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5656 u100 100),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6717 u82 82),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3696⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z5030 u109 109),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u65 Z1692 65),(R (R Z5779 u115 115) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,Z6861,Z2667,Z2667⟩,(R (R (R Z4032 u12 12) u76 76) u115 115)⟩,⟨⟨Z800,Z5237,Z800,Z800⟩,⟨Z1876,Z6008,Z1876,Z1876⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7179 u95 95),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4541⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4794 u12 12) u76 76) u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5576,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z2160 u58 58),Z6428,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3470,(R Z7769 u95 95),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4882 u12 12) u76 76) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R (R (R Z5682 u100 100) u109 109) u115 115),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2427,Z6751,Z2427,Z2427⟩,Z3799⟩,⟨⟨Z631,(R Z5084 u117 117),Z631,Z631⟩,⟨Z1743,Z5815,Z1743,Z1743⟩,⟨Z2684,Z6888,Z2684,Z2684⟩,Z4140⟩,⟨⟨Z879,(R Z5304 u115 115),Z879,Z879⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨(R u121 Z2964 121),Z7268,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4668⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4828 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z5607,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,Z6512,Z2224,Z2224⟩,⟨Z3546,Z7806,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4903 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5705 u100 100),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2487,(R Z6801 u82 82),Z2487,Z2487⟩,Z3866⟩,⟨⟨Z689,Z5138,Z689,Z689⟩,⟨Z1788,(R Z5836 u109 109),Z1788,Z1788⟩,⟨(R u126 Z2813 126),Z6920,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4262⟩,⟨⟨Z973,Z5363,Z973,Z973⟩,⟨(R Z1972 u110 110),Z6176,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3071,(R Z7408 u82 82),Z3071,Z3071⟩,(R (R Z4735 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4759 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z5413 u117 117),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R u71 Z2021 71),Z6272,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,(R Z7569 u95 95),Z3325,Z3325⟩⟩,⟨⟨Z298,(R (R (R Z4848 u12 12) u76 76) u100 100),Z298,Z298⟩,⟨Z1222,Z5642,Z1222,Z1222⟩,⟨Z2271,Z6644,Z2271,Z2271⟩,Z3645⟩,⟨⟨Z484,Z5005,Z484,Z484⟩,⟨Z1614,Z5758,Z1614,Z1614⟩,⟨Z2598,(R Z6848 u95 95),Z2598,Z2598⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),Z5181,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,Z5872,Z1830,Z1830⟩,⟨(R u55 Z2888 55),(R Z7068 u82 82),(R u55 Z2888 55),(R u55 Z2888 55)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5534 u109 109),Z1076,Z1076⟩,⟨(R Z2078 u100 100),(R (R Z6368 u82 82) u95 95),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3385,Z7625,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),(R Z5662 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6724,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3753⟩,⟨⟨Z602,(R Z5034 u109 109),Z602,Z602⟩,⟨(R u65 Z1700 65),(R Z5783 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z6867,Z2671,Z2671⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R (R Z5253 u100 100) u115 115),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1888,Z6024,Z1888,Z1888⟩,⟨(R u121 Z2952 121),Z7215,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4603 u115 115)⟩⟩,⟨⟨⟨Z157,(R (R Z4798 u12 12) u76 76),Z157,Z157⟩,⟨Z1129,(R Z5581 u117 117),Z1129,Z1129⟩,⟨(R Z2183 u110 110),Z6444,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3496,(R Z7774 u95 95),Z3496,Z3496⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4886 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u27 Z1358 27),(R Z5687 u100 100),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2437,Z6757,Z2437,Z2437⟩,Z3827⟩,⟨⟨(R Z650 u109 109),Z5114,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1756,(R Z5821 u109 109),Z1756,Z1756⟩,⟨Z2703,Z6893,Z2703,Z2703⟩,(R Z4160 u109 109)⟩,⟨⟨Z888,(R Z5332 u109 109),Z888,Z888⟩,⟨Z1931,Z6108,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7285,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4700 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4832 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1195,(R Z5613 u117 117),Z1195,Z1195⟩,⟨Z2238,Z6528,Z2238,Z2238⟩,⟨Z3551,Z7812,Z3551,Z3551⟩⟩,⟨⟨(R u65 Z418 65),Z4968,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5713 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6806,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3881⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5145,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1813 u100 100),(R Z5844 u115 115),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2821 u117 117),(R (R Z6950 u82 82) u95 95),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4284 u109 109)⟩,⟨⟨(R u28 Z978 28),(R Z5374 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1977,Z6192,Z1977,Z1977⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z7489 u82 82),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R Z4741 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27236 ok27236)
