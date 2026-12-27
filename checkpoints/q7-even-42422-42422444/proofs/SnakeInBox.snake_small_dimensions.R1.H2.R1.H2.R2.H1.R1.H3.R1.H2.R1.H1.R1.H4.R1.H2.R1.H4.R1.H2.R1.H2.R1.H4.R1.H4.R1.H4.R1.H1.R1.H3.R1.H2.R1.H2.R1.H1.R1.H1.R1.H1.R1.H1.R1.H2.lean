import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32625 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105565598990343) (lf 7305793459875714990136) (lf 90117)) (node (lf 126455515504774) (lf 8486340042399976734772) (lf 126455515504774) (lf 126455515504774)) (node (lf 121510062301387) (lf 1103483073171226636) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224480056518695862450) (lf 999917870841004040) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 80999653353768227677749252) (lf 2031755) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 1026938369496236086) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 138003205521440) (lf 14430134467) (lf 14430134467)) (node (lf 3522841) (lf 828746997589819412) (lf 3522841) (lf 3522841))) (node (node (lf 5704687637) (lf 8486466129995403804700) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371814629402) (lf 1117009269242888264) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117015867454554312) (lf 1130525565414785092) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3457353) (lf 8191048005539336503318) (lf 3457353) (lf 3457353))) (node (node (lf 2214846491) (lf 737320) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 1117018066275565654) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911075) (lf 909811792090447880) (lf 16040911075) (lf 16040911075)) (node (lf 105563586387996) (lf 1071950177184858144) (lf 105563586387996) (lf 105563586387996)))) (node (node (node (lf 1138823) (lf 13422362635) (lf 7305793463174249873470) (lf 1138823)) (node (lf 1400875) (lf 1008923976355463220) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 138001057775636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16711884985) (lf 999876089398591500) (lf 16711884985) (lf 16711884985))) (node (node (lf 253963) (lf 8486276978811053899804) (lf 253963) (lf 253963)) (node (lf 11215841098488869093392) (lf 868406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269854716100) (lf 1130504672680280102) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3309861) (lf 747687700647411732) (lf 3309861) (lf 3309861))) (node (node (lf 5972877333) (lf 11543085096) (lf 5972877333) (lf 5972877333)) (node (lf 105565935583390) (lf 16644636744) (lf 105565935583390) (lf 105565935583390)) (node (lf 6376087583) (lf 1130534363252768862) (lf 6376087583) (lf 6376087583)) (node (lf 3359063) (lf 6494001593950499291158) (lf 3359063) (lf 3359063))) (node (node (lf 999903581552459926) (lf 98967589650476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 1035953273654001764) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711983305) (lf 792723697592205320) (lf 16711983305) (lf 16711983305)) (node (lf 9060139048) (lf 6789149506826970382372) (lf 9060139048) (lf 9060139048)))) (node (node (node (lf 2483134469) (lf 117657073041494) (lf 8781587036667273412678) (lf 2483134469)) (node (lf 1417261) (lf 16644472884) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1130507970141470742) (lf 14966989007) (lf 14966989007)) (node (lf 3195139) (lf 972854491231813644) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 963856087936057372) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 8486421110491804434490) (lf 12550824099) (lf 12550824099)) (node (lf 135804653084887) (lf 1130522265135022122) (lf 135804653084887) (lf 135804653084887)) (node (lf 3457325) (lf 1071947978161569812) (lf 3457325) (lf 3457325))) (node (node (lf 10330573028832359645192) (lf 442408) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 15235326147) (lf 16644669516) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062288) (lf 93461307097096) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506533) (lf 8191210135125922136086) (lf 3506533) (lf 3506533))) (node (node (lf 15235113123) (lf 900814489514475564) (lf 15235113123) (lf 15235113123)) (node (lf 14027399367) (lf 137998775795720) (lf 14027399367) (lf 14027399367)) (node (lf 61030076833871) (lf 828759092217905160) (lf 61030076833871) (lf 61030076833871)) (node (lf 11543085067) (lf 7969885242734605287460) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 1630343) (lf 1835019) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1572918) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 1130514567479771162) (lf 123709085573321) (lf 123709085573321)) (node (lf 3244301) (lf 82465519747092) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 7822320292945868685340) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 13423345736) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 1130512370469748792) (lf 5973401685) (lf 5973401685)) (node (lf 3391803) (lf 909834881834975252) (lf 3391803) (lf 3391803))) (node (node (lf 837756402579759242) (lf 1026930672914726952) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125908377182403) (lf 126458065109076) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 792716001010696200) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391859) (lf 7010591495007622332442) (lf 3391859) (lf 3391859))) (node (node (lf 125906229436549) (lf 15033794604) (lf 125906229436549) (lf 125906229436549)) (node (lf 113813212455107) (lf 138002265882632) (lf 113813212455107) (lf 113813212455107)) (node (lf 1666396739890462770) (lf 972881979022753800) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 12080021515) (lf 7969786166841337839658) (lf 12080021515) (lf 12080021515))))) (node (node (node (node (lf 548871) (lf 123157785698362) (lf 8191237175415384080440) (lf 548871)) (node (lf 22542605918217) (lf 8412616116499787612212) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886871749) (lf 1130517865075179532) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007221) (lf 76967961591820) (lf 2007221) (lf 2007221))) (node (node (lf 95118293082253) (lf 123155771621404) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 136353803845686) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 1130496975964553252) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277083) (lf 999883785980035092) (lf 3277083) (lf 3277083))) (node (node (lf 3691241495) (lf 136349911564316) (lf 3691241495) (lf 3691241495)) (node (lf 1126004372998078634) (lf 1117010368754532424) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1558297154224209946) (lf 1130522267014070342) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375437) (lf 855766396733489174) (lf 3375437) (lf 3375437))) (node (node (lf 2080595991) (lf 1835048) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 16644751446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911047) (lf 91262015504392) (lf 16040911047) (lf 16040911047)) (node (lf 954848892238331932) (lf 891813885987192864) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1204363) (lf 13690830859) (lf 7674737351848366751806) (lf 1204363)) (node (lf 32438747488291) (lf 123157382643764) (lf 32438747488291) (lf 32438747488291)) (node (lf 5436465227) (lf 138002265882644) (lf 5436465227) (lf 5436465227)) (node (lf 2056413) (lf 6493929530858903093260) (lf 2056413) (lf 2056413))) (node (node (lf 647215) (lf 810733698457960476) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 918839889582719034) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775720983) (lf 1130514568285077542) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 855774093314916372) (lf 3260711) (lf 3260711))) (node (node (lf 3825393673) (lf 954862082686615592) (lf 3825393673) (lf 3825393673)) (node (lf 106115691389105) (lf 1117009269511323724) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269340878) (lf 76967961526280) (lf 123160269340878) (lf 123160269340878)) (node (lf 3490135) (lf 7453250300183650320406) (lf 3490135) (lf 3490135))) (node (node (lf 2885984291) (lf 963864884029079596) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 2031840) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644866248) (lf 909817289648668680) (lf 16644866248) (lf 16644866248)) (node (lf 117656804573224) (lf 7453250307880231714852) (lf 117656804573224) (lf 117656804573224)))) (node (node (node (lf 4630814725) (lf 1035945571099918422) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 1035930175722176566) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1130514567211335702) (lf 16040714443) (lf 16040714443)) (node (lf 3285391) (lf 7231889365801174908940) (lf 3285391) (lf 3285391))) (node (node (lf 7600842271574581133446) (lf 85769020948508) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387139475112869924) (lf 123157785296954) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122609976631495) (lf 1130507971886301232) (lf 122609976631495) (lf 122609976631495)) (node (lf 3309873) (lf 999895880608120852) (lf 3309873) (lf 3309873))) (node (node (lf 50031738724379) (lf 1035930175722176552) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 963886875604074580) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 107756703088648) (lf 7181475939) (lf 7181475939)) (node (lf 3424615) (lf 7969876227838769135638) (lf 3424615) (lf 3424615))) (node (node (lf 55528357437477) (lf 954857686116761644) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564335817) (lf 134701180551176) (lf 14564335817) (lf 14564335817)) (node (lf 13503516619794991923246) (lf 1071953475719790600) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 837768496066019380) (lf 6789194543922755797030) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 79791760605864921497911300) (lf 16644833419) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907596) (lf 13422362678) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008921229322191048) (lf 137999715434528) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3162383) (lf 792716001010696212) (lf 3162383) (lf 3162383))) (node (node (lf 1812111379) (lf 109961632350236) (lf 1812111379) (lf 1812111379)) (node (lf 1515577) (lf 14362869846) (lf 1515577) (lf 1515577)) (node (lf 119311441764553) (lf 1130525564609478712) (lf 119311441764553) (lf 119311441764553)) (node (lf 3277119) (lf 909835981346619412) (lf 3277119) (lf 3277119))) (node (node (lf 18143888236565) (lf 1026932871938015272) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111478853765) (lf 123159664345174) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789605) (lf 891795194289242120) (lf 15369789605) (lf 15369789605)) (node (lf 3252619) (lf 8191210137324945391642) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682161262724) (lf 11543593004) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 113263389532298) (lf 138003608223752) (lf 113263389532298) (lf 113263389532298)) (node (lf 2007251) (lf 936856480001851400) (lf 2007251) (lf 2007251)) (node (lf 109960223064118) (lf 7969822198936891752496) (lf 109960223064118) (lf 109960223064118))))) (node (node (node (node (lf 548883) (lf 12483387450) (lf 8191246182614638837816) (lf 548883)) (node (lf 31339370061861) (lf 7896161325630509187124) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912724033677) (lf 137999044263956) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798679) (lf 792710503452540940) (lf 7986798679) (lf 7986798679))) (node (node (lf 112711552966797) (lf 6641602571436743295004) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 737334) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 1130507971080994852) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3490077) (lf 96760244731924) (lf 3490077) (lf 3490077))) (node (node (lf 86871553228934) (lf 126454307012636) (lf 86871553228934) (lf 86871553228934)) (node (lf 9224227823600260169882) (lf 136352864354376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304989) (lf 1103500669518282826) (lf 15101304989) (lf 15101304989)) (node (lf 3211601) (lf 972859988789952534) (lf 3211601) (lf 3211601))) (node (node (lf 6375596055) (lf 15435874344) (lf 6375596055) (lf 6375596055)) (node (lf 127008023060679) (lf 1835098) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526599) (lf 107756703186952) (lf 131407143526599) (lf 131407143526599)) (node (lf 123155772432412) (lf 972881979022753824) (lf 123155772432412) (lf 123155772432412)))) (node (node (node (lf 1597587) (lf 963886877818667092) (lf 8191327250706466537534) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 136351522177076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 1130488178931875862) (lf 5302214727) (lf 5302214727)) (node (lf 137455329968348) (lf 6789095450437302304780) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1302673) (lf 810733700873879580) (lf 1302673) (lf 1302673)) (node (lf 105564995944592) (lf 123158188736570) (lf 105564995944592) (lf 105564995944592)) (node (lf 65426780905495) (lf 1130534359494672422) (lf 65426780905495) (lf 65426780905495)) (node (lf 3457321) (lf 999889283538255892) (lf 3457321) (lf 3457321))) (node (node (lf 3825475605) (lf 1035926877187244072) (lf 3825475605) (lf 3825475605)) (node (lf 12953518256) (lf 123158993256524) (lf 12953518256) (lf 12953518256)) (node (lf 122609909481630) (lf 792710503452475400) (lf 122609909481630) (lf 122609909481630)) (node (lf 3490139) (lf 7010591492808599076886) (lf 3490139) (lf 3490139))) (node (node (lf 11208532131) (lf 864793394579718188) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 16644866148) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098538) (lf 828753594659684360) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 126450682626059) (lf 7969786163542802956324) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 107763146522757) (lf 15033122827) (lf 107763146522757) (lf 107763146522757)) (node (lf 97318390292645) (lf 112163071557686) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 1130534358420930582) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3416479) (lf 7969759128750899150860) (lf 3416479) (lf 3416479))) (node (node (lf 3288473613) (lf 7896044218846057807900) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112755220) (lf 15033909306) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076798002144061571270) (lf 1130512369932877872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3473717) (lf 936849882931986452) (lf 3473717) (lf 3473717))) (node (node (lf 85232590831888008332066826) (lf 15033958440) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 1026937269984641108) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 118753161543688) (lf 15369789603) (lf 15369789603)) (node (lf 3441003) (lf 8191291199919214952470) (lf 3441003) (lf 3441003))) (node (node (lf 88255274378863047984037892) (lf 8412679162496524402732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50032947060803) (lf 138000520839176) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040706222) (lf 909828284765110280) (lf 16040706222) (lf 16040706222)) (node (lf 954862086377865268) (lf 7969822193439333613606) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 352267) (lf 136354743804004) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 136353132675126) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229187940496) (lf 138000520839200) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3293455) (lf 936831191234035732) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 954848888949997596) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 15302393956) (lf 3825639465) (lf 3825639465)) (node (lf 136903762043081) (lf 1130514569895690302) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195205) (lf 936859778536783892) (lf 3195205) (lf 3195205))) (node (node (lf 1279039888305635348) (lf 14227767336) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377182341) (lf 14362034262) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369543845) (lf 999881586956746760) (lf 15369543845) (lf 15369543845)) (node (lf 3416479) (lf 855774093314916384) (lf 3416479) (lf 3416479))) (node (node (lf 56628540153895) (lf 954862082686631988) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 137998104690700) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 972886377069330440) (lf 2023635) (lf 2023635)) (node (lf 117656804573238) (lf 8781623053369664536624) (lf 117656804573238) (lf 117656804573238))))) (node (node (node (node (lf 1138821) (lf 954873081225707592) (lf 8191291218610912624696) (lf 1138821)) (node (lf 10920724719606218145828) (lf 954862084163272756) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 130305886822541) (lf 137999849668628) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130775) (lf 891789696731086860) (lf 16712130775) (lf 16712130775))) (node (node (lf 7527046286980976582794) (lf 7822194192156302082076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715651750) (lf 15033253942) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002018649834406084) (lf 1130525563267301412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244321) (lf 114354578259988) (lf 3244321) (lf 3244321))) (node (node (lf 963857191810515078) (lf 94564040146984) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115691405487) (lf 125357748158536) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008927826794610844) (lf 1130525566220091472) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3424597) (lf 6493992586751244533782) (lf 3424597) (lf 3424597))) (node (node (lf 14966579355) (lf 6862999537914772619308) (lf 14966579355) (lf 14966579355)) (node (lf 8486466154191170060422) (lf 15435874394) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 118753161641992) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 136349911965724) (lf 972886377069330464) (lf 136349911965724) (lf 136349911965724)))) (node (node (node (lf 872488965) (lf 14228185172) (lf 7969930296323065118788) (lf 872488965)) (node (lf 783720904639398026) (lf 125356405981236) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 1130496975025029142) (lf 7449731143) (lf 7449731143)) (node (lf 778303) (lf 738667307118886924) (lf 778303) (lf 778303))) (node (node (lf 1433739) (lf 98966515908636) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 12886425658) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 1130511270018580522) (lf 122610110882003) (lf 122610110882003)) (node (lf 3309867) (lf 855775192826560532) (lf 3309867) (lf 3309867))) (node (node (lf 3825475593) (lf 12885344296) (lf 3825475593) (lf 3825475593)) (node (lf 5033746499) (lf 15034056780) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961617) (lf 84664140333064) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375461) (lf 7969822184643240591382) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 837764095804915756) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 137998104625160) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906480301) (lf 792726996127137800) (lf 15906480301) (lf 15906480301)) (node (lf 963864884028997643) (lf 7969822192339821985828) (lf 963864884028997643) (lf 963864884028997643)))) (node (node (node (lf 319495) (lf 737291) (lf 319495) (lf 319495)) (node (lf 130303739125925) (lf 15033958454) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513254010252525584) (lf 1130496975293464602) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3211529) (lf 7453340366678639755276) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 105563585986588) (lf 5435957257) (lf 5435957257)) (node (lf 134152566751396) (lf 12483117114) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061472918) (lf 1130522265537675312) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408183) (lf 972881979022753812) (lf 3408183) (lf 3408183))) (node (node (lf 102815008792731) (lf 918844280247222312) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926681079912863791333380) (lf 15034122324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 82465519747080) (lf 1876069) (lf 1876069)) (node (lf 3309935) (lf 765696601867157530) (lf 3309935) (lf 3309935))) (node (node (lf 125906229436579) (lf 94565114265644) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 134703328296968) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 1071957873766367240) (lf 974931) (lf 974931)) (node (lf 98965375369268) (lf 7969930279830390702118) (lf 98965375369268) (lf 98965375369268)))) (node (node (node (lf 1400971) (lf 1138794) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 14227767350) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 138001863180320) (lf 6107619411) (lf 6107619411)) (node (lf 3277079) (lf 738675003700232212) (lf 3277079) (lf 3277079))) (node (node (lf 14161240211) (lf 116558702215196) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 112163608428616) (lf 16644571321) (lf 16644571321)) (node (lf 136904298930377) (lf 1130534361105285182) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227975) (lf 999917870841004052) (lf 3227975) (lf 3227975))) (node (node (lf 120956816408716) (lf 14362001448) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412670170696942895236) (lf 123159664476246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61029808136231) (lf 765696601867108360) (lf 61029808136231) (lf 61029808136231)) (node (lf 810733704162213916) (lf 792724797103849504) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 88859811120685952352403462) (lf 1035926877187260468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104516) (lf 1130494775330652172) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056371) (lf 999910174259494920) (lf 2056371) (lf 2056371)) (node (lf 15033524278) (lf 7674701319752812838968) (lf 15033524278) (lf 15033524278)))))) (node (node (node (node (node (lf 155653) (lf 963872584167505978) (lf 7453367412465659838520) (lf 155653)) (node (lf 1035923583015338118) (lf 12886376500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323595) (lf 1130507969470382092) (lf 130306155323595) (lf 130306155323595)) (node (lf 2040053) (lf 1071975465952673800) (lf 2040053) (lf 2040053))) (node (node (lf 81000833945388945089052676) (lf 774704900767809564) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 1035945568885194806) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 138003608223776) (lf 14430134419) (lf 14430134419)) (node (lf 3162395) (lf 855768595756695572) (lf 3162395) (lf 3162395))) (node (node (lf 46732801187861) (lf 117658213859356) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414162721943142426) (lf 1008923977697640520) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 1130534361507938372) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 738672804677025814) (lf 3195211) (lf 3195211))) (node (node (lf 2214846487) (lf 16643735592) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 126458199326806) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007367) (lf 972862187813158920) (lf 15504007367) (lf 15504007367)) (node (lf 900805696709787676) (lf 972874282441244704) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 1204359) (lf 13422911560) (lf 7674728344649111994430) (lf 1204359)) (node (lf 25841543503907) (lf 8486466143189543338036) (lf 25841543503907) (lf 25841543503907)) (node (lf 8707854107422429315212) (lf 138001460477972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1121531563521802424) (lf 1071933684510261260) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 385035) (lf 774704904928591900) (lf 385035) (lf 385035)) (node (lf 1369121227842879504) (lf 16643866678) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761367) (lf 1130507971215212582) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 765702099425329172) (lf 3162407) (lf 3162407))) (node (node (lf 2214780937) (lf 136350984929320) (lf 2214780937) (lf 2214780937)) (node (lf 864796144299262110) (lf 954875277229064268) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12913148743045081579550) (lf 76967156219912) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408215) (lf 7305658333195195957270) (lf 3408215) (lf 3408215))) (node (node (lf 1297054836638056464) (lf 1116991675177533484) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 48933166964805) (lf 15302656100) (lf 48933166964805) (lf 48933166964805)) (node (lf 16644882660) (lf 828752495148040200) (lf 16644882660) (lf 16644882660)) (node (lf 112155286634507) (lf 7010510435711887654948) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 4630618117) (lf 123159664713814) (lf 8191327255104513048646) (lf 4630618117)) (node (lf 26941055131685) (lf 102260621656118) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1103489670912180246) (lf 16040730831) (lf 16040730831)) (node (lf 3219847) (lf 7453223273088327909388) (lf 3219847) (lf 3219847))) (node (node (lf 1433759) (lf 85767947206684) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 918836585679126586) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 1130525563669954602) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178801) (lf 792726996127137812) (lf 3178801) (lf 3178801))) (node (node (lf 1269787) (lf 16643440680) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 963886874530332756) (lf 13624729795) (lf 13624729795)) (node (lf 123709823844560) (lf 96760244633608) (lf 123709823844560) (lf 123709823844560)) (node (lf 3539301) (lf 8781505945485701529622) (lf 3539301) (lf 3539301))) (node (node (lf 1351717) (lf 109962706092076) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 137999044263944) (lf 14564270279) (lf 14564270279)) (node (lf 7449960527) (lf 855780690384781320) (lf 7449960527) (lf 7449960527)) (node (lf 136350985707564) (lf 8191327236412815376420) (lf 136350985707564) (lf 136350985707564)))) (node (node (node (lf 1140924421) (lf 1835147) (lf 1140924421) (lf 1140924421)) (node (lf 130303739076749) (lf 16644571190) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 1130525562596212762) (lf 123709085556937) (lf 123709085556937)) (node (lf 3260685) (lf 738672804676943892) (lf 3260685) (lf 3260685))) (node (node (lf 14026940557) (lf 7896107269240841109532) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 13691781196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401673) (lf 1103496270263746616) (lf 5973401673) (lf 5973401673)) (node (lf 3440955) (lf 936856480001851412) (lf 3440955) (lf 3440955))) (node (node (lf 837755303000948874) (lf 13422362664) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 117111747322053) (lf 14227947604) (lf 117111747322053) (lf 117111747322053)) (node (lf 195719848296484) (lf 828744798566531080) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424627) (lf 7231952423892539605018) (lf 3424627) (lf 3424627))) (node (node (lf 810742502000967812) (lf 125355869110316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 113263389532354) (lf 134704133701640) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023669) (lf 999903577189629960) (lf 2023669) (lf 2023669)) (node (lf 12080734260) (lf 7453340383171314171946) (lf 12080734260) (lf 12080734260))))) (node (node (node (node (lf 286731) (lf 1035930177937129530) (lf 7453376419664914595896) (lf 286731)) (node (lf 31339370061863) (lf 109963242962996) (lf 31339370061863) (lf 31339370061863)) (node (lf 112713566560397) (lf 1130525561656688652) (lf 112713566560397) (lf 112713566560397)) (node (lf 974951) (lf 738667307118788620) (lf 974951) (lf 974951))) (node (node (lf 112710479126669) (lf 1026906483658653724) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 15033122870) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522516036) (lf 1103478676735262756) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293467) (lf 90162369658900) (lf 3293467) (lf 3293467))) (node (node (lf 5838921751) (lf 1035951070067343388) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 123158724821064) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1558295504352788506) (lf 1130525565549002822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457357) (lf 882787994900365334) (lf 3457357) (lf 3457357))) (node (node (lf 4228112411) (lf 15301640232) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 125359358771290) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 96760244731912) (lf 16040911015) (lf 16040911015)) (node (lf 963856091493089308) (lf 936849882931986464) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 1335435) (lf 13691347020) (lf 7969885257028256448574) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1026919677798596660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 138002668584980) (lf 5436465223) (lf 5436465223)) (node (lf 2007277) (lf 6051225687487578062860) (lf 2007277) (lf 2007277))) (node (node (lf 81605370723245044590002182) (lf 7379508363183486566428) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 954868686601748538) (lf 105564995961004) (lf 105564995961004)) (node (lf 48934106488855) (lf 1130517866820010022) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 891802890870751252) (lf 3309863) (lf 3309863))) (node (node (lf 5972877321) (lf 963869282075574312) (lf 5972877321) (lf 5972877321)) (node (lf 106115624272048) (lf 963882476483821644) (lf 106115624272048) (lf 106115624272048)) (node (lf 123160269340830) (lf 738667307118723080) (lf 123160269340830) (lf 123160269340830)) (node (lf 3359067) (lf 8781415873493153955862) (lf 3359067) (lf 3359067))) (node (node (lf 2886000675) (lf 94564040228908) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964745) (lf 126459138850916) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 936838887815544840) (lf 61030076604459) (lf 61030076604459)) (node (lf 9328869416) (lf 7969759141945038684196) (lf 9328869416) (lf 9328869416)))) (node (node (node (lf 11074117765) (lf 14362001415) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458404) (lf 102261695397942) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972615) (lf 1130517865746268182) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 7305676342096147333132) (lf 3293443) (lf 3293443))) (node (node (lf 1187857) (lf 10469425180) (lf 1187857) (lf 1187857)) (node (lf 1387139475112869908) (lf 1035930175722438714) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 118211661586583) (lf 1103489672657010736) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375413) (lf 855785088431357972) (lf 3375413) (lf 3375413))) (node (node (lf 50031738740763) (lf 102261695397928) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 117661971955796) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 108856348934152) (lf 7181492323) (lf 7181492323)) (node (lf 3457383) (lf 7969885235038023893014) (lf 3457383) (lf 3457383))) (node (node (lf 55528894308389) (lf 116559775957036) (lf 55528894308389) (lf 55528894308389)) (node (lf 972891882211819716) (lf 137999715434504) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040902862) (lf 855785088431357960) (lf 16040902862) (lf 16040902862)) (node (lf 900818890580885556) (lf 7305703377987562766374) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 1138699) (lf 15301640203) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 136352864206902) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8265082710607389065360) (lf 134701314785312) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211535) (lf 828744798566531092) (lf 3211535) (lf 3211535))) (node (node (lf 1812127763) (lf 1117002669220233244) (lf 1812127763) (lf 1812127763)) (node (lf 31339772813353) (lf 1572954) (lf 31339772813353) (lf 31339772813353)) (node (lf 136903762043093) (lf 1130534360702631992) (lf 136903762043093) (lf 136903762043093)) (node (lf 3350935) (lf 936857579513495572) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 13690830888) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 1026938369496268886) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497681061) (lf 909809593067159560) (lf 130307497681061) (lf 130307497681061)) (node (lf 3449251) (lf 747687700647411744) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113556504708) (lf 136350985437228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112163810721930) (lf 134706147213320) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007219) (lf 972885277557686280) (lf 2007219) (lf 2007219)) (node (lf 116557292929078) (lf 8781478938181588418608) (lf 116557292929078) (lf 116557292929078))))) (node (node (node (node (lf 548899) (lf 136351925231674) (lf 8781541992974418231352) (lf 548899)) (node (lf 26940786647049) (lf 954862083089530932) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510062301325) (lf 16844587028) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798647) (lf 828739301008375820) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 774704901438930972) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 16643735606) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522401300) (lf 1103490771363348516) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3522845) (lf 101158828113940) (lf 3522845) (lf 3522845))) (node (node (lf 963857191810515078) (lf 10469851164) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 1035951073020133448) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 1130522267282505802) (lf 14832804045) (lf 14832804045)) (node (lf 3244369) (lf 999881586956828694) (lf 3244369) (lf 3244369))) (node (node (lf 6375858207) (lf 868392) (lf 6375858207) (lf 6375858207)) (node (lf 127008023044291) (lf 15301640282) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 108856349032456) (lf 135805726941383) (lf 135805726941383)) (node (lf 1026906486276390940) (lf 999903577189629984) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1597603) (lf 123159530496084) (lf 8781623061066245931070) (lf 1597603)) (node (lf 102816082665643) (lf 1026943872423198772) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 137998775877654) (lf 6375989323) (lf 6375989323)) (node (lf 974943) (lf 7010456379322219577356) (lf 974943) (lf 974943))) (node (node (lf 1433745) (lf 8412526031313100505116) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 1026926280639807546) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 1130500274902138922) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3522857) (lf 1071946878649925652) (lf 3522857) (lf 3522857))) (node (node (lf 5972959253) (lf 12080021544) (lf 5972959253) (lf 5972959253)) (node (lf 1597507) (lf 13690945612) (lf 1597507) (lf 1597507)) (node (lf 123710025212121) (lf 909804095508938760) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277151) (lf 7231952421693516349462) (lf 3277151) (lf 3277151))) (node (node (lf 11476967587) (lf 7379535393577343860780) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 15435907174) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630361895557480490) (lf 891803990382395400) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1105960) (lf 7010591500505180471332) (lf 1105960) (lf 1105960)))) (node (node (node (lf 1105927) (lf 15033524314) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 116561118134326) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 137999044313114) (lf 1712209) (lf 1712209)) (node (lf 3514795) (lf 7453277316283856453644) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 837755299711893532) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 125356808634426) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 1130514568956166192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3506485) (lf 972878680487821332) (lf 3506485) (lf 3506485))) (node (node (lf 85232590957989897477251082) (lf 125357211287592) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530505183301) (lf 14227816532) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 122052099080200) (lf 15504007363) (lf 15504007363)) (node (lf 3457387) (lf 8191327228716233981974) (lf 3457387) (lf 3457387))) (node (node (lf 88255274414894044026257412) (lf 117659287601196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 58829979623499) (lf 134702522892296) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 936849882931986440) (lf 131407076245678) (lf 131407076245678)) (node (lf 963869285364187188) (lf 7969849215037097885734) (lf 963869285364187188) (lf 963869285364187188)))) (node (node (node (lf 614411) (lf 15435874315) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 963886874261880886) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 134702522892320) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 972859988789870612) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 8412670146501176623132) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184565) (lf 15436611686) (lf 136902151184565) (lf 136902151184565)) (node (lf 123709622493385) (lf 1130517868430622782) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227973) (lf 1071967769371164692) (lf 3227973) (lf 3227973))) (node (node (lf 1279038238836817932) (lf 136353669611560) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172896167502018) (lf 136353803878486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 1071939182068416520) (lf 130307497435301) (lf 130307497435301)) (node (lf 3383707) (lf 972867685371379744) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 963869282075590708) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 1130485979237498892) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 999907975236206600) (lf 2023603) (lf 2023603)) (node (lf 9328869430) (lf 7231979461982978293816) (lf 9328869430) (lf 9328869430))))) (node (node (node (node (lf 1204357) (lf 963880280480464968) (lf 8191327247407931654200) (lf 1204357)) (node (lf 10920724715757726105608) (lf 116560312827956) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8707854109071898132676) (lf 138000118136852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577781975) (lf 909804095509004300) (lf 16577781975) (lf 16577781975))) (node (node (lf 7527046286980775231620) (lf 7895981168451274506268) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 1835062) (lf 1450033) (lf 1450033)) (node (lf 1098999269854716114) (lf 1130534359360454692) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3277089) (lf 118753161642004) (lf 3277089) (lf 3277089))) (node (node (lf 2214780949) (lf 123156845396008) (lf 2214780949) (lf 2214780949)) (node (lf 106115691405471) (lf 1117018065336041544) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 1130534362313244752) (lf 1826911) (lf 1826911)) (node (lf 3473749) (lf 6789140491931134230550) (lf 3473749) (lf 3473749))) (node (node (lf 12819095703) (lf 7379508371979579588652) (lf 12819095703) (lf 12819095703)) (node (lf 8486466157489772093574) (lf 868442) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16711999717) (lf 122052099178504) (lf 16711999717) (lf 16711999717)) (node (lf 94560953106443) (lf 972891874627551264) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 2483101701) (lf 14227767307) (lf 8191264204709729747014) (lf 2483101701)) (node (lf 837765199746654346) (lf 1117018063993864244) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 1130500273559961622) (lf 7449862223) (lf 7449862223)) (node (lf 7449862207) (lf 747674506507845644) (lf 7449862207) (lf 7449862207))) (node (node (lf 1695883) (lf 1116991674103791644) (lf 1695883) (lf 1695883)) (node (lf 12550840499) (lf 136352328269882) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 1130512369530224682) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326251) (lf 936839987327189012) (lf 3326251) (lf 3326251))) (node (node (lf 5972959241) (lf 6040240168) (lf 5972959241) (lf 5972959241)) (node (lf 13356277955) (lf 125358016593996) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764496) (lf 2147647496) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391845) (lf 8191183113528157863958) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 900825490133680172) (lf 12013854883) (lf 12013854883)) (node (lf 119310502125765) (lf 16441835528) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307430383788) (lf 909820588183601160) (lf 130307430383788) (lf 130307430383788)) (node (lf 94564040146951) (lf 7969849213937586257956) (lf 94564040146951) (lf 94564040146951)))) (node (node (node (lf 581639) (lf 16644137050) (lf 581639) (lf 581639)) (node (lf 130303739125901) (lf 125357211287606) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513254010252492816) (lf 1130500273828397082) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3227913) (lf 8191264172823892541452) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 105563586117660) (lf 3288604689) (lf 3288604689)) (node (lf 134152768102564) (lf 16644522042) (lf 134152768102564) (lf 134152768102564)) (node (lf 9076798001593970114710) (lf 1130525564072607792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3424567) (lf 999903577189629972) (lf 3424567) (lf 3424567))) (node (node (lf 102814874558611) (lf 954873077803057192) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907571876035) (lf 136354475966548) (lf 125907571876035) (lf 125907571876035)) (node (lf 195719848542276) (lf 738672804676943880) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342703) (lf 828746997589868570) (lf 3342703) (lf 3342703))) (node (node (lf 99517413499013) (lf 136350985306156) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 138001863180296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 882809985133166600) (lf 811091) (lf 811091)) (node (lf 1035926879402246196) (lf 8191327237512327004198) (lf 1035926879402246196) (lf 1035926879402246196)))) (node (node (node (lf 1663115) (lf 16644137066) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 136353669611574) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 138001997414432) (lf 14430150867) (lf 14430150867)) (node (lf 3293463) (lf 747682203089190932) (lf 3293463) (lf 3293463))) (node (node (lf 945853788618670227) (lf 1117009266290098204) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1531963) (lf 1117004871196311624) (lf 1531963) (lf 1531963)) (node (lf 1008925627905638600) (lf 1130512371275055172) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3293511) (lf 1071975465952673812) (lf 3293511) (lf 3293511))) (node (node (lf 120956816408716) (lf 125351037190184) (lf 120956816408716) (lf 120956816408716)) (node (lf 8412670172895966150788) (lf 15034138710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219142) (lf 828746997589819400) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 85765531074571) (lf 828753594659684384) (lf 85765531074571) (lf 85765531074571))) (node (node (lf 95668720124038) (lf 98963160481844) (lf 95668720124038) (lf 95668720124038)) (node (lf 1495239061920104460) (lf 1130496974353940492) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859795) (lf 972891874627551240) (lf 1859795) (lf 1859795)) (node (lf 125353386082358) (lf 7969849224932702535736) (lf 125353386082358) (lf 125353386082358)))))) (node (node (node (node (node (lf 286725) (lf 102263641817146) (lf 7674728341350577111096) (lf 286725)) (node (lf 26940786663461) (lf 7822320306140008218676) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082829) (lf 1130512367516958732) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 675616911396077580) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017446539126980612) (lf 810733698323644444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 117654858416182) (lf 11879702699) (lf 11879702699)) (node (lf 963886882651390098) (lf 138004682096672) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3195163) (lf 891797393312530452) (lf 3195163) (lf 3195163))) (node (node (lf 83418980840616371454885892) (lf 123155772031004) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015911276699) (lf 963880278534307912) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224275530) (lf 1130514570432561222) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260747) (lf 792716001010778134) (lf 3260747) (lf 3260747))) (node (node (lf 4228128799) (lf 125359358771240) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 14362165334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007335) (lf 999883785980035080) (lf 15504007335) (lf 15504007335)) (node (lf 918820090991050763) (lf 855785088431357984) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1335431) (lf 963882476215304203) (lf 7969876249829001691198) (lf 1335431)) (node (lf 32438747504683) (lf 963869283418030132) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898083468) (lf 134703328296980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056379) (lf 6051207673089068548108) (lf 2056379) (lf 2056379))) (node (node (lf 385031) (lf 94568469331996) (lf 385031) (lf 385031)) (node (lf 1369121227842846736) (lf 2031670) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 48934106587207) (lf 1130511269750145062) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211559) (lf 792723697592205332) (lf 3211559) (lf 3211559))) (node (node (lf 3825475607) (lf 900818886352863272) (lf 3825475607) (lf 3825475607)) (node (lf 105565935485086) (lf 1008922878454431820) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025162959) (lf 675616911396012040) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424599) (lf 7969741119849947774998) (lf 3424599) (lf 3424599))) (node (node (lf 1335331) (lf 837764092583657516) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 15436873830) (lf 40136939708425) (lf 40136939708425)) (node (lf 15436906696) (lf 882795691481792520) (lf 15436906696) (lf 15436906696)) (node (lf 116557292929064) (lf 7305658340891777351716) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 2483200005) (lf 123159664312331) (lf 8781650087062056714310) (lf 2483200005)) (node (lf 26941055131661) (lf 123157785034806) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1130511268676403222) (lf 13893198023) (lf 13893198023)) (node (lf 3227907) (lf 7969732107153134878732) (lf 3227907) (lf 3227907))) (node (node (lf 1695903) (lf 123155771736092) (lf 1695903) (lf 1695903)) (node (lf 837768498751226002) (lf 7896161328929044070458) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415303) (lf 1130534359763107882) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211569) (lf 828759092217905172) (lf 3211569) (lf 3211569))) (node (node (lf 50029859676187) (lf 105565598990376) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161600707) (lf 1008923978502946900) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 101158828015624) (lf 1859683) (lf 1859683)) (node (lf 3359079) (lf 7453367393773962166294) (lf 3359079) (lf 3359079))) (node (node (lf 29140078338083) (lf 7896161321232462676012) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027399365) (lf 16441933832) (lf 14027399365) (lf 14027399365)) (node (lf 7449960495) (lf 891809487940616200) (lf 7449960495) (lf 7449960495)) (node (lf 98965106638900) (lf 8781623046772594769956) (lf 98965106638900) (lf 98965106638900)))) (node (node (node (lf 2751602697) (lf 16644833415) (lf 2751602697) (lf 2751602697)) (node (lf 792728653582860428) (lf 123158724673590) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556881) (lf 1130534358689366042) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293453) (lf 747680004065902612) (lf 3293453) (lf 3293453))) (node (node (lf 14027202705) (lf 900805693421453340) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 14228652116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 1130517868027969592) (lf 5973385289) (lf 5973385289)) (node (lf 3473723) (lf 972885277557686292) (lf 3473723) (lf 3473723))) (node (node (lf 837756402512576650) (lf 954875276826345512) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840344261) (lf 136353669791828) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676963) (lf 855766396733407240) (lf 15906676963) (lf 15906676963)) (node (lf 3506547) (lf 7305739400187512029210) (lf 3506547) (lf 3506547))) (node (node (lf 1026919682631049378) (lf 1117018063456993324) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 927853687049044106) (lf 138002668584968) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056437) (lf 1071961172301299720) (lf 2056437) (lf 2056437)) (node (lf 136351522578484) (lf 7010591507102250238000) (lf 136351522578484) (lf 136351522578484))))) (node (node (node (node (lf 548875) (lf 102263910383674) (lf 7674737348549831868472) (lf 548875)) (node (lf 26940786663433) (lf 1117002670830846004) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301381) (lf 1130534357749841932) (lf 121510062301381) (lf 121510062301381)) (node (lf 974935) (lf 747674506507747340) (lf 974935) (lf 974935))) (node (node (lf 112711552868493) (lf 85769020833820) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 125351037190198) (lf 11745452199) (lf 11745452199)) (node (lf 1531272257522515988) (lf 1130500274499485732) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326235) (lf 91262015504404) (lf 3326235) (lf 3326235))) (node (node (lf 84023517546408279781031942) (lf 8486529180390187106332) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1126004372998013082) (lf 109958277054536) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305045) (lf 1130534361642156102) (lf 15101305045) (lf 15101305045)) (node (lf 3490125) (lf 891795194289324054) (lf 3490125) (lf 3490125))) (node (node (lf 6375596059) (lf 136354743484456) (lf 6375596059) (lf 6375596059)) (node (lf 118210990497987) (lf 126458870415450) (lf 118210990497987) (lf 118210990497987)) (node (lf 16577781959) (lf 101158828113928) (lf 16577781959) (lf 16577781959)) (node (lf 85767946993675) (lf 972878680487821344) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 1597579) (lf 136353133191244) (lf 8781541996272953114686) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 98963160776756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 138003608223764) (lf 6376005711) (lf 6376005711)) (node (lf 2007261) (lf 6125012663782550487052) (lf 2007261) (lf 2007261))) (node (node (lf 1187979) (lf 7822230220953321111580) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 963875885856505914) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 1130522264866586662) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326247) (lf 936838887815544852) (lf 3326247) (lf 3326247))) (node (node (lf 5973155863) (lf 98962086723624) (lf 5973155863) (lf 5973155863)) (node (lf 12953567416) (lf 963882477557563468) (lf 12953567416) (lf 12953567416)) (node (lf 123160269275294) (lf 747674506507681800) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440987) (lf 6789194535126662774806) (lf 3440987) (lf 3440987))) (node (node (lf 3422871587) (lf 1026915279751790636) (lf 3422871587) (lf 3422871587)) (node (lf 48933703852101) (lf 15301689444) (lf 48933703852101) (lf 48933703852101)) (node (lf 58830516477995) (lf 972867685371379720) (lf 58830516477995) (lf 58830516477995)) (node (lf 15033491496) (lf 6789194542823244169252) (lf 15033491496) (lf 15033491496)))) (node (node (node (lf 13221601413) (lf 14362001419) (lf 13221601413) (lf 13221601413)) (node (lf 1351104630041640972) (lf 12482723894) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714439) (lf 1130522263792844822) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 7453250294686092181516) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 864793393505976348) (lf 1140957193) (lf 1140957193)) (node (lf 11363446580124630417428) (lf 102261695660090) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976533143) (lf 1130511270421233712) (lf 122609976533143) (lf 122609976533143)) (node (lf 3391797) (lf 882806686598234132) (lf 3391797) (lf 3391797))) (node (node (lf 50031738707987) (lf 12482723880) (lf 50031738707987) (lf 50031738707987)) (node (lf 8338874188302428700867) (lf 1117010369559838804) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 111055640625160) (lf 15504023779) (lf 15504023779)) (node (lf 3359083) (lf 8191264178321450680342) (lf 3359083) (lf 3359083))) (node (node (lf 55528894341157) (lf 963864884297777196) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 137999849668616) (lf 1663051) (lf 1663051)) (node (lf 16040902830) (lf 882806686598234120) (lf 16040902830) (lf 16040902830)) (node (lf 900818890849321012) (lf 7969786164642314584102) (lf 900818890849321012) (lf 900818890849321012)))) (node (node (node (lf 106507) (lf 15301959780) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 112156226453558) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 941365585509941392) (lf 137999849668640) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244303) (lf 855766396733407252) (lf 3244303) (lf 3244303))) (node (node (lf 3422773267) (lf 1008918477186629660) (lf 3422773267) (lf 3422773267)) (node (lf 3825655861) (lf 1835200) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509769) (lf 1130511271360757822) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 972886377069330452) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 116554273030184) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 1035945568885227606) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 936831191234035720) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 792723697592205344) (lf 3187075) (lf 3187075))) (node (node (lf 1026919682631049348) (lf 16644407340) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 113263322349706) (lf 138004682096648) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056439) (lf 909835981346619400) (lf 2056439) (lf 2056439)) (node (lf 116553870131211) (lf 7969849220534656024624) (lf 116553870131211) (lf 116553870131211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1572999) (lf 7674755362948341383224) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 8412670159695316156468) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323533) (lf 134701180551188) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986667575) (lf 855760899175251980) (lf 7986667575) (lf 7986667575))) (node (node (lf 7526974222789667537028) (lf 6862963500321660567580) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 125359358771254) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 1130512369127571492) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178785) (lf 104457765650452) (lf 3178785) (lf 3178785))) (node (node (lf 117657878806662) (lf 16644276252) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228341815) (lf 15034024008) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 1130525565817438282) (lf 14832803997) (lf 14832803997)) (node (lf 3342673) (lf 6125057705276382412822) (lf 3342673) (lf 3342673))) (node (node (lf 10671579287) (lf 2031656) (lf 10671579287) (lf 10671579287)) (node (lf 7896134315035445444742) (lf 136354743484506) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941351) (lf 111055640723464) (lf 135805726941351) (lf 135805726941351)) (node (lf 1035913685531148316) (lf 909834881834975264) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 7158066364012550996100) (lf 123159530528852) (lf 7674737355146901635140) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 123157382774836) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 1130493676490096662) (lf 7449731147) (lf 7449731147)) (node (lf 909407) (lf 7453178237092054122508) (lf 909407) (lf 909407))) (node (node (lf 1695889) (lf 8486313007608072929308) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 1035933479894564922) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 1130504672948715562) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195179) (lf 792724797103849492) (lf 3195179) (lf 3195179))) (node (node (lf 3825377289) (lf 136351521865768) (lf 3825377289) (lf 3825377289)) (node (lf 4765294659) (lf 136353132789836) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212113) (lf 972854491231649800) (lf 123710025212113) (lf 123710025212113)) (node (lf 3318163) (lf 7305739397988488773654) (lf 3318163) (lf 3318163))) (node (node (lf 12013838499) (lf 7822257251347178405932) (lf 12013838499) (lf 12013838499)) (node (lf 12101460469257547055112) (lf 16644882534) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15906676941) (lf 936839987327189000) (lf 15906676941) (lf 15906676941)) (node (lf 327691) (lf 7231952429390097743908) (lf 327691) (lf 327691)))) (node (node (node (lf 73735) (lf 7114276875) (lf 73735) (lf 73735)) (node (lf 130304007577771) (lf 117660629778486) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396576851988690042896) (lf 1130493676758532122) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3547567) (lf 7969786150348663422988) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 102265050841116) (lf 2214731785) (lf 2214731785)) (node (lf 1098979476296319140) (lf 1035930175990972474) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061571222) (lf 1103496269726875696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3522869) (lf 999900278654697492) (lf 3522869) (lf 3522869))) (node (node (lf 85232590957989897410068490) (lf 1572904) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 136353669660756) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 130849265844232) (lf 15504007331) (lf 15504007331)) (node (lf 3506539) (lf 738675003700281370) (lf 3506539) (lf 3506539))) (node (node (lf 99517413499043) (lf 123156845772844) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979639883) (lf 138001057775624) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 972878680487821320) (lf 131407076245678) (lf 131407076245678)) (node (lf 963869282075574283) (lf 7969885243834116915238) (lf 963869282075574283) (lf 963869282075574283)))) (node (node (node (lf 1155211) (lf 15436177510) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 116554273030198) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 138001057775648) (lf 5839167571) (lf 5839167571)) (node (lf 3227925) (lf 999881586956746772) (lf 3227925) (lf 3227925))) (node (node (lf 14161207443) (lf 8486457122796149047324) (lf 14161207443) (lf 14161207443)) (node (lf 12886417588) (lf 1572970) (lf 12886417588) (lf 12886417588)) (node (lf 136904298930389) (lf 1130522266477199422) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162439) (lf 972891874627551252) (lf 3162439) (lf 3162439))) (node (node (lf 10537353356) (lf 117653784674344) (lf 10537353356) (lf 10537353356)) (node (lf 7822338331541218279556) (lf 1026943874704900182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074083391570215076) (lf 84664543035400) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 85771235426332) (lf 999889283538255904) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 88859811084653856798556166) (lf 98962086740020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 137998104789004) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 1071965570347876360) (lf 2056419) (lf 2056419)) (node (lf 15033491510) (lf 7305766438277950718008) (lf 15033491510) (lf 15033491510))))) (node (node (node (node (lf 1335429) (lf 123158725189704) (lf 8781623057767711047736) (lf 1335429)) (node (lf 10920724719606218145800) (lf 1117009267900710964) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8117504253868195217548) (lf 138000520839188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712130777) (lf 936825693675880460) (lf 16712130777) (lf 16712130777))) (node (node (lf 139275) (lf 774704903854850076) (lf 139275) (lf 139275)) (node (lf 26941055115281) (lf 15301640246) (lf 26941055115281) (lf 26941055115281)) (node (lf 1098997070630109380) (lf 1130496976098770982) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178789) (lf 122052099178516) (lf 3178789) (lf 3178789))) (node (node (lf 1543675913) (lf 1035922479140667432) (lf 1543675913) (lf 1543675913)) (node (lf 864796144299262110) (lf 126457259802696) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6376087639) (lf 1130525566756962392) (lf 6376087639) (lf 6376087639)) (node (lf 3490133) (lf 7969732112650693017622) (lf 3490133) (lf 3490133))) (node (node (lf 14966579351) (lf 7822230229749414133804) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489704943750) (lf 16643866714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023753) (lf 747687700647411720) (lf 15504023753) (lf 15504023753)) (node (lf 98965106622504) (lf 999917870841004064) (lf 98965106622504) (lf 98965106622504)))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 8781560015069509140550) (lf 4630585349)) (node (lf 837764100167843978) (lf 126455917625396) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448523) (lf 1103483073842315286) (lf 14027448523) (lf 14027448523)) (node (lf 3162371) (lf 828739301008474124) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 105563585691676) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 900822186095870010) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1130514568553513002) (lf 119311441748119) (lf 119311441748119)) (node (lf 3375405) (lf 972868784883023892) (lf 3375405) (lf 3375405))) (node (node (lf 5973155873) (lf 15032827944) (lf 5973155873) (lf 5973155873)) (node (lf 13624713411) (lf 1117018065604477004) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095064) (lf 90162369560584) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424613) (lf 8781478923887937257494) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 105564659728428) (lf 15235080355) (lf 15235080355)) (node (lf 13490512069) (lf 16844488712) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 999892582073188360) (lf 1957999) (lf 1957999)) (node (lf 123156846141484) (lf 8781505953182282924068) (lf 123156846141484) (lf 123156846141484)))) (node (node (node (lf 1237127) (lf 126458870685798) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 126456722931766) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010118275088) (lf 1130507970409906202) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3178765) (lf 8781623033578455236620) (lf 3178765) (lf 3178765))) (node (node (lf 5436088337) (lf 12886179868) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 109964048416840) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1130534360165761072) (lf 1777753) (lf 1777753)) (node (lf 3522871) (lf 1071961172301299732) (lf 3522871) (lf 3522871))) (node (node (lf 6862900449933387776138) (lf 109957203165224) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111747289283) (lf 125358553464916) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542244) (lf 747680004065902600) (lf 195719848542244) (lf 195719848542244)) (node (lf 3482023) (lf 855768595756744730) (lf 3482023) (lf 3482023))) (node (node (lf 125906229502117) (lf 1026943871886327852) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385855918090) (lf 134703462531080) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 891817184522125320) (lf 811059) (lf 811059)) (node (lf 1035926879670681652) (lf 8781623047872106397734) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 1155085) (lf 2031751) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 117653784674358) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 138002265882656) (lf 14295916739) (lf 14295916739)) (node (lf 3408153) (lf 765696601867108372) (lf 3408153) (lf 3408153))) (node (node (lf 3557007381) (lf 1008923974744850460) (lf 3557007381) (lf 3557007381)) (node (lf 34638576050203) (lf 1008922878185996360) (lf 34638576050203) (lf 34638576050203)) (node (lf 1117012018962530504) (lf 1130517868833275972) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3342663) (lf 6125012669280108625942) (lf 3342663) (lf 3342663))) (node (node (lf 14765236364) (lf 126450683035688) (lf 14765236364) (lf 14765236364)) (node (lf 8412670172896167501956) (lf 136354475982934) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012121219110) (lf 855768595756695560) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 85771235541020) (lf 972868784883023904) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 1035923583015338118) (lf 12080037940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495237412451287052) (lf 1103478675124649996) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 999913472794427400) (lf 1859763) (lf 1859763)) (node (lf 1138742) (lf 8191210153817619808312) (lf 1138742) (lf 1138742)))))) (node (node (node (node (node (lf 548869) (lf 102263910252602) (lf 7969876246530466807864) (lf 548869)) (node (lf 31338833174565) (lf 900818887560986676) (lf 31338833174565) (lf 31338833174565)) (node (lf 121509793849541) (lf 1130514566540247052) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007253) (lf 693631310173995020) (lf 2007253) (lf 2007253))) (node (node (lf 86321394720901) (lf 954848888546983964) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702695) (lf 14362001462) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 1130494776941264932) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 972862187813158932) (lf 3244315) (lf 3244315))) (node (node (lf 1237015) (lf 85769021243420) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 117661166649416) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275482) (lf 1130517868967493702) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342667) (lf 828744798566613014) (lf 3342667) (lf 3342667))) (node (node (lf 6375612447) (lf 126458870415400) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 136353804009558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 90162369658888) (lf 16577847527) (lf 16577847527)) (node (lf 954848888546885643) (lf 882806686598234144) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1597575) (lf 112157300195339) (lf 8781532989073698357310) (lf 1597575)) (node (lf 58827831877675) (lf 117659824472116) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 138001997414420) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 6272568601973985820684) (lf 2056429) (lf 2056429))) (node (node (lf 647199) (lf 1116987276057215004) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 900825491073204282) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775721031) (lf 1130512369261789222) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 828752495148040212) (lf 3227943) (lf 3227943))) (node (node (lf 5972959255) (lf 918833285130780712) (lf 5972959255) (lf 5972959255)) (node (lf 105015844126878) (lf 116561923440716) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025162911) (lf 693631310173929480) (lf 123710025162911) (lf 123710025162911)) (node (lf 3473751) (lf 6494019608349008805910) (lf 3473751) (lf 3473751))) (node (node (lf 2617548835) (lf 105564659433516) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 1835114) (lf 48933703852103) (lf 48933703852103)) (node (lf 16644882632) (lf 891802890870751240) (lf 16644882632) (lf 16644882632)) (node (lf 116557561364520) (lf 7969741127546529169444) (lf 116557561364520) (lf 116557561364520)))) (node (node (node (lf 4630683653) (lf 123159664746582) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 1026922976333217846) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1130512368188047382) (lf 14966972619) (lf 14966972619)) (node (lf 3252619) (lf 7969741114352389636108) (lf 3252619) (lf 3252619))) (node (node (lf 1695919) (lf 1026906483658768412) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 963872580879171642) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1103483075587145776) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244337) (lf 972874282441244692) (lf 3244337) (lf 3244337))) (node (node (lf 50029725442067) (lf 102260621656104) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235342531) (lf 8486466160781729382484) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 104457765552136) (lf 6913040483) (lf 6913040483)) (node (lf 3408231) (lf 7674728322658879438870) (lf 3408231) (lf 3408231))) (node (node (lf 29140078370853) (lf 954857685043019820) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270277) (lf 16844587016) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 972874282441244680) (lf 7449927759) (lf 7449927759)) (node (lf 98965375074356) (lf 7453250308979743342630) (lf 98965375074356) (lf 98965375074356)))) (node (node (node (lf 4899282953) (lf 16644833291) (lf 4899282953) (lf 4899282953)) (node (lf 1062946280693907620) (lf 109958276907062) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 123709085524113) (lf 134701180551200) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326221) (lf 765694402843820052) (lf 3326221) (lf 3326221))) (node (node (lf 1204243) (lf 900805694495195164) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 123159665180758) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509781) (lf 1103500668310323256) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244351) (lf 1071964470836232212) (lf 3244351) (lf 3244351))) (node (node (lf 1286173) (lf 112156226453544) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 16644735060) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789637) (lf 882787994900283400) (lf 15369789637) (lf 15369789637)) (node (lf 3539315) (lf 7674674281662374150170) (lf 3539315) (lf 3539315))) (node (node (lf 1026915284114751620) (lf 126455380754476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 138003205521416) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 891820483057057800) (lf 2007267) (lf 2007267)) (node (lf 102263909990454) (lf 7305739412282139934768) (lf 102263909990454) (lf 102263909990454))))) (node (node (node (node (lf 286739) (lf 12482723851) (lf 7969885253729721565240) (lf 286739)) (node (lf 31338833174537) (lf 918833286070501428) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323589) (lf 137998775795732) (lf 130306155323589) (lf 130306155323589)) (node (lf 974903) (lf 765688905285664780) (lf 974903) (lf 974903))) (node (node (lf 112710479093893) (lf 10469310492) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 7114276918) (lf 12819226795) (lf 12819226795)) (node (lf 12544182333624451366932) (lf 1103483074781839396) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3440925) (lf 93461307195412) (lf 3440925) (lf 3440925))) (node (node (lf 118208171532435) (lf 125354795368476) (lf 118208171532435) (lf 118208171532435)) (node (lf 1126002723126591642) (lf 13422510152) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305037) (lf 1130517869235929162) (lf 15101305037) (lf 15101305037)) (node (lf 3178833) (lf 936831191234117654) (lf 3178833) (lf 3178833))) (node (node (lf 4228112407) (lf 126450951569448) (lf 4228112407) (lf 4228112407)) (node (lf 118211393167559) (lf 15033253978) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 104457765650440) (lf 15503777959) (lf 15503777959)) (node (lf 123155772399644) (lf 999900278654697504) (lf 123155772399644) (lf 123155772399644)))) (node (node (node (lf 1335443) (lf 963886877550231636) (lf 7969930293024530235454) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 12080332852) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 138004682096660) (lf 7449747535) (lf 7449747535)) (node (lf 1941725) (lf 6272586616372495335436) (lf 1941725) (lf 1941725))) (node (node (lf 1187975) (lf 7896017197248293535772) (lf 1187975) (lf 1187975)) (node (lf 105564995960976) (lf 105565599252538) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641372183) (lf 1130525563401519142) (lf 52232641372183) (lf 52232641372183)) (node (lf 3408169) (lf 972867685371379732) (lf 3408169) (lf 3408169))) (node (node (lf 2214764553) (lf 123157382332456) (lf 2214764553) (lf 2214764553)) (node (lf 12953567408) (lf 1117010369022967884) (lf 12953567408) (lf 12953567408)) (node (lf 1008928926440472734) (lf 765688905285599240) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473755) (lf 7969786155846221561878) (lf 3473755) (lf 3473755))) (node (node (lf 6644097059) (lf 11543167020) (lf 6644097059) (lf 6644097059)) (node (lf 44535120437257) (lf 136354743533668) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 792724797103849480) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 15032713227) (lf 7305703376888051138596) (lf 15032713227) (lf 15032713227)))) (node (node (node (lf 13221798021) (lf 136353804247126) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510409228) (lf 109964048269366) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040845519) (lf 1130525562327777302) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 7674611223571009454092) (lf 3350935) (lf 3350935))) (node (node (lf 2214731789) (lf 7379535384781250838556) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 12482986042) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804653068439) (lf 1103490772168654896) (lf 135804653068439) (lf 135804653068439)) (node (lf 3424565) (lf 891813885987192852) (lf 3424565) (lf 3424565))) (node (node (lf 85231410240267290920763402) (lf 136351924568104) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 123159530127444) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 114354578161672) (lf 15369789635) (lf 15369789635)) (node (lf 3391851) (lf 7969930271034297679894) (lf 3391851) (lf 3391851))) (node (node (lf 88253503491431971867082756) (lf 1008923975818592300) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 50033081294923) (lf 138000118136840) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407076245678) (lf 891813885987192840) (lf 131407076245678) (lf 131407076245678)) (node (lf 954862082686615563) (lf 7010591501604692099110) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 221195) (lf 136354743771236) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 13690830902) (lf 1433647) (lf 1433647)) (node (lf 1008921229322158224) (lf 138000118136864) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260687) (lf 891795194289242132) (lf 3260687) (lf 3260687))) (node (node (lf 5570256915) (lf 7896161312436369653788) (lf 5570256915) (lf 5570256915)) (node (lf 3825655849) (lf 1035953271506518116) (lf 3825655849) (lf 3825655849)) (node (lf 136904298930391) (lf 1130512370872401982) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178821) (lf 999907975236206612) (lf 3178821) (lf 3178821))) (node (node (lf 18143888187405) (lf 1026937269984591912) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 117654858448982) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 972859988789870600) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 828752495148040224) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 837768490630168628) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 134699569807372) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 936857579513495560) (lf 2023651) (lf 2023651)) (node (lf 116557561364534) (lf 8781505959779352690736) (lf 116557561364534) (lf 116557561364534))))) (node (node (node (node (lf 1106053) (lf 1572875) (lf 8191264197013148352568) (lf 1106053)) (node (lf 31339370061833) (lf 8486457135990288580660) (lf 31339370061833) (lf 31339370061833)) (node (lf 121509793800333) (lf 134701314785300) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 882782497342128140) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046280383705464964) (lf 7379472334386467536924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 126458870415414) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 1130514568150859812) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211553) (lf 108856349032468) (lf 3211553) (lf 3211553))) (node (node (lf 117658348609670) (lf 837764092583575592) (lf 117658348609670) (lf 117658348609670)) (node (lf 11732412989545260630046) (lf 136354475868232) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832738461) (lf 1130534361910591562) (lf 14832738461) (lf 14832738461)) (node (lf 3375445) (lf 6272631657866327261206) (lf 3375445) (lf 3375445))) (node (node (lf 12819095707) (lf 810742494550982700) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 126450951569498) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 114354578259976) (lf 131407143297191) (lf 131407143297191)) (node (lf 85769020735495) (lf 972885277557686304) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 1089541) (lf 1035944471588290644) (lf 7969885260326791331908) (lf 1089541)) (node (lf 6862972516324592599178) (lf 15033860148) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 1130494776001740822) (lf 6375989319) (lf 6375989319)) (node (lf 909375) (lf 7969687071156861091852) (lf 909375) (lf 909375))) (node (node (lf 1302667) (lf 810733701947621404) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 105565599383610) (lf 3959857203) (lf 3959857203)) (node (lf 103367511405016791359471638) (lf 1130507971483648042) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244331) (lf 828753594659684372) (lf 3244331) (lf 3244331))) (node (node (lf 5972860937) (lf 102258474139688) (lf 5972860937) (lf 5972860937)) (node (lf 5033730115) (lf 1035951073288568908) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 82464848642056) (lf 123710025179345) (lf 123710025179345)) (node (lf 3514795) (lf 7674674279463350894614) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 837764094731173932) (lf 15235063971) (lf 15235063971)) (node (lf 12101460473106039095304) (lf 2031722) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906676909) (lf 972868784883023880) (lf 15906676909) (lf 15906676909)) (node (lf 1138728) (lf 7305739405685070168100) (lf 1138728) (lf 1138728)))) (node (node (node (lf 188423) (lf 9329000538) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 12885639222) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 1130494776270176282) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3178761) (lf 7010591487311040937996) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 900825489059938332) (lf 3288473609) (lf 3288473609)) (node (lf 134152768102578) (lf 126456320278586) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076770979996205891734) (lf 1130517867491098672) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3359031) (lf 1071957873766367252) (lf 3359031) (lf 3359031))) (node (node (lf 87421711769747) (lf 16644571176) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042086981) (lf 1035951073825439828) (lf 55531042086981) (lf 55531042086981)) (node (lf 1035953273856082082) (lf 693636807732150280) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3285391) (lf 747682203089240090) (lf 3285391) (lf 3285391))) (node (node (lf 125905692565667) (lf 1035922479141044268) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979607107) (lf 138001460477960) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 999900278654697480) (lf 974947) (lf 974947)) (node (lf 963869285632622644) (lf 7969903258232626429990) (lf 963869285632622644) (lf 963869285632622644)))) (node (node (node (lf 1269899) (lf 868363) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 116555346772022) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 138001460477984) (lf 6107603027) (lf 6107603027)) (node (lf 3227927) (lf 84664543035412) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 954848890023739420) (lf 12013756563) (lf 12013756563)) (node (lf 16644513972) (lf 2031808) (lf 16644513972) (lf 16644513972)) (node (lf 136903762026697) (lf 1130525565012131902) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211591) (lf 1071971067906097172) (lf 3211591) (lf 3211591))) (node (node (lf 14765236378) (lf 123159664312360) (lf 14765236378) (lf 14765236378)) (node (lf 8412634141899923931268) (lf 1035951073959657558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 738675003700232200) (lf 1892455) (lf 1892455)) (node (lf 774704900767711243) (lf 1071946878649925664) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 88859811120685952419553286) (lf 1026919677798301748) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 1130493675819008012) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 972888576092618760) (lf 2056403) (lf 2056403)) (node (lf 15032827915) (lf 7453340390867895566392) (lf 15032827915) (lf 15032827915))))) (node (node (node (node (lf 1597573) (lf 13422878792) (lf 8781650079365475319864) (lf 1597573)) (node (lf 10920724719606218129416) (lf 963869282344288308) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8707800064226900869260) (lf 134702522892308) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712130745) (lf 972854491231715340) (lf 16712130745) (lf 16712130745))) (node (node (lf 385041) (lf 8412490002516081475612) (lf 385041) (lf 385041)) (node (lf 11215841098488869093392) (lf 15435874358) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269653364932) (lf 1130500274633703462) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227941) (lf 130849265942548) (lf 3227941) (lf 3227941))) (node (node (lf 3825393685) (lf 94565113888808) (lf 3825393685) (lf 3825393685)) (node (lf 105565935583406) (lf 13422641224) (lf 105565935583406) (lf 105565935583406)) (node (lf 6376087631) (lf 1130534362850115672) (lf 6376087631) (lf 6376087631)) (node (lf 3539285) (lf 8191093041535610290198) (lf 3539285) (lf 3539285))) (node (node (lf 14966841503) (lf 1008905284120641580) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 2031706) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 765702099425329160) (lf 16711999689) (lf 16711999689)) (node (lf 98965375057960) (lf 6494001601647080685604) (lf 98965375057960) (lf 98965375057960)))) (node (node (node (lf 1409392645) (lf 117653784674315) (lf 7969930297422576746566) (lf 1409392645)) (node (lf 837765199679471754) (lf 12080463924) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448519) (lf 1130504671606538262) (lf 14027448519) (lf 14027448519)) (node (lf 3187075) (lf 855760899175350284) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 954848888547098652) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 109963645616186) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1130517867088445482) (lf 122610110881991) (lf 122610110881991)) (node (lf 3440941) (lf 999890383049900052) (lf 3440941) (lf 3440941))) (node (node (lf 5973155849) (lf 7113981992) (lf 5973155849) (lf 5973155849)) (node (lf 14161584323) (lf 126457528238156) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095056) (lf 91262015406088) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457381) (lf 7969849206241004863510) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 12886310956) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013063) (lf 134700240912392) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449960551) (lf 1071950177184858120) (lf 7449960551) (lf 7449960551)) (node (lf 94565113888779) (lf 7969876235535350530084) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 1368199) (lf 1835143) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 12885770294) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085573325) (lf 1130512368456482842) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195149) (lf 693636807732150292) (lf 3195149) (lf 3195149))) (node (node (lf 5436219409) (lf 7527172387765978988572) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 1026930679088971848) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 1103489673193881656) (lf 48934106603593) (lf 48934106603593)) (node (lf 3359035) (lf 891820483057057812) (lf 3359035) (lf 3359035))) (node (node (lf 711654513434574986) (lf 123158724673576) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907840311491) (lf 1117018066141347924) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 765694402843820040) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359091) (lf 972862187813208090) (lf 3359091) (lf 3359091))) (node (node (lf 125905692565637) (lf 123156845903916) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 138001997414408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 936853181466918920) (lf 679987) (lf 679987)) (node (lf 12080701492) (lf 7453277332776530870314) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 42334217805837) (lf 2031627) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 123159664312374) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 138002668584992) (lf 14295916691) (lf 14295916691)) (node (lf 3490073) (lf 792718200033984532) (lf 3490073) (lf 3490073))) (node (node (lf 5704491029) (lf 8412679153700431380508) (lf 5704491029) (lf 5704491029)) (node (lf 1414164371814629418) (lf 116561655005256) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117015867454570696) (lf 1130522266879852612) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3408201) (lf 7010456384819777716246) (lf 3408201) (lf 3408201))) (node (node (lf 1302559) (lf 7114276904) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 125358687682646) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 891797393312530440) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 837755301926486044) (lf 1071947978161569824) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 126455045701766) (lf 7896044232040197341236) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912724082885) (lf 1130500272888872972) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 1071971067906097160) (lf 1728691) (lf 1728691)) (node (lf 16644137014) (lf 8781505964177399201848) (lf 16644137014) (lf 16644137014)))))))
set_option maxRecDepth 524288 in
private def p32625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c34287030d4e07d40078013216e0c9c0a883d90172059c1f7807f01322fea89bc76f0d6944d602c9112a267112c883510f8c4a443c5d9507d99522f8488980d720f944c60c0816b0156020c897c6690eda1972896c62517322b5c0a48910a19b10f4866512b886a10e4682464f8dfa02ac3278672a2131a8c355863f0c9a195c37d9108a253191c893c66d0155449687e82770c4a440c62c8cbb179e10e45cc8ad70296448e05586690cda18fc32386570df244268848068a24302ac1c3866d223f1da437c511d84ae08ea88dc6ab0e6a1bea88cc05900b6329a88bc4470a6144560d2823ea22706ac0fa51118af20ce41c550cd80ea4332887c22715ad443619c84af0715442e854828f005e08fa883c4cd0a61440621a843921ff334c83f8cd093d316ac19c850307bd059603b816493cf279c2df89e898ab41fc685489da21610bc5f246c58cbe1dbc3624009a1b2002487890cf0526017c3148625064e07ec05b80c502fe067c0cb8033034a06c40bc83ed21fe31546388c5b17fe32346598cdb19a605ac28182471139315602b910d22023154121824517ed440602b8c97220e4402886c62902f22fec6448c5918de32f4661824902d6140c44e50ff833602dc86790ff18710026149805f2162002233bc6770ed219b2885c27721fa1b26055867105470a8c32686c8a213001c1c351058b563122881c06f00e2316287ec0df01ae2f92872cc59031230e2004c009127f0a4c328c05f03f50026313829300ea43f413390d9003a00bc01990db0ca2441405880c502fe067c04b809307da0fbc0b38009033624fa004c02f21b60694313829321fa099c038827d2206015c004910718b6336c66980eb0876140c2d583dd21ca0542344c7570d11441e109824317c2315613e8071086a16ac4ec822d0d6a190c33580ab01b6314c2818c828013323462a8c691932325c07580db0011441614990dea207189c14990fd04ce189419390ff805e436c01980c5033e066c1f68c3b186a30c46248c4f048616ac28189d8927f43fc61c46518ca2436248ec625044e16fc4a447bb923e16fc48e4651805e436c019801d0c4e0a4c03a90fd04ce07bc3128313063e42dc1938097012603140bf819f03360fbc0b383ed06620ba43288c3b187230cc6278c351862312413b807101b610ec28182430f764302328c62704ce015c87f91010b56194449f510184fa01c46698c9718fa345412180db08764302328c6250b56247c4a5897f0572183c17186d90ca21b8418085031932090c66d50ff98de32cc62c8cc3197a036c13b806f01d6002621d8503001143f631281b9047d43ee0e58b74a1f31894194831ea1ef09cc87ac059218143ce3b78684a1e3189c312826904da01e414790ef836608fa82ec3ef20fe102c2028d0d1a06346c02d842b066a0e848758d21088e14c4251905ca1db1db437a50eb8856016c0c690e9815619a431f90e78e1e1152382c0ab0d0a19263b7866a8013054434286890c8619243358705015600241ec50e58d121d5c382416180ee0582871c625063e438619382890661437e3128326a1bb048c62850db832e42a286ccc8517da04bc61750d78eae1aa286ac5f90bca0b5a869c3ef07b143463b9875ea19f18940f6c07903d9433620283e8a0df01ec83750cb8c9a1aaa3a7c7710e9d432614480e10559431e35580ab0c9a19c20b2c62502c907b6147823a83cb079400e81eca18b01dc0b250c3835607ca0b2c0f102c9430614f80ab0d861db433450bf82d230ba85ec437086642ee686907f1a2d42e631280bd017e0c9a85bc625216b02c40598326a167017c14990b1836207ea857c19b022142b602f8293036207f2855c01f0066078a854c625214f01dc0b246dd8bee17b41cb839908961352190c44b0a750c7e19080c3063d0d8e30383630a26126232ac6550db9427e84f86dea14b181c2758622837b06ec0de86008d9b1dc436650a38c220e0c25950a18c0611ec275849a8daf1dcc36b509f8ee61b2a84ec4770919426e08582e48ec71d8c2f047198d1e19fe3b587188ca7194c33f509980ce138c6b750978e2e1cae3b9872aa12b14440bc50938e2e1c863b98720a12303f4165508f8c4a0c2c18682c104714236165868f0d9f1dac3674557805e00c42ab508b821612d2844c5f50bce4142843c28f046d11c628985b506d6106a234c469016a11c2842c4df08ea122a841c01b00620dd20dac1b503660c3a840c30b061e01e40d9828f047103ee26684c901f50f961a183e4a0ff01ec222834307d941f615086a30eda1b0a187c625061d41ee1cb90798b061634300507785760b5283ac0bb018200d20dbc1b5036e1802839c061088a0e52838c07b17d241be22383eca0db1884280506ba0d616e42b0854913d141ae2dc89e2a0d3113c06450678a1e1082832c5ef0bf61352831c50f084941862dc8630a0bf16a42d286170c4541761c284550dea1db438744d98516174a1f2c07b088a0f92269c4d90be2134a82dc5350c6141665f0850317d114ae03d833d20b10ee621f806107720cec1cb45298a560314294505987fe10f41f245e98902120c2ff85e905aa415e0f081d9006941562dc90538bee17a4828c5170c611cee3b8873aa09f143c318504d87a6142a825c46108ce0322824c0f902bd411e23e847f0069080e0dc828d0405) (ReplayFast.packedGroup 6 0x31406191e58b1617528f1c0c3016e189486181f3222a30e28f0c0c3016e189486181f3222a31ba8efc1231905477621d90bca3b731f483f8c7a98d331bc8db8c68a34702c406180d5019a31a48d18bf4a3b302c406182aea3af048c63b51d599920b8461d51d38c4a43be144910e8c93005405586490c811ae639a86b8991b18946468cb300f243ba8e5d1cb18c946de0d991b6a3a30a142e851cf818e11ba8e6c05d033a130c08951cb85fa3312379c7690de5472637586fca38f048c63651c5830231b28e1c329055d470603a862504a608ea8dfc28b0ba144be89780aaa37b19ac05551bb99660bf466451b980f223da8dbc62500f2094411e4c4d990231328dac2fd029d46ce06a80cd18e231a46098bf4a363454c33051af85fa08aa858c05f216146b6038822aa32f465c05551ab850a08fa47bc62511ed46a62e88c848dc31dc4370516f82ca46a40b2916f186546a60978c0f8246303a8d3c58b234b0a542e651a384ba0ab28c3c71522771bac333510b8d721cd43324c1380ea038412e913a91ef06e4146823e916f23dc50c80ff116d23de07e810111ed30468c3910b230e30446099187023630460b28c10a3431ae400a87350c95467e627863b18a130466088c0ea33b0a1c0fd519b8432466636886b18eba1ac28cbc7570cdd32066408c3302762f02640c12b024e2f1a626cc4d1902048c5f351958c420bda8c9c28b22d146462e88c50a1630a1c8584c139826048c5de518f89de0bda8c6c25d02f901ae0358c9e8bcb17e42f282d8a3170f042364c11825e2f02483cc11120e314a8c4c6710155461e62981651866304c08e8bc6a30b0adc1655183856e0c028c0c625156e0c5452f517f84621adc3b486a722fb444c8bdc5770b9545e615b82c8a2ef33c421a8cf8a2eb01dc312823d047600bc06190a8a2e7069411e4165832a05928b8c2b9062a0c028b7c11d182545b614b91698886174282cd059178514860a5852118c5458e2c585cca2c3110c064515f867200524dcc9b9064d4536312819b064d443e0cb8326808f011c14d806b221e0a5c312914ca21f011c14d806b21ef0a5c2e850af80ba42ba4eccbc71782046c5de491f931e31ba050c297014243da023c047052e247c4dcc0c50ba1247e02387bb852e437a050c4270ba1011e32180a102fe09cc02c90cf0c4a1eec4ec891f137208348ab814b0a422f3c5e181ab215208b4017801b0062039c35b81e720e22ef43b4857117c219145ed8337008e00523ddc64302fe43648678625228a1eec8a380770c9a443a8a3d1471862060461947bba1b2433c32191450b5605fc0f785f50bda18940b28327018e457c0c6818119062f1c29884cd041a1eea8afc1ef0bea17b45e18c61041a41fc3ddc5990f7545160bf8c6f0302060c62c81651871443e13981ef00b217d42f685ab221e08343dd857720fb166483f907ca21f05fc5e08be103120fb45e180312151190e14d86429913016433786a90156171c0fc49e7845a02ac32486b4911b32248a28bfa8f630314326c0c7064d190e3d890d900d622348af8643086a10e43cb4643a1b201ac44687b122be036c02c8277001245845e780710156247433586710c86193435a875922c609dc4f3910f17c216ac2e481f11541443e2fa85ed079a41fc3cb85990af2443a4f3c1ab00e217d42f6822d0b562f8483f859913cd458e0d5807100b209dc12090f1045a16ac5f090cd113945863128079051e08ec11f824121e2095c017915721b643dc0378bc2a2bf036c312820d22be01e4147823b047e43c4012802f0066436c8b1916100de048c6185163884e10bc21a843b07da343c68a80e3033e03228afd16322be10d421c916922d7048c6245169a0fe459e0918c46a2cb32f483f8cbaa2c701c44c7515f841a036c48e498f824630e248ec05904ee18fe05586690c7e1b0c15247b180d6016486c8277001217d42f69149178e08348af8c7d20fe166463d84390af21ec44c7916118de2474860515f80b209dc0398435015619a431f86c322bd458603c828f0c4a08ec12090f6a2bf09dc152515d87d2452c1f780390105456e02c90c303ee15e465d51598ed21a9a8abc205041a2f2a644c249048a3222446c62503360c9c05c80c7051e22348aacc6f183604bc5e751538ed2196a446c165111a314c0b2910b9822241e0978bc2911b059402e86290c4a044408b803107da05dc8858907177a2234614510b8c4a2f1c63e888d841a16ac4a5897f02922232483c169025e04cc5f08be70b56130c82c89068f2f2f8483f8bde80d7436413b80090c4a4554035915300ba066c19380b9018e0a3c64e811102ca315c6368181229e18a401883ed183205dc65481690b561e5c05586690c7e1a540d1406b8c4a01ac037807118ae32740cb910aa2ab035c5e65153801230dc636811b183145462d58ca8a29f10d421c8ca920fe329a33bc057015619dc08646df8ee61b7a87ec0d701a243f48668bb8a29b0314193514b80f641fc1f48c05080a341a8a4c0db01ae2f1a8a3c1830312314a8a2c24317ed450e65485791a091b163628084a2831dbc32f513f9a0e44cc68c50d18bc2434439c513d81c644ee0258092a27301cc89c8059033644cc661818d2182066c8998cc30a06063403980590c8e02ac89cc0d7179d191e120807300b21894335866d0c86)) (q (ReplayFast.packedGroup 6 0x6940fd520f98a6483605880c30559482e2bb8200a41300740fe43df8b560f7a902c63b1985263e03191b9131d47be13d91eea40319b43b486f9066600cc02a83a523d20e1a8f3d0c7087210dc690819d21bb437464251db87da32f2629c06318a6476c66491e7001147e60b588ce87af09ec17e8011002605541eb8230a3b7314c03191e719ba31c431d8cdb033a048c61d4c5380c6479c629512380aa448a629d1db00c6002463b80632372002485e91db22de440c0bf80550c4a32148d180ab0cda314c637832f0ed20bf455b86f90b56468c06280b700aa16fc63e907f07da31ec199833d070e0e9463c51eba0fe34528f1c4af0ced476e03180c501861744004832f237218948ed8ab915ea089c6628cb723c318ec661898f833a263a8edc0632372031406185d1001242f4197916f02fe015488186250d922ae457a85c3239633e28eac123188144ae8958d0d0862345a8e3ccf7033a31028d4c669015546568668cf0a3230bf44d850c7a3ce018a85ed1f504ea32da031c0c5018617440314ceb85fa2ac2634c58919a11a7617e8ac88ce310cc21b8cf120fe33ba0e7c16b1111018e031819b039e0c5e18b82810506328a18bccb104fe33e20e7c67100c6066c18b916f02fe030c05b80550c4a31a46588c65190a33e469090bd00de02ac334876d0d3a431c662823f047606940d982411936082401d81cf027204ec1638ceb232a347a863d16f18ca01bc0bf8055217a02ac335876f0d0a031405b82fd217e053c0a980030a06345c83f83e907da34341f7833d2262340c60683a5219a43ac68d4c698ce2018c0cd831722de18d46578cf718c631a466182fd218e10d421c8c5598aa3452863cc69198606ac8b78c6300de05fc06280b700aa02ac335866d0ede1da435a86f9046216ac68a907f07da342c199833d0af247ac6804c69a2de318c037817f018a030c05e80b700aa189411f8033034a06cc1f68c991a2a082401d84350b8202ac2bb85790cd2342c3b68c68991309041504c698cae4812618c63b196d2fce0378ca517f200f40b5808294bf15e48f546e78752115231fc6250c7e31da351c5ab159919c6031819b062e45bc061862501aa035c06680d918a631dc6418c8518e22fd463f91c1219a31bc31fcc7d05fa16ac2818acc8b83431c0fa406380c60314061919100c60c5c31a8c4e862f018c8b78625033e06746208c31186e0c5c1068209187630d48db8c3905fa47f462885c103e216fc52545c180c6067461b8317041a30ec8fe916f1862067c6208209186a46dc61c82fd0ce201bc13f8c3301aa05fc02a85c118a217d42f6862504622b5435a85990ede41fc3358c49086a02aa2e0c19d00c630dc18b820d187647f48b78c31033e31041048c35236e30e417e862515ae17d42f68c510b3216ac83f8c48862f018c0ce8c370ce245bc618806f033e310413f8c3301aa05fc06280c300aa0c5c0fa85770b82175461d8c510af2311c83f8c49086a02ac334866b0eda1dbc32e86b50dce30e417e85ab046117068b78c3100de31040bf829b065e46048fe8c510b8218fa338c0c3016e18940d281ab047e30e218bc05500c606740cf8c4122de30c461b8c3301aa0c5c13f86a30eda1b0c33882a523a919c60ce8063186603548b78c3100de30dc0cf8c4104fe05fc02a86ab0e6a19c405586a70ed21adc33280c501861b9c61c81ab05fa08c42e191908dcf45bc0ce8c3100de30cc06a80c3016e189411d91c1048247e45f9431780de09fc0bf80c5018602dc31291e30d561a9c39a87690ce21b9c055831705fa30e411f803307da312421a919080c705fc06180550246471c031827f05c231a464491a9019a476c52f91e117ea1a9c8e0876918de1b9c8ff51db8626041c8b781a0a35305fc170827f18d2322403780c5018601548f086ab0e6a19c405591a9234710d421c91da94bf0b846448313065e295c9008a5e991345bc6294c69a2de314c104820d05c209fc0bf80c5018601540378c71234631a40d582fd062e1b9c37487690eae1a9c64481f923f63212031c12300c631da325c5ab196d18fe140805501ae18fa031c0c30246481c64191c7018a482433c864b22de314c037817f018a030c03182df18ea0ca463880d7235231c421d891ca41302c4061820f041a31d48e18c70a40f067c63b5205872e0e7c03450d78ee21d863b085e08cf3189418f464b850246a2031c05501d619e463e8503086601bc083817f018a02f48f086ab0e6a19c4325867b0d1602ac0868151229203640318c4d094612bc0b38c7f18f646cc1df81a7072a0ccc00a467982fe031406180b70c4a41fc1f68c7b006612bc11f810d18de19e413c90d721854806170827f020e4804626520383560bf4120822aa40303ac037817f0162030c02a920118f6481463f85370a52128c08686790eae1aa4901520582fe02c4061805501b210ac055866d0ed21a9c901d1e1041a0abc638520180de05fc02a907f097e31f429483d507a614dc63f80d9015619a4336876d0ed21c3c353845500ce478252bc62514ae0c5455751ff85fa0c5a8fec0c5018617428fcc03923f147ee2bb85d4a3f305ac04051f7998a46dc64d51f584f609c466451f3818a030c21884351a1634842cbc5970ba947c62d58d14a3df0a0c66251ed824631f28f5c3a5070d47a62bb81fca3cf) (ReplayFast.packedGroup 6 0x940108027017e030411f91da845305340a580630c4a08a48a691f119ed4536037862505fa330c03c88f70522471c11f8caf1a2a06940d9827f1932082401d914d22d234628a6c05501b210a42e080ab0aee19ac2ea876f089a19048af8d0a845301748ca822913d20a5c902422980ba4654281814d0292052c0378055086e45349038453088645b40fd8cf1019a00e403d83e907da0fbc19980830cc2197c3b4876f0c8a19ac00a82290155481e281805d232a18a431391f300f611241f483ed07de0cf4212807d240a09bc14b90eb03f5481628191f3240311242e851f380c6189467891f1852e0c9a8a6d1f1238e32dc14b914ca3e332f4678828f22994656281814b00de189417e91950b8a01e447b8291047e06940d991c71a0a468421f85d0a3af038c13651c78c4a46ce03c8291047e00cc22483eca34301546828d0f1952325c22680d9085a09fc10485d50aee17028cac2fd029633e621b850300de015467c84530886441465e8c6f013e01ec1f480d500720fbc898916f84de1742882c4430522174267cc4370a0601bc03186290c4e189463c807b08920fa41f683ef00660cf4212807d19f243ac04f8291047d43ae03790c781b20ea48754cf98c4a09bc13a80c9047e03846594c7980aa189463e8cbd1a1e035403c88f7052208fc1d48ca9036609fc64b8c758156082401d8c458cda454c034406380c6304261fcd21095e3142613cc0b219a346231fcc0d219a346a0fdccf719e6300c2819194813f330c5fd8cbf0a06433465e406383f6035c06a8c7100c643e40cd8c7480c707ec06a80cd17ea036463f90cd18fa018c8dc8c6f23fa32142d5862518ee027c17e8337159a31e41e884111585027e0fd80d5019a2fd406c8c7f219a31f403191b918de47f464285ab01ae027c8b791030c5231dc31f82fd1906067461980eb184e05dc8d94c2780aa00ec0d491a1046107ee0fd8c10984718d467b498f98a233e4075891f85fa05520fdc91f03f645bc03191b9220605fc06280c300aa1894611819f033a44148638c27187e41fc4c78c450d0a1dbc33591c7015531160a8815301d60bf46204c27a18e308c0ce819f123e07ec0628625188a309c85f907f238f45ac8bb82fd159a170c0918c84a17f343463d912b085e05ac8a54c27988a431c06180c500c607ec611819f220a067448f916f2372440c0bf8055015619ac3b786850d6a1c0c85f8c2720fe314c075815505fa475a629cc4118920f5c1ef4c45931e308e0fd80632372031406190c7184644140cd92009847431c0318c5303f6311448f916f2372440c0bf80550156308c87c819b241d308e335876f0e061a14881817f1846054c0a88011238e0bf46778cf920fe0f7c6784c23a38e42fc611862505fa309c566907f23cf18ec8f850bfa17e32128e3ccb7198646d631d8cc4a34719cc0554c2d989e140c624491f83f6018c06280c3185a067c0ce9105123e30fc83f859722d6048c8d1516b98a210d46244c3f833a30fa882d10504f609f4677859719f144168dc8cb71976165c8f7491f923e30b40ce819f03f645bc03191b9220605fc06280c300aa02ac335876f0d0a1ad48b5907f0b2e263c8da814f001e03ac118910518a146d6616898f033e146c17e91c718ed263e03191b9131e31ba8b5cc47197633bc07591b4923f30b40ce891f218e45ac8d1d1a3190945ae0fd80c502d642fc2178435229645aa8b3d165086a331248fcc2d033e018c8dc90c7123e303e8f79214923f30b40ce90c70292059c0fd916f00c646e4881817f016202dc02a80ab0cd61dbc34286b50e06247c613907f181e32149038c7d07ae16ac1ed822f07de01fc120809917e9303e0ce8c0e984f31ec0b48c26923f018c8dc891e985b30b48b391dfa3be313a8b3cc2d0a0630fc83f916b18f930fe0fd916718f530b603181fb188a46e42e2916f220605fc02a819b13d20bf413d80ab185a19ac3b786850d6a431c0a7800f046230fc6858d2120fe47c261fc1fb187d311606280c30ba2477468591f323d530b60fd819b218e31146418169185931164f48c3f8a0618ec85d49e999de33dc83f850319e117168b28503198507ee608920513d207ec8f390c722de018c8dc910302fe01546228c3f0156485c1bf85ed0bee136c2e290d8987f27a40fd8c5322de018c8dc910302fe19ac3b7868502a203ac6208c3321f230fa622c9e923ce431c8b780632372440c0bf8055188a484c0555217833e485665b827d19f1484e03191b92403436413e891e988b07ec622851b033e481c8e3c123238d31164f48c5322de068487c8c75024627a48f38063018a030c05e80b7189e140c62483ed24020cf462249e983f6479c863916f00c646e4881817f00aa041c0cd91c7196e33e413e80ab0cd61dbc381921313d233c2909d16f00c646e488191e702fe01540fd90c719f232dc13e80ab018a030c05e80b724230fb4900833d19d9171613e8c39198612bc2e28b6ea40b48140cd8c5321f2483e63a8123187f04e461f4c7598ea04a4619520583f6308e63b81691845467e881920502aa03ac8cf5205a3960bf490251e187de0fa260dcc6f02d2306a607c169181d07ee03191b9218e07ec66291e118dd07ee8638c1122de018c8dc910323ce05fc02a91ef015619ac3b786b505fa07ec1158241241d07ee03180c3017a))) (q (q (ReplayFast.packedGroup 6 0x31b28edd1dd00de063486c827d00aa02ac334876d0e1e47a28bfd0d9194e45fc66851b580424774037818d013e43ac86c827d00aa02ac33687690df219a43b6870f0452018c8a6ccf9225a41fc0318625111a33866778323065231ec09c8ce099f301ec67c512d80c618941938cf2a1d70084114809f031a01bc17e863b21d6033406c863ea1d732c40d5827b20fe01ec8ee8055015619a4335866d0eda1dbc3b486570e1e1ad437c822b21d6337490e8245067a303420583eaa1d741fc686807b23ba018c4468d1b19f310f40728ca1a29a0fb2446c055075201ec28e86ef870a073e22a833307de0faa04fc0630c4a027c0e791b9196e17161498326839f008404f90d9045201ec8ee818d00de17140e780c704de0a3c14283ed13d2328c664833d0af2035c10691f319d9073e2e2802121b208a403d814300c618a43128c09047e00cc0d983ed087a1bbc18b827705020c8c64f8c87065247046508bf90a7e05e46368215039d1bbe03d8625047e00cc1f583ef07da10f40d9823b048217b483f85f50b3247740c6806f00aa02ac334876d0cba1c3c90a920f012244b422c8cab0af2341a2e2c09f196e1bbc0108cc5193a0a0404f8cb70b8a08a403d80c705120fa41f683ef067a43ac8ed46ef80c6437a04fc22900f600848ee818d00de01543138cf9018e09bc1f483ed07de00cc00f8333067a46d48dc82870b8a32e465990eb007a0e9406b809f015601f433482690eda1974377808506b222342ac81e6a36b08a467c80c704de46d4142921f2443035c06c8bff97fe433466b521f804208a483f807b07da0cf48ee818d00de015405586690eda195c31d921d80aa32c46868cdd1a06083401e83a500d146d601091b499f308a40108c0919f2486e8dc91b4a433017c1004c0980f6018c31280cb01ae033406c809f047e0094064843d19ae47046044cf980420c4c18b822923ba06340378055015619a43b6865d0c7633e290ac0390109483e6048bf9180a2fdc1d485790412448a67cc07b00de018c3128cc5047608fc120803303660fac64d83ef20ba00ec0428c0c8453140c01091dd031a01bc68b8cf9045233c41498289242a483a114c503004208a2614cd13026e30a290bc4a3022d485606a8c7ca42702d4157520f9952334c8bfc20d1239431e10682a499f3140c0108d1700c6189431d86b7864e33c2114c63b1a2d00860378055004208a467c807b20fe11248e383ed1a16330c19e8d01007a0e948638d19219a302c066920104de0a2c14a8cdb195e09140d5820d045601a48a986b6a18f01bc02a80d908561744137828b052a0a5c66d8caf19ee08340c58c4499f308a4010806f00aa345467c8443241e09bc1458295052e0a4466d8caf19ee330c06b81ab041a062c86383d522fd431e2218055218d483e8b48cf98452345403780551a3203642148cf9018e09bc1458295052e0a4466d8caf19ee330c10681ab0316431a67cccf90ba14656214805506724652903c055232b0ea41c34cf98452345468c80630c4a33e41938cf699f308a42268d0b07520ce405d842901b201bc02a818b0a3e330c13d80ab0cda1da437c838718eb15dc2e6451f80aa189447b823f195e06cc13f8c75193108a667c845304520a4414a828b04de031c05c8503031a01bc8ca907f07d243341ff83ed0666476c5ff80550b9615dc8948ca70a3e3342894c055086e44a49024bff81ae03345ff520580aa1be43538387074a329466681ab041a07d28edc503031a01bc02a809f1966459464e8cb9019a00e421b820d240946561488295051609bc0638055197a334c65480d70a3f08340d585cb0aee147c2e04cf984520a5c13780c70172140c67c89e919e233cc1f483ef21d533e61148295051609bc06380b90a0606340378cf9232a41fc1f483ed07de0cf48bd91daa40b0e94622cc450155476e0c6806f23b632ac66b8d0719fa083406b843723e70e9489151db831a01bc02a80d9085a43ac6538cd10356475e10685c0a32b01546878cd31952036421681ab041a431e8bd85c099f308a414880bf0a06063467c42298ba208a4281844923e508a68b48228980f189403c823f004a475a114d201045209ec8ed8503031a00840378055185a343c07580d9085a02ac334866b0cda1db43b787690e1e1a1435a86f9029e1744687842d01b202ec06080b5089a34141d49195180e08aa114c503031a01bc11490c700f6112401383eca3b745a48ed5191848a46428ebc6270c4a01e411d823f019206cc8eb51db80ba0084863827b2402476c2e851e9885a03648efc3a908b5476e03785031a1e03640c68055085a02ac33687690df219ac3b786b50d0a19a43b6870f00ba018c05d80b5089a34141d491950456301c0a780e700220e148d0c4a30225465602a81a5002606ac1c391e91951301e0b386290c4e090460380930132013420d4c079a1e10b4603807f08a9431e281818d00de08a48e38cf999f24592114c6251a1e32f4216807911ee08fc63c81a503664682010c22923be05240a5806f00aa00848638453232a09bc1458297052207ec65b86711992033401c8245225e02028a6c0270191431e010806f0c52189c8a6807b08920fa41f683ef067a109403e919504de0a5c0fd90c713d14656900914ca2bf090c023514d8a0608a48f68c2c8043140c31282fd232a) (ReplayFast.packedGroup 6 0x18c6539133089630dc29884bf025632b20f9c0790506015405586690eda1b0c0318625242e02fc0638531244a44cc25f9227041a07cc644823c83e719b43b486a70cd21db432b8055006606940d981f503e615dc17086dd186a0e7c5f9522799b204ac61d522580f219b43b486a70cd21db4361828300c601543128cd1041a488c120823d005e06940f982e10222311a911c283053d485e03c80630c52189411d8241242e112c298852d180e488625f8542a42f19a43b686c305063344106829e83ef01e4141806f03160154055866d0ed21a9c37c80630c4a0dfc1148ca92286334c10681f503ee069400982e1047e0e2c62480bf242d08a60378055015619b43b486f900c60ce411491d7018e14c429684a3070a0eac1d4921f995a14dc65551d780f219ac3b7864100de0154312823f034a06cc643803b002a03a460c4229867201e402a80ab0cda1da437c80630c4a15e48ca838b094614c40638441047e335c0d291d683f701e40378055015600840318625050a46dc290823b047e090401281a503f62fdc1148d0497ef18a422585310a5a032425f80e50a8508a6335876f0c8219a43b6865d00de015464a8c05007608a20fdc06f00aa02ac335876f0c8219a43b6865d17ee00ec9078ca917f20ce40fd520f80aa15e410485c097ef19ac3b786410cd21db432e806f00aa325c5fb8339007207ee0fd80808cef0a0c037818b00aa02ac33687690df2018c65e8c9d241632ec899844b0cee30e2905c06300aa0ce42bc838b232a128c65f90dd888214c264dc0211296018c68b8c9b225644cc86e4c9b998a01e447b8cb106260c5c0c5806f00c6015405586690cda1db43b486570df247dc66e820d19363434899844b18a219de29880eb05c2128c33b4c9b80c60ce464d83ab0752347c68d911d888214dc2964c9b80f2018c02a8625070a01a42518039007614c46068c9b018e44728fbc66d0ed21a9c662807911ee32c4189831700c6015431291f7050a08240d3823f03e6009401782e1022231424a5c44f1296481614a91e49297018c227853107a232644a591e9226612fc63c91f3998204ac61c51e9a3c2341465d8429220a341a8f0c431085632f48828d0e993309d413f8c9e9297018c1e8844f031601bc02a80ab0cda1da437c86a71296326465d8c09052247ea64cc44f0a62128c0c5806f226631e464e809f187131e61488c278b121752604c0550c4a329c65d8cd100f20a4411f820d034a07d24a5c063089e14c4251852d00aa202c19c838b070a15dc1d583a90baa0a44446ccbf0a6e3302405ccbd220a31e21e8c44f237d027e07582e10ced0086010809f07a241fc6858c091016073c67b888d1a42252c13e843900de01540d5914d0af247a42e041cf901601bc0c582fd039d202e06680d9184d073e690827d23c241fc685843900aa02ac33687690df21a9c40581cf19b63264680c6250b7e2b6264cc055015619b43b486f90cd61dbc35a9123070e084c0098335193208ac68081b10ae2013c12081e6839f41fc8f08d211a1610e413e8055015619a43b6866d0ed21be4353880b00be1c3c031828719f234640e791dba416481a0e7c07b039d202e690827d1a1610e403180550bea17b43128caf0b3206ac2bc81f910160e2417084a3022e313a604c021013e34841e8907f1a1610e403d806f198623dc65782810af2302452f8cf70316476a604c09f19860f4406b8c09050a336a8edc07b11ee32bc8f0907f1a16476c89191e9841a336a8f0d07f1a160e941d48d010a5634628edd07f1a1601ec03182850a3e33e41d48d1887a3027c1e880d5190547062bc8ad48a430a148e043d18042027c6908d15086a0f4467b8a5f198616ac290894b995e002487c8ce90272320a290c021013e348403781430c4a453466d820d123a14844a5514d80c644b63128bff85120c9a52fc0630c4a27a61478326911b060464143d18042027c31b8d208453485404083d103f7051c00a409f8042018c114809f14be2ffc44680d5019a03640fd829321d60022446c09f004208a452f8bff21b209f403d91dd031a01bc02a80ab0cd219b43b687690cba1c3c37c914d001233244f4888d19e644b40fd5129848a44a28a6c02123ba01bc0c6809f0452297c5ff90d904fa0154055866d0ed21be4334876d0e1e018c143914c99cb04e467251b580aa45fe05586690eda1c3c8ef4bff831a01bc5ff828724422ffc143917e97ff46d413d8bff22ff18ec8ee827b00aa02ac33687690df219a43b6870f0cba41fc6868cdd111a01ec31f8d1b225b091421e9129a3c248525ffc63b00c633e48ee8055015619b43b486f90cd21db4387907f1a1a223468d4bf3807601a252fc22900422fcc8968a5f01ae033406c81fb05122ffa52fc0210452027c5f9912d21b201ec06383ed067a0ccc137907f23ba06340378055015619b43b486f914be0a248bf91290af201aa52fc02121b201544f48ca314be33b2896c07b018e0fb419e833304de41fc8ee818d00de015489680ab236b033406c863b0c7d44b631d866d0ed21be48ee80551a1a340c1d2851d07092fce114806317e6035406b80d917fe43ae67c8c7e97e7027c01090eb21b209f4114907f00f647740c6806f00aa02ac334866d0eda1da432e91b522fe476c89690cd0a5610f41f483ed07de0ccc902857917e6)) (q (ReplayFast.packedGroup 6 0x109c06380bb028617d42f686250b320a6411d82410452052c6808ac18c4a2b5a114c65f00de01541148cd319521c4610690c08cbf09dc1408c9e853301546598c9d041a15e489241f3818e051c031862503e646e40fdc327196d07ce010844f21b2111c2258441084e01bc02a85f50bda16640f982990cbe07ec2908c9d0502482c8a2864e83f707ec0c08bf48cbf18a4313807d07e6108432f42998c4a0a6232fc625158616fc56041f3828e109c063806f00c618940a581490cbe07cc0fd8521196e0c8c1948c6f027232d20fdc021089e4364223842717f607ec5fc465f8042113c86c8447084e32f465481fb850207ea0f9c03907e6020c32f876f0e221b9a0a3c02100c618940a380cb01aa035c06680d918e208bc17e8bf500ea07cc44a863f229631f463d8c6d226646fc6198c851a270b8455fc5ab14952256220844b1a0d07ce0a380d5019a03645fa807501ae31c411782fd0196018c0f9863f08ba433463f463f80be0a1c064445d86fe17d42f68625237e166463e8c8518da16ac8e0422f98de14845fa41f3828e0364010863703ed051e010806303e60bf411783cd088e14b40a3863f08ba457490291b10b8642ea32dc42f240a42ea22ec07b0042111c1f6833d20fe33ec1f483ef0442050c31486270c4a329c55f91bf19a211748a5807d048a09a463d817902d6225222ec20d007a01541d780690cb61da4389845c957f111c83f83cd028618a431290bb085e452c03e90bf02f2235231fc147004208bc22381f305fa09ec21c842b0c7e481431ec07b088e0fb419e83330062009c031852d07d20bf431291bf0c7a14dc2318abf19ff0eac1d28cfe8c7b01bc03180551956335c67e81ab041a00f41d280690cae1db431e801501d60444625463f80f6008422383ed067a018c29683e900de050c31486251a06417431f8d1b074a118c642817923f1051e0108063045e111c2968531094601ec1f6833d06660fa41f7907f03e609ec0c5806f00aa02ac334866d0eda1da432e870f0df2344c67d803d028e2fcc8ae8cd123be452c1228084a3bf0ebc22a515d80f60fb419e802707d2189c1438cf9019203848314147845e01ec010844707da0cf483f80630a5a0fa41f783330a62128c0f9827b00de062c02a80ab0cd21db4387866d0ed21be46898cfb007a19ac3b786410cba06ac04f8015188e051c261915d1a120ecc22a4d1380aa1b9c1c283ab074a33fc29b8cfc845f0084031822f084e14c461491df1a0a44cc25f8d131891165e14a8596a3bf00840f9822f1852109c17e843507aa477c9029208a3bf18940318427236246fc8ef8cb105c2292a8d8c3130c4a0cbc55b4c2980c6109c29684310856343c29b8c28845f18dc1174d138256344a117c22f004245f4904920523614826031917d0a6234348ef84bf0256347a8f7c2870ba146c6010806322fa14c425181f304f601bc0c582fd17e606ac04f91df236247b663485caa27f44fc6254c6980aa15dc2e0820d18d146c614591b0a3bf34348998c50813f062c037809ea36345f403186250ba23434030913317ee314417087e6a2fb112c2278d0c99830eac1d48d130a6e343a652c0b5018e0ab2117c637045d0a668a18ad6845f008414c822f1a2e1b162279204845f07cc13d806f03160154055866d0ed21be4335876f0d6a1a14010806307ae08bc06382950a6214b4251838507560ea43624299994a07cc13d806f03160154055866d0ed21a9c01082991a2e32a4669844f191308348be429983e609ec037818b00aa02ac33687690df219ac3b786b50d0a19a43b6870f05fa0884189802100c60f5c64481f711ee14c414c84a322f60e2a652c021194a0a1c1178d17195b113c2e8422f80be07cc13d806f03160154055866d0ed21be4335876f0d6a1a14334876d0e1e0bf401080630c4a0f5c47b83a9232a1b9c1c2857707de0f4c1f984a3241220341178531048202d42278097181932960108ca507a2345a652c1f304f601bc0c58055015619b43b486f90cd61dbc35a86850cd21db438782fd0042018c1eb8c8903ee23dc298852d0516128c68d83850a6e326e1d58d1e9913018c02a83a90dce0e141e984a3046214c40d5844f196123de031805503ee14c429684a3070a0e2c1d585770baa1b1668d85371a3d07de220844f1a3507ce0c5802100de18940f983cd00f641fc22383e907da0fbc019833d03ee235c47b91c7047e08f41428241191242ec6538cd119f610bc106803d22961b149114c89a0fe10e42158d030c7e487401e91b10109235e03d844707da0cf4031852d07d20f3418981430c52459465c843908560e946628cbf219a48042318bfb02f20a2c637832f02d6235a0fbc063088e14c4251807b07da0cf41998027006641fc18980550c4a07dc47b91c7047e0c5c14280ab0cd219b43b687690cae1be490e8c89244a329a644c055070a0e2c1d28579194907de223807b07da0ccc1e6805522ca07dc37c87690cda02ac137920123dd07ce01080631296326c0f9912b086a44cc8f6916a83e7326c141818b004201bc0318055015619a4336876d0ed21c3c37c81f3237232f44468cbb2266112c61c8531097e04ac660488da3720ce40fb844123be32fa0fbc06300aa14c429684a3070a0eac1d4888c83e7326c141818b004219dc0fd81f70042062c03781f317e7) (ReplayFast.packedGroup 6 0x47dc1ec82fd07de0fc41f981531a0630340b3804d0129116e334876d0e1e109c22d4c1b9a1618ec6864bf58316109c06380bb00de1894224844d1a0a329c13f80ab0cd219ac3b6876f0cba1a1435a8703123a0f6400383d715b332ec290823b180a0904042491d84fe02d405d806f07de0fc41f98cfb180a14840268cbb2406025a37ac18b00de015400383d700d232ec10491b7192907ce037805508560ea40f991bf062e1bd467b818d15b11bd60f991bf062e10ac0378055031645fa377c3df07e632742908bf88d3b114c314853f0042189434e91f68d6f0dfc1c2838906660ce41f691431a2d07ce1d4842b00de01540f98cf71946063435b831715b11ade063842b004201bc02a844919e20ce428f8c752329147e37b86f90ede1da4381866d07b202ac1f982791806148465b41f3875210ac1bf845300de01540c586b7062e1144055866b0ede1a1437784a30a3e0304010806303e5147e037818b00aa02ac335876f0d0a031c05d8021028618948cf8c3f0a3e46dc11f84af186a06949078c368ddf19b43b486f90cd21db438780bb075210ac02a86ee8d6f062c06380c1017610ac037806300aa189437a84a30d6e02ac13d827f195e3274257823f186e1bf601781128deb11240c580c701760ea4215806f00aa189437a80ab04f609fc4058c9d0672148411d838517f2090437e83f32276485237ac0550cd619b43b787690d0a1be40a283848d6f1124063842b0cd619b43b787690d0a1be40a28c75240d19ce06081f38226051e0c580c7017601bc312802f01ce08fc0aa815105fa306a0a2c18b004201bc008833902aa0bf4405402180c600840a381450196035406b80cd01b231dc6388bf5051201d463f8441217105160f9814518f619cc14991e50011051637a81450042018c0f9852d0a361adc63d891d129314dc4a491331899247603780631956335c683913f041a41fc0c48d0f086a247263dd14d0ce5252663d813b1a111ade0f986b721b1234e8b690d88deb07cc37a920511a6002433948d380c61bd43128287064e19ca37ac453028a008403181f30a5a14c431486f521b219cc89692210e2717d42f68ca719ca334237ac1f30d6f43dc339c1450042018c0f98531028e08a66779133097e31040958cf4828b008403181f30a5a051c0a282290ce6481400486b7027631da339c229028a0dfc0f9802100de01542fa85ed0c4a19cc86c85990872417432f86f90ed219b40558181029631c46368579041a2522339c2290042018c0f9852d028e1bd40f98145045245bc33984310042018c2968147028618a431385d101720a5c1488cf3199233c465b90cd07d2300c134817918ee118c0b58245112d19ce114802100c607cc29681470ce61bd61d590f70d6f33cc29b8cf48ce70514010806303e614c4251806f00aa19cc05586690cda1db43b486570df20e14199800706720fb40348cd3041a32a2339c1470302174414b8c7684530514010806303e614c4251814700de015421583a9045246e490290d9001232dc13e845b0e261c543b486eb0df219cc1c480ab02963402114c3a908560514010806303e614c4251814700de01540fd90d90cbe08a4680914483f70ea421580550ba209bc14b8291196e328c66481ab041a07ec1c2833306720fb467841fb8df61cd4355917b03e905161bf802100c607cc2968531028e01bc02a8625028a457414386f523de436489581fb04fa32d405586b70b56234a65ac62503020c9c63b48d386720a1c02f84a300c60154314866b0cda1dbc3b487030df20f6c1c2838b07de0e7c1d2857703fa007401580330c7e03942a18cfd09ce0dd20fdd1b90c4a07ea37ac145050e018c01081f30a5a45740a386250d6e01540f9802100c614c425183a9085632d222ec0e10c7d0f8e2bb9124828b07cc0a3802100de018c02a91bf21b210e41f191ab20ba1be43b4866d015606040a28c7d18ee0a24875414583e646fc86c843900de018c1f191ab00aa008482e86f90ed219b405581450296060437a876d0cba050c3148625079a1174117807d0072020c1e9817911a5417621c837f00c614c4251852d00aa4174199833907da450c660838887db01ec1f651ab84de09f41408317193a32ac03c80e5217342e4064505d8872018c29884a30a5a01541c2838b075615e490f43e383e646fc86c84390042018c29884a300de01541d4905d07c646c42bc91ab04fa471405551b180aa07cc01080630a62128c8df90d9075245128d5c37f0c4a450c2bc807b07da327401991aaa28b10e4892c29907110f8e21c837f0cd219b43b687690e1e1be422a838507120fbc19983e3228541761d481f3237e436421c802100c614c42518055196b0ce41c2829985321bd20f9c147004217d42f6844b089e43640f98cef196a33440048ca719cb16641068ce1932216fc4c94cb580c6031c31281470042112c67081f3828e008422790d9089611042fa85ed03e633cc65a8cd7001232ac2cc8579041a264265ac063018e18940a38021088207cc67983230652339463f4ad981562b0e33482998eda1c3c22d41f3828e008422380c700c6189435b82990042113c86c81f30c4a16ac56c4299884e01bc010844f21b207cc13e80550453052c8bf41f38042113c0a381f3045246e40048cb684530084227844103e60ea486c84470896)))) (q (q (q (ReplayFast.packedGroup 6 0x348466181cf111a34524a4d1ef03e51a7608c81f3050e46e402f802100de015448e8c0f015619ac3b787030d3a32dc86c888d19e201ec908469d8a3618ec34e491d83e60a1c2e8811983e60a1c0318625064e0462446c33907bd0f5e3128ac8823304641eb818b0c96112c67743d782320f5c4468cef21b2112c611488d83e646e41eb8c0f00de015405581190042189461a863b111a0bf456685ab0b7e2b2c2c78d0b088e3412446ccc3089632ea08cc1f3050e018c08c870f831632d208cc1f323720f5c607802100de015405581190cd61dbc381870f19ee43642238cf1067231fa387c1f323720f5c607806f00aa02ac33687690df219ac3b7868502320a1c02f80210dce0bf40aa801123b51b9e8dc8cc3088e080633687690df219a43b6870f2372223465e411987520f5c0f9802100de018c02a80ab0cda1da437c820121b2046428d837f0bda17dc26d8c41095e2dbc2df8388840301bc02a80ab0cd61dbc342802104020bf40aa863b01d230ba100d21b03e50466143805f233a080401785770232128c1c446b799de18e4685464b8316063467b43d783e60a661439162845319b43b486f90cd61dbc3429195240e051467841f380c618945ff81f3045233cc010806307ae33dc63b8441237e0a64677913323a90f5e1eb91bf0c69116e03c864b10ad0a6686c8ca30bea17b41bf829887af07cc1148cf3194600842fa85ed087e110c677859908aa4362114c1f30042018c114842707ae46fc22d867320fe44cc8b59209229e0b842e18a8e8ce7109c031852d0042050c314912b1a0e01ec1f490cd0a5614dc231817919f642fc68483b111c9116e21380630a5a00840a1862506fe10e48958d1b00f60fa467c852b0a6e118c1428cff23962af21ebc3d723ba348421c843523d6306a1ebc427237d08a60c581f300de015411483d7237e0c5c055866d0ed21be422d905d17e608a40f983d7031601bc02a8063237e0c5c055866d0ed21be422d905d0a5a14c4251851b013e252489f445b80c614c4251852d00aa346c904853719361ada1ebc0210bea17b4220844b089e07dc44a8cab0533166422a4229845246fc61f81f3045246fc18b80210c4a0a641bf907f07ae116c17e91e71599116e03080630c76346466180e50ddd0f5e0c5806f00aa02ac335876f0e061ad434280210c4a346c8fb90bb01ca0bf40d583d707b2201c0a9822b07de01fc0b382410132303214cc0210bea17b42cc8c1b053211562bc8b98845307cc114831708aa306c21f8d190c76346a22ac5f50bda0dfc2cc8c3f031601bc02a80ab0cda1da435380c70176008431282990af22b2c17e83150c76330c88a81f8853318e46904229818e062c0f9802100de018c02a8449088611346878d191956341c19c827f015619ac336876f0ed21a1437c8c75221a0e2c62584a30ce507ce22d8455194607cc031891d0a6246fc251822907520a64373491d804201bc225844f088e33bc86c8cf10af20ce48ca8c7f0dee1bf63b7870288ab115422dc427085610bc21491bf217511560f9845300c618a422d85310a5a46fc18b922108a91bbe03c8285019111560318531094646fc037818b00aa02ac33687690df21b9c335876f0e061ad434286690eda1c3c32b8ca71a1a027c62384c31a120ecc22a83ef0dde341437ac07b07d11bbe010806f0dea0fcc1ef8c050a4232ea373c05507521ada22dc18b03e6008403780550896113c2238317015619a4335876d0ede1c3c381845b194e32a465883390dde1b9a22dc06f03160154055866b0ede1c0c35a86690eda1974223844b018e02ec010862508b60ea48be8d05123a0f741ec85ab000e2b6222dc06f03160154055866b0ede1c0c35a86850cd21db432b85ed089e17d42258599088e0304010845b1a0a247437a83d888b701bc0c58055015619b43b486f90cd61dbc342802100c6189422d82fd02aa2b2c073801101d615e41c291a118a1116e037818b00aa02ac33687690df247dc33b8579236e448c8ca8209192d07ce229802100de01540f9845b131e1bf467b8ca319de0634030907f19e246fc18b90d9015619a4335876d0ede195c342870318fe0ccc0098bf5073e33f24c7c42d0852315237ec45b03e646fc18b8c1b187e41fc037818b00aa02ac335876f0e06008456183b31a3a1bf463d818b00de0084335876f0d0a0bf40aa80e700c2018c4c78d1f098e044a68ec39f00c201bc0c580550666004c67ec3970aee019c2e046fd8cd61dbc381802100de1bf48fb4ce581c2032264ac055015619a43b6865700d200142e0445b83e6116c67b8cef089a18d631a90d898ff0f7c1ec8cb707e614846014bf5a0fe33c4010806f00aa18a43138333000e004419b806902a233b4104816719220ef42b8804f182610841bb445b884e07cc010806f00aa062c5fa8317015619ac3b78703183641fc61a845b0dfa31ee1ef863b1a291bf631d8d1519860f6429083f31815116e0f9805500422fd4213806f03160c5c0558c351836018c335876f0d0a30fc22d83b3073e19b43b486a701820ccc008801302aa0bf437e84a3073215dc18a81f88dfb109c06380c10176189404f863b189e330c68e823f098e1bf261ac66b0ede1ad4342818b00de42ec8fb83d7186930fe657863b196130d6335876f0e061a140c58427016a02ec010806f2176) (ReplayFast.packedGroup 6 0xc5c0fb81f3004201bc02a86250cee436465188951292083403c85770d6f43042e0824122e519de076831700de015405586690eda1b0c0fb81f30cee18ec152820d17e632ba33bc67700f203b418b806f00aa02ac334876d0cae00840f981f707c601842e190bb1962083435b8069073e0ecc1d78d1f1a060cec1ca84a3098e027c62846b780de0154055866b0ede1c0c3428021006e001c001803907b205443888c0d07de059c120809a8cef03b418b806f00aa02ac335876f0e061ad4342802103e60f8c83f85c300c61adc2988bf3241219dc26684a3013e314a2e1c0ed03e600843b891b90b86225686c8cef196e41fc5b745c3a37203b40f980210286225422585c2912b189465d82fd159d1dc607681f300420f8c225864b004207cc07681f707c641fc18b80c7017601bc02a86250ee243646518cf1041a2e6c86085ab048208ec65b4771804207cc07683e30896031c05d86250d6e08ec1208711187d1d8631d8cae8e2301bc02a87108d6f03b40f980210286170e351863b0b2f472c2e143e38bea17b41f18d0c83ef046407681f31992334466e81f703f707ec0318531099a12fc91341f78232112c0fd40ed80c618948f881f301da4814227844d0d6d03b60f981f700c6165c076818b0312192c67785d5a20e3102076c1f303ee165c08c806f01da33bc6518c7904e632dc077c1ab23d903b60f981f70b7a0464010806f00aa189413a80ab0cd61dbc34285d505fa2b340aa800f01de03b43b08acb0a96182c2bd90d70e8d1d862c48c69194d175608c806f00aa07cc0fb8275015619b43b486a70b2e16b465d870f00c216241cf83af072e0cec65c45ad852231e42ea85771811165e08c806f00aa031c227844d0c96329c677827f041a02ac33687690d4e31d46538055222630220fbc5bd0232008403780550c4a3324668818b20fe113463c8cd30b2e32cc8dd8c9f193206ac5668c69015616b4565866b0c161dbc2bd86850e8e05543b880ef01da1d820f9c119004217d42f6837f03ee07cc0048abc87c716644a441f383ee07cc1d4802100c6015444a864b21b214c44a484a307c522560fb891f237222525ccc2fd0b85247e0fb837f004217d42f68abc900b332466e81fb8c76336a0fbc1f321ee04640f9920500c607dc0c5864b0a62128c0fd41f783e60ea408c806f00c601540fb91f5015619a4336876d0ed2195c37c86a70452170c17e8ca3041a325486180690aee001c2ea8385017e128c0858117188108a60378055023247d4055866d0ed21be4335876f0d0a088401080630c4a46ec402815501ce00440758385234230ea0fbc11903ee08a464c8273194508a60fb81f3075201bc02a80ab0e1e471c14891fb04511c3e0378c9d041a45ec64a41f78232332465991c705221c3a0f9c119004207cc8dc81f70012247c0c5864b21b232dc2238b6f99e22b0e2d58b9a923f04640f991b903ee002444acc0f123d170e0108625159d07de06380630c4a113c44a80c700c618941938449018e046403780550b8611240f991b9018e04640378055196e32cc13a81f683e70dfc01085f50bda07cc55ec59921b225265cd85bf1731247e03791b491ef332431d8cdc8cbf197c86c41f3818e018c312844f03e62256193864a83e7031c0318625064e07ca42bc0c721bd18d617e894683e7112406380bb0752046403780550c4a18d40f9823f03661c3c6518cc9192209cc106803b18891c3e08c806f00aa32640fb46358892031c08c806f00aa170e8fa81f7815631d411441f3818e04640378cb3196e327413a820d18ea325208cc02100c607cc02f82870232109c0fb85d123ba436421a863501ca03242e188568c6b3464687915d0a5907de213842b085e10a44c790bb0a5a165c8ae8d04823307cc14380630e1e07cc14380630c4a0c9c0fb811903e60a1c8dc805f0042018c37385d111ee252431a889491ef33cc86c80e519f22af406446358c4a18d244acc3119891b9e44a869d0dce1bf431d86a28dfb33cc21f8cee8dcf1a7468d843f1a191a76221844d1a0d07de0f9828700c6189419381f6840302ac37e866a83ef04640f9828723720084037806300aa07dc2e88c0f015619ac336876f0ed21c0c37c8ac30d3a247c0e7852d22ba08046608339111a23da34ec06f00aa07cc8dc8287023207dc2e88c0f0156017c01080630c4a1a7431ac2fd100e18ec06480e51a3507de08c81f3237201bc02a863515b2303c05581f719e6110467b41f78cd61dbc381811915b207cc8dc802100de1b9c0e78441088e07dc4468d0e95b3113c2218d188c6b04640f9828723720084037806300aa18d460780ab0cd61dbc3818639158732dc67990d919f22234678469d8c7647da31ac4430c7233ca08cc1f3050e018c387811903e6018c14390de823304640f9828700be0084031869d0c6a48144a490d919ee33bc83f8bf7157b116c6784949850e46e402f802100c6189435185310a5a48248ae891d05fa2b3440385ab17ee341248eccbb099a12fc8f946a38c4a342c6618d2120fe0bf43518d148c6b247431a469d823207cc8dc802100de018c02a83a90d3a252460780ab0cd61dbc381891f196e436467b888d0a5a4574678491f8cda1da437c866b0ede1c0c34281f323720084037806300aa073c298852d094645741c282010022247a0e7c02100de)) (q (ReplayFast.packedGroup 6 0x26da0fbc0ef0022109c076802100c61894679920505fa32ac1ee8d0720fe343c21981f7227d0f760088427240a03b421884371a1e18f468c41538232054c66440ef802203b408c802101de477486c8439086a3154339832f20fe295c6784229802247740768d1b1a3210e421a867320fe343a0fdd10119b903be008806b196e03bc8b283cd0866252c66140ef886e478446b8cc280d7109c8e38c7923d1004608c802103f6004407790d90012197c114806b045701542fa85ed0c4a251c4bf85bf044e16ac83e897c8453046400880ef0012197c86c81fb01da0084037814300c601542fa85ed028a08a42cb8c9d041a25fc2df897d0b320dfc8b2913921ca02ac32390c08453018c42b8010828b297c65f40ef8022018c3dd401183f603b408c802100de018c02a81f301de46e485e80ab0cd61dbc34286b50e06051411483e3045633cc86c8cef20fe33c422d85ab07be0f74008801307de054411681670482091460180e3013108ae37390bd03e601bc31282fd159a055400780e901d608ac122914b185e314c31d85ab0d4644cc68243e38452051407681f300de01540fd811901de46e485e80ab0cd61dbc38186690eda197401083e319e643644468cf100f6433421e912918050f8e5cc822981de46e465b81cf8232054e010832f14ad051607681f300de01540fd811901de46e485e80ab0cd61dbc342829502a6073c0a28cf2839f0a54076802100de0bf40aa80e922d230aa0a9c295237232fc0a2c44323c903be07681f303f60084037805501de0c5c05586690cd619b43b6876f0ed21b0c34286b50e061a9c0a28153039e33cc6778ca321b241fc1068cf122260f7c2bb8337077233b20e7c02101da0884373831703e601bc31282fd159a0554007822b048a452c86391511961054e0a280ed03e601bc02a80ef062e02ac33787570e6619a43b6865703f60464010806302a633cc67786fd194632dc030907f180e083467880b3039e0ee4676803d00d20e7c1d8839b19ea128c25f852319ed073e055866b0ede1c0c2bb85c1078217520a9c14501de054c6588bf30ec1054e0f9806f00aa03bc18b80ab0cd21db436190c703f505160f9806f00aa03bc18b80ab0cda1da4353866b0ede1a140fd837f028a054c17e8ca321b208342bc911282a717b42fa8599004201bc3128acd02aa2b2c07485bf185d0516077831703e607ec03780550c4a05146518cb721b2083403c85790d6d051601080ed01de05140f9806f00aa0c5c055866d0ed21be40a98cb1193a073c82e8760839f031c21e91d7067232a20a9c021023203b407781450bda17d41bf859903e601bc02a8317015619b43b486a703f6018c1068153039e301c05985ed0bea0dfc2cc802108aa008408c80ed028a0dfc0378055015619ac3b787030cd21db432b921d0a56345c19c83c50b85073e1bf8625198a456c2bc83151595054e01080ed01de05140f9806f00aa0c5c055866b0ede1c0c0fd86250176031c2208153045208ea0a9ccc51862073a0a2c5ed0bea0dfc2cc8cab08aa346a077c0ed03e6046403781450d3a0f8c8fa85ad02a603bc651415380de0154055866b0ede1ad434280ed0d3a07ec08c80210c4a0bf4403815502a6003c0b3822b0482091412191ed0c6916b607681f300de04641f191f5028a1a740778caa87c703b40f981450d3a0f8c6778c79196d0f8e1f180ed03e6051434e81fb023201bc02a8275015619b43b486a70b5a459464e870f073e01bc02a80ab0cd61dbc38180ed0d3a046401085d10b9602cc63485d588da004c86941f38316060463b4145828a07cc08c91f503f6008403780550c4a02ac335876f0d0a1ad42ea8ca305fa201c0aa8153001e059c1158241048a090c31acbf9227a321a2eac66d0ed21a9c2218055191107ce0fd80ed0042189465581f319e505160fd802100de01541f18443220a45bc65b818b01561c3c335839f074a1dbc65c86850e0614ac0a285d1101602cc2e1c3d907de11b21f1c1fb01da18946558cbf19e609fc03c82910476062c114c2410e2107ee07681190042018c66b81fb045233741f18cd121fe10fc2cb8cb30b5625fc1e080671619165e1478c0687c7002464f8cdd0bea17b4313862506fe15e42cc8b97159625f410483e3044216ac1138cd313ae433413443e399660a3c646422983f603b408c916d19ad07ee076811919ae0f8c1148cd1087e33240fd8cdc84530464664818b00de01541f18cdd050602ac33687690df219ac3b7870301da335c0318597237232cc11488f70756073c88e8cd88b2f337466b8805088241721f1c11901da335c2219205023233240c5806f00aa3264055866b0ede1a1408c8cc9031603b466b802100de44148dd815501d23072076c1190042018c31280ed084e10ac2178429131e42ec32d90f721fe165c83f913319e232a41f1894a8b2f10bc21584292176263c0108625194e33bc682820d238e18d446b43e398920bf40fbc2e1148507ce106863481db046401080ed03ee00240f9898100d7083403541f383e6046407681f70012436438980630c4a0f8c4f48cb287c741fc6698021158507de07681f30042018c31285c303ee46e444a83e30c762b3c35182fd123a14c21f1c0ed03ee46e401081f3112a050c2cb41f78b8603b40f9802100c60f8c0fb818b0312175432541f781da) (ReplayFast.packedGroup 6 0x67c87c8c2d0a06320c0928ce88157018c87c82890c4a0c9c05b817f033600445e08bd5179a0b7c055422f8dd61c1a0fbc01117862f1c82c8bcb177203ac020816b019e02040a8865d0eda1a0a055c011179a2f3c13c85ab01562fb2086c06d01a20924020808080c7043403141cf80620dea086c01102ca2762066c05700b230da055c07300b20044312828b23262f940a38429015619b43b486a7019a07e40d281ab047e2f3a066c28b18e9018e608801117ae00445f08063019a0cbc08641538362079a0a2c429086a346a086d1b903ee1b141eb40cd80222f5c06680110c6e2fb2066c0cd00c60a1c65640cd80222f5c06681ce81df10cc21a8d20819b018c8dc919300222f3c17e815280c7241c054822907ba030c05b8063065e043431283df033a033411d80ef0c6e3212077c24114ae32640c5806f045e036c8c083d501de30dc02b86c881df016436440cd865e326431280ef019a31b46378c8518660b840a240cd94ae062c03780db23020f540668057015619bc3ab86e90c6e062c6588cc505c247fa077c62501de46ec55b43dd80222f84031810d07ba0f441ef83e307d300445e343e3993200445e690d9031601bc06d8059086a02ac33687690df200441f185310946027c5e0913322222f7a1f1c0790022189406384410476090444e43df821a073a1eec063065e04341ebc0110c4a2fb45e785ab05fa2ada117c63719b90436031810d00f20a44312823b047e06cc120822100d632640c5806f07a200445e6914922ae43d2086d1fd021a08a60088be0821b018c64c818b00de1894197810d193a327c63682fd01b6200455b8aaf07aa02ac334876d0d2a068c0b48c18821b018c197810d08863264114852d0a62128c117915505fa0f5c29b80110c4a2f9c8a48ab7155e0f4c1ea8aa9013e10442318bc117b62a9c89983a317bd0f5e03183d0845f0164314862704d205e411783d1002218948c88bb887a300445e8422f831601bc6598bfb18de05ac06881a311b6236434d83d5232d08ae33780aa8453018c19781f7802218945e7905905fa2aba086c0631932062c0378011179a2f945e78bd100b2037c21480ab0cde1d5c37482fd031600443148153089e14b429891ff0a860b842618bc080c730440088bd700222f840fb83170c52018c08691b70a4205e40378011179a2f045f68bc717962ee402c82e1086a01040b580cf119244c41e988c2821b018c0fb810c80c707dc031819d039d07de8fe806282a718a429f80110c4a4164564414585fa2afa086c01102a62f3a031c90700c602a60088bd680c701bc054862500c601e4142823f004a08ec1208521236e062c0a281f7002204345f041f781ca10fc064410d80222fb421a8bcd00b204320a2c06f031602a489591190c4a018c03c8285047e009411d82410a4246dc0fb814503f7039422080c883ef02a40e7c01117da18ec5f440a980222f0c03191d1089a00445eb806f0152464c0318079050a189411d82410a4246dc110911923d205160088be1021b00445e68be517962ee413f804107e6034c053d12f0109018e2fa85ed0c4a029c0548c11031606243258cf1194632dc86c8c41226616ac2cc8cef00c615e40a58ad4815302a462e83d1004102a61e8864a814f00440a280a7182245540e78bd70152189417e81531952312468b8059035603ac1708a4b0c7616fc68a81f9089614c435584a30e6a19ec086415385fa054a0e7c01117ae17b405385f50b32455460881450c4a0bf40e78ca91892345c8a182e11491073e8aa80a718220bf40a28153802218945e68bc11a262fb2053cc11051605148aa80a7089a309a053d1930bda02a488185f7223246fc1e8842709b6029c6788ca319de33dc6208cf3067212bc2818a7d12ea07c41c581530a3d029e1e891bf23260bf421386290a7e0f5c61681f701d632a46828d15039e029a0fbc6250a0630b465782e1148905168aa8145182200442fa85ed0c4a2f345eb8be117da0bf42d58acd20b244cc2cc91c117bd05168df91930152113c0a281530c72320c06e8ad8839f343c06e8c7c82a733cc06e8c76828f00445e380dd17c902a6054827b04f2328a054c0a9196d05162269119084e440c055866b0ede1a142278011178600445eb805d0022044482c81468233112490240cd819a3142077ccd3196616ac66e40eda3ea42f465940cd8b5630e2008c011182102a613f8c9c814f0b848f140a1a1da195a010c18f0326313c0b28c628023004406a80d718e2453400880d5004231da031cca321b217d42f6859919de15e45cb40218c4a0084031801101ae03546388011019a0354117406385fa251c03280118042018c08c8011084e02a407780a121b200240fd82290872453c2cb9167041a08aa050c0ef22da0464076801101de051421380a7004201bc3128cd7240a32ac10680a1128e089c4bf41458b7a234c0a240ef8232008431280ef02a60bf41978aae82a700440a991dd01da45dc86c8cf720fe10e4339415383ee054c14a916882a70044213806302a6073c3388cf719de14c426684bf1899054e0fb815301de004421380210286018c3148431086e0f7467b8cf10a5a31dc03d90cd0a560fa429b846302f2300c67f816b11c90f760088437086203b408c802105fa0f7431e8c2887bb088431386251a2a43341348c0b048a))) (q (q (ReplayFast.packedGroup 6 0x30a60e48bb8984f01d403c80771c5e3d640b78e7c98470c543f94c1d8a921572606c0b9015a0ab2601cc031ec1302e6068c0b1d2a05b471f4c0d981a3d7260dc6090c6110862378420983318bc0bc4c0f8c32188a606ce8302de38ca605c16902d63852604c16d1c81300e72b816b1f0925be1438c0292cb013404b41c192de25941a9895a837f06fc0e08600980f18040e0830e980b01c41389188980706c40fe4805867620125fdc57907112fe603984330d6d102628784090c612fde76883af1d992fd614282ac97e710fc2364be580ba2f925f6c4e7156d2fa62a485608ecb013c3b24be787e60fc470b4be580c2134a5f0c50307b12f6e1228bda97bf0ecc1d78f4897b7020488591ac87b716ac1ed4bd780f20a3c0644bd581ee429a5e8c04f00692f3e2ba85b50b6e026a5e6c19501e2044a1bec44506f92f2e13082b181c2025a155c2b101660aaa5e3c517178702440be4bbd977a0cc25e0c44f09b12ef63b485429773151c2ae4b9b8ce61ce25ccc50d0c612e5e286849896df0a3c192437d86860e5a1b9c373003e0df256cc0e3012d2b5635a82c8959f17f42ba4acd85760c3a565c1dd05b12b2615d82d895870dac24f4abf88f6127255ec36709412ade23d849a955f0dac2ba4a8f80de01cc4eb84770e5a19fc2464a7d851e0c8a52fc5510a9e00d252bc4530a7d292e1bd86e49493040c0b946858d0a1cba522c2b7060527a6039807113b315242d949d788ee142a4dbc28f060e443a005c0590df6447c8659127001607d24c7c01b03c50eee19d83bb072925f6026809483231bd41f6833d20c506260c8818912f906464c78eff03223da24c7c18f0316064c780497d831a062c7a0494ba2821bda050c387014201a248fc91f1b860a0c6e449498c1218140f4491f84ee09d46f2491d8a2205f247bc5b90845174605a80b30ba1236e07b82bb02b923660ca811091af0cec266876091a7034c02183f70109232615680c708d9230e05882ac8b270f2438345918b22164c300489d8a2a18c244ac347068a1802446c33f06e9215e21f83968e630984398473f81c21cfa405c0e5055d20161de839690030a2415647bb805204423cbc05d033603223b9c0e1055d1cfe609825d00961cfa3b8c19d02210c760cd828906520c723b7c28b05591db6072846c8ed70c6c06447698512067c0fd4763833e1d8a1b1c4e908f60d8a3b3c33507090f5e0cd805d07ad1d9619f83788ec70a5c834476188960e523afc5690c011d7615b82fe8eb7144c24d4759806607a23abc43f07291d4e16981e88e9b15c43a5c6210b511d2601983768e8b180c318473f812e1cf628b81768e6f130c08b47358c8a1b2a399c335070d1cc620a80968e530cec1de83788e4b15c41bc471d8d4e196a38ac3bd0df91c4e0718411012d0d0619d8378867f0d0419f860084c7012c1318419012d1c4620c86308e1f1b5c365470d84c618c2385c51502f11c1e31085a68e07446c1c340a780da029a2e0c0590b811c0606791308dfb018483d46f980b64422378c071235d036606c91de854b09d4152409f84fe027a36ec0610db91bb6312908080d7088403546eb8856481a374c01120b101a602a8068829f01bc0a7408580da0212116c07104590546037815082ab01bc0aa438780b60e1a040c06d01010f6e03983da870b016c1c2438b80b60e2a1c4c05b071107e602c81f883eb01640fa43d980e60f62041c06d010508c603882308dcf1dac3b146db8ed61d2236ac76b0e491b163b586da8d831dac39e40158ed2005234fc7690d3d19d63b486748d6f1db48d446b58dda1b52359c6ed0d651a4e37686928d031bb434046ab8e6e1cc2353c7370e511a8e39b871c8d431cdc38646918e6e1a4234ec75d0ea51a6e3ae874a8d0b1d7438546838eba1c0233dc75d0e7d19163b986448cef1dcc3a646738ee61d12338c6eb0eb519be37587148cdb1cd43ac466b8e6a1a82320c76f0c8119a63b786f08bc31d9c2f0465b8eca1782322c75f0bc1005632280148c83190400a43d583020f5232bc05f2339192e28a90a08c8f1864852463d80f2421a04dc0750135025e03a809685b3182416c43e780f60f9a1f5c07b07d507fe02f81fe83fb017c0fe423f80f208fa11bc079046d08e603c8238847b01e411e430b8c4a0c2a24dc60709350e5e030839682230174088411780ba045a04ac0750129024e03a8092813301d404c411580ba0452089c05d022515d630285748943181c250449d8c0e127224cc6070931127e303849e85af182416b42db8c120b6a16ac60905a9188e301862286231894188430d8c4a0c32184c625061118de03b904882bf01dc0af415d80ee05720b1c07702c50e660308398873701841cd439580c20e52055c3cd015500860c580208c6b00443cb45d58c1241da2e1c34320e5080e02f82028b7b00445f445ad80222f9a2cbc01117c9148e0088bde8a4300445ed451f80222f5222dc011179911560088bca87c700445e043df80222ef21eec01117710f5e14b916087ab01bc0748169029d0e76368837b8eba1b0216fc5b904cd08ee0118031072d07de030839c8157018c8e98063051201cc312832702fe066c0cf80ab236e14848678241002207dc5e040ab815608ec03190f905121894193819b151e00445e08bd505be2f3211dcc1100c60a2431283270336) (ReplayFast.packedGroup 6 0x315609b8e6498a7017c09581211a7d313e15a81cb0a8e2ee430990d090eb210c271881c90bb018402e847b09ad20ce41984e5103920de41b81f10fd51fd63fa81f110b91fc63f88849818202f429647f190ea313c02e8f530fe221240918f9c989f21d43f88c4f1092017409d8f12987f1fd461f885c989f21d43f8812b1093018402e8e011ae212ac6f947f180ba21d403084d310851ea642487f103e21ea2096c0c1017a01740968c5318aa04ac6278f3a98ab314c06080bd189e406a629c12d018202f402e8129027e3d4c627cc0f0a5d04b606080bd00ba303c2978e011bae04b46b84c399ab204b46c64875987221d2624c1351892313c628cd45024a34da627c05d0262312e08d8d629893017409a8d591a76047c6c64135826a04e4091812f1cd504d609a8e930252398209ac11d026a3c1a43ac621018202bc2378874988f04740918e9c988335c46208d9a9873030405e84f10a5e30e2620c11b1aa530fe0f887ac9873017431083c920323d440948dfc986f1b341654bed824604bc7384bdb8202461436986a30ffd2b5610682091f5923ce56782d490f3077416d487580ba21d479b8dd302463e2a43ac05d10ea35b40928d9690eb04e40948f0e90db08347f34853818202bc23746f98df207d2423c0f702ed210619a83a3070920f614081f48d7741d41cb4671889a0e5a2e4c28d04aa0ab20a7c40b067a0f9a007c1bd0ca1000e17e82450ce2053c001800f0b9119c634586890d72198c3788005010119b628181548b9309c45ed429d86961802116c0730b5606ac11681f50b921ab2116c29d045a1aec2e4c6710b910a7614e866d0b9120d6276853b17ca412a418c69d0e5d20ae41580fd020223ca415c8b301fe2852411ceab1d5e12ac73148118c4a18c22b0c35509261c6c38f867b0d6a15842ee82cc90130d54403c5490ab5200e288853e8ffb436414b85cc8ff318bc0bb47f38d421d023f7c2bf05b11f9e2dc809104d1073e00d81ce8fc7013404d47b7902202e40bd88810ffa1edc43a81f10fce21b443a87b700ea01e443c854b0fde1ce45dc855b0386072c13587e30b720b5441585f306ae0d4c311883d09ee208a3f7c87510f2152c30987b703e219cc2df857c8fcf01d403c85b70fae09a413587e30536070c175919b22f11f762a4855d0fb32b543a147d780ea01e42db81dd04d51f4638b872109691f3607f87fe817305ec05c80b7015a0c9c156832a8f9313c460747c789de303a3ddc4630a851eae32d87a78d46122a170ce931d0205ac709417b85c205ea3cfc4f309311e562ae87938cf61b423c8c2b521211e2e15a82ca8f1301d403b90948f0714345f6466d8cda46223bfce8b02d6382a3bec29b06260cba3bcc2ad065d1dd605c80b700f61c56193806285c321c417045d987a616ba172c3d30a090b8605c802b0ca200a417982c50f760b8417285d90e2a03f43e3471585e61c52180c4eb06011c5603b80fd0f921e7c3ec81490e2a042c090811d0fae13ac6c1471580ee3bf46ab81f100ce1f742cf87cc8bb3006405c802b0ca202ec016877d0ef21dd42ec83010f16042c3c8850d21321e0c55e859f0f2607a43ca81cb03e23c52180c60308f62adc30c8abf09ae18a438a42e585c200a4179802b058a180c17487bb017600b403c807707be0c043be877f0ef20ae416586cb0dae1764172878b08f6186455f871509ad0b9615c82e48bb313d43c843018bb20b843dd807500ee0c0440484f50a1a2adc401810b10810c062ec82e1017200ac32887bb00ea01dc420810b06021e2473b885302921eaa3c4c1270246211c2758d5086030c042ecc2e105e60ba43dd807500ee1f9c3e38841056e0b2c36986910f12176409187f909ea35423c4c1270bb305c40a487f285c30bcc17487bb00ea01dc2ec82e10fce1df43e387ef056e0b2c36986a3108230dc23b87f28bb3176407f80fd0fa117663bc81010f110b8617080b9005619443dd85d90f110b9630a810b18720b922ecc7a700ea01dc42088530216049c09188311aa213bc41a42e185e602e4015865105d21eec05b807900ee201c3bf87790eea0ae416586cb0da61b5c35188530bb234fc69b82e1064e351a2ecc2b9024604ec61c82e50bb21232429ce8d1a763984170820d1d2a0ca4748480785e60ba43dd88530f920ad416586d30d4601d403b8841100e11dc61bc48d024e04ac69d48538f7601d403b83011082214c0a48d39024639da420ce5f1c0a05ac73043018f760ba417980b90056194418084ef1081308e1e0839690831eec05c80b700f201dc1938841187239b2420c07710820b8461f8c229083351c0958ed886030ae403c8077186e0b2c36583011872042c1708841187f052473d4c399cce0bf472f4c3780ee1f643eb81490216397a180c2b90dae1b7c1808149108230d630a909a8fff11d4270848c82f71eec40987ff02f61e640a4885a9867185408584e101fe12d4849848c90d3089c1e98c331fc505ee0bd851110d130ce79482e11f8d30c62468c2f8596309e35a871e8fff1ffc438879882f701d403b817a90e301d403b81748fff1ffc43d8227184d1ffe3ff82b90f860c5403a807900ee0c0437186c1185e09a413285b7038621c460e887a985f0ca477f8f5d024635f23ddc0b70f7530b628d85068b0316043004949929209aa615c69d0dc9)) (q (ReplayFast.packedGroup 6 0x5f2258c14f00ba2efc23883e3106631d41cf8caf053e32143108c9d1ac21c4402e805f1aba0e7c013801706ee15c46ad82050f5911c60a78c7500a60e7c238869f074a12c429c805d07c618c4256812f1e1512c602e84b118851a7e238805d029e0f8c4198c75177e1a7c65c47258a0635aa34fc39f095a2fb2238c14f106631d41cf829f0c421fc423841d18cc21a7c0e8447198ea053c14f805d073e1c9425883e30c610a7e02e8c25074a0ea47a3414f80a6047414f8cb500a620cc1cf811b07d2188423888530a6e14e46cd8bc5029d214e029829f0236311a238c621073e13fc1cf80c1015e1884280847b093e144c2358c46853f0a7c08d8052853f32d414f847100a51ef623b848a88e30e7c25880c1015e04746cb84ad08de0fa465c429f80a6046c63a83a9073e12c465a8053106611c43de83e91a5218846428c9d09fe14046c580df053e2b0c65a887510650a7e02f8d8904e602bc013801706ee025c2ac85710482361c02281a7040a074434f86c7053d1ef623887bd18e91fc62b685a88f7b0e7c39284b1004e005c1f48c87075234a41f4839f0e4a12c4388447198ea114c1cf8cb510661fc424b8cbb0f7a13d442984710b51214e1f4839f096232ca3dec49707520e7c013801707d2188442983770ada1ef2429c45308e2214a3dec017073e009c1bb807d096215c464e8d8704da362c12487bc8fe301f43f88cbb804e03041f647f1873e1fc4013801706ea114c833906c980b46b435c8c04997314e43184cb782de05a471b4cb580a6047465a4bbb9776030405e806100ba14b42694cb580a60484029811b1b3132ce0138017190f321c1bb4cb18e4a18c2642c027002e105c6584c759966321463a4cb380a604bc63a4cb1892e0dd264cc2091f5d31fe0b780cf010531e628a8ab68e4b009c00b850d0e4931d6029806100ba35a408d8d92988f01846c88d970742364a0a7c6310a36053a612c05d1ace0e846b6414f8c5e053c29f4bed873e01741f18bbf1ace0e846b685390c4218c40a7c0c1015e053a042c2490109014e02988330c4221f25f2c1231c1121d63108853873e16a2421c71f0d6a0b42029c843073e009c00b80530a1e14341ba8bed00c2214c6a583b11dbd214e1d583a31a91014e429884300a6146c5f2839f018202bc235840d10ea2fb60308d511dda0e947724bbb873e21d2429c06110a62eec77683b31dd52eee1d583a91de9214e0308cb11a95210e029851b0a7a0e7c429851b17ca2eec5f688750a362f9402e8d6f095e210a5f6c05d07520eac64c4bbb873e214c28d8be500c22eec43a8c79207d2eee28d8be500c201746f88d690952210a437c1ab0b8121960e682d1109f1e4c2b1484984f244d2256c0c1015e12b2392c50f06e91c066ad8c751b5912c601380170c0e18141bc44ad881e11b20fcc043048a029a0d7d15f22a906b60558228829f11b42da85a8825b18142da905080a7014c0308d4b00ba39bc0918e9680a7014c1cf812d10a60e7c1d28c2507560ea47718ef507be009c00b8025029e3ab4392857103ce125c8308376829f017c75d82090f5904b602983ab075201740968c471ce904b602e812d17da3a62096c05d0a6e39cc0918e9a80a735140a781ad025a13bc6a883a7074607e46a780531a9106b60a78d531a8a06b41d383a31a9e35240fc886500a72eec1ef839f00a6009c00b87830a561c943f883751a76353469e83ef082231fc03984311a461c0469c41ad97760f7c1cf8d5110ca1e0c29985371a9e21243f88630829f354c1cf814f025a21d427f8d50829f017c69f805d1a6e351406080531a76049c6a885371a9e212421583a101ba18844278383095a12c40d681f9035e01b40398d23029e35320fcc05f1a7e02fc057827f04e6351c8e18d42835f060c8c490cb03f106b66a88d450c42017c69f81a7035e06b469e87390ae2157c43741f9821607e20d6c1af035a1912658cd51074e353a657c39f10a532ae36886b104351c060208700995317ec2f784d6994f18248284c9d993a18c2651c5a90b4e15342ba4c9d817e02bc2d485b70559326e037870099333d3c0918f9a992f1b341684c918a262ada612c027002e181c30283791849323679981231f0d32261d290048e4b009c00b8724990f15b43184c8580c20174786811d1d2d320e20b8630958711ec2898ac298ff02f4011905102bd31f629685bc98f7318c69d8d2302d634e2631cc631a5205b46ba4c6382de05a46934c5d8ada0dda050cc491b9d00160098005014131261d483af200104b60968621106521260308849187f0ea41d78ede9093018441bcd4b07423522419c05d18911e9641b87a48feb252c04147f1804e005c2b683788f6716dc318412d8f5a20cc09687f518b904b63d687b30fe220cc00b8025025a0bcc0f48c5d0412318a40ec10109251ece3d987f1106602fc057805d055e31741068f2f02463e0a3f8c7f11066017c6db8c3f10391fc641987f11092018470083a9208531e6030805d075231de7a581231f31315602f805d02563152419c8330c3e04b2419c83318a630fe2cf8c3e98eb049c6c347f58b361fd2637c4ab1e2931b67d282131f9531a639a82c890bb08141048dc68fb31f645dc483390ea21744194c6380ba3c746d681231ee5317602f805d1b6e3c940918f7c98a7017c02e8c531aba) (q (ReplayFast.packedGroup 6 0x1d403d80ad017610823e5c0170f9533de67b8b5a99f301dc0158cdc99ef2c5c26f8b7c99eb0c2c186807919e133ce03b80790619056e0ad8cdc99e30b04161803498af41fc37a8c5709b5317e62f842299930a1411c486385ea188a1a4c3491752192c294434986922e9c57686050c4a14543188cef17222ea459c83d30ada2a6c431885f0a2a33c45bd851d02163d3408b8115018602c4062802f05863322678c47b09d612623d1c0c3033e423a1a4c51519de0fac1a487a299df18142da8cc098c311e463046cd85921b343914ced83ca3c7a674c33d07d52fce23d8bf28dab1b54396491b839a246a5f9c4eb17e53376187830b051e08e266dc1cd1231336628e8b7499a70ad407e82ed211a05ca3a8c79505a11b6e3a886db0af91efe3df82389993032411c831b06111e9e23b874186aa20243d38740998b11d45b947bf8aa21efa661c2eb059133063129050996332c438d848a93b3044426d422184422762617c4e50ac1124e6178492990b32143a0455b86ae156a65fc6d10cf62ee265ec2b50c26191240cc017103132ee15a82c8996f1e4c1684cb5985e1afa659c603102132c633d88068fe71fcc403429d86920a7248dc1cb123532be2a585bf0b5d3276025809499330b8c387878a990f1e4c1674c858d46124a63fc1cb177131d623b847516d531b630b859898cb186c2cc4c618a3a141262fc3ed087a109262cc0c506490db6289836d093d315e0628110988f0a1411f4c43805e00c411f80c707d927a606180c513d130ce00f81e886970d2c1f64bfb8a1e1d125fbc4ef17e71864268475da13e1d7256ac491148b1a8c3a049e9847e00cc1f649d78bf617bc2684965832a03c40af494997ee351246cc5bf163916ce28e85b290ef16fc5d2486b82164262430c5bf16c121662df8a3c90ab00d416188438906180241dc47713ae425c24548218a3a2dda407c0df21d1178e2f186308f831bbc19747bf836615d23dac5990b3e0e523cfc5990b4d1dd623184f90a751d561c18eec8e630dbc397c1df0ae91c567658ed70c763b52384c91502062d9a378c84309251b960dc828d047d000e13a80028d8f16d483546bd88920fb20a7c437029d1a863158948810b01040424677841e2b52336c18d0cd918e621c8bfa8b8b03945f945b388ea30ca285c27b0de10a9606d82a48a1314343cf44e9837607fa1fec03f18fd0fee0cd85c4854303c446c425b81c61cc2060c01120e102fe037807318c241fc62f807118b246e462b91c718ca17d42f685b2817b18940b1803102c203141f6819700c5009e31280bf017a009c06083ed0e29095615d830881f3066407c424d833218da04ec6250ee900063f0806f00e601b4038850910ee096c1fd8e5b1c9a38d400087c1049a1b94384880f060e18e472c400180da01c40398e4d0d7a027400080a3048216dc12c825510d6390c72989e903960a843aa86c70d42454c1fe835300d234ca1fdc25b0fc2142435e83ef0c5e01bc039806d00e20fec3e0824d0e5e19dc42c907f0dea0fac28589d71c9610f419e834908f220ec7278e49093221341d084e910411e8e19e849e8cef1bd4063823900660faa12dc7e10a1218bc33b825b01c614fc430425b90ee096c35e83ef0c5e01bc03989650f82093439788590a16275c239849f1075096e35e862f0c56189c04e8001014601cc0368071048216dc386826104b621ac7d48fdf13d2072c3aa82a10d421b1c1fe915306a601a46dd46778fc2142435e83ef0cee02d437a46778d7a0fbc1fd8097003e0faa1fdc8770d7a01cc03685b710d627a43aa86a107fa0fec1ab835308a620ec410867710c11c260378071148919de31787a28a1321dc28487e08b6715e42cc88728a131af428d850907de18bc2d985ba849b01b4038837b049a071c3da45b380e601c443f87bf0e1219dc2d9854b0b3621ca413c44b097e0eea3dfc87f00e601b41fe83fb08a61efc2a188608f7f1efc41d83510b4220823dfc4f510c1142603780730b6e21ac4f487550d56142442c47a389e614ea3cdc1b10ca11af635e85b510511af635e886a8d7f04043ff455d8396157235ec6bd0d7e16e441389e90a921d44360855d03961e8a35fc7bf13d215243a886c10aba072c3cd46bd80de01cc0368071039a093435f86bd0d821cac33b855d13d2176c2858854984b17c43114c0989d212625f6c28724312f16017801b03d12efe00d803106f232441bb4bbb836207fa4acc2bb06151be60718098800b001437c489f889e222e0cf852c91070d5c5f44875996e30247af48538a1a126a420c0e50a8120f618782510dd91eb61ab835512b103e607c90a68f1f034c21780a68e23155401a469f86761d5a327c30f064d17362c486708b9731b41068c98896303c485744ad895a12c444881cb113d12c60e381c9116512b6441888b039a221224bc19b064911c62e580c70b990a7e2708b5a829f01bc02d84a7031a193c42040538af220f200bc05d002e053c63a8053053e0eac235c12f1e210a7e02e83e3073e2efc6b783a7074635b46b384ad19622eea057c1331ab1005e02e814f18ea11c400b8d59073e0304057846f07520174787401780a604bc238814f18ea014c1cf80c1015e01740138017096234940b7869f08d60a7c1ba878f092e05f234fc053029e01742588d2502de11c43c785398a2e) (ReplayFast.packedGroup 6 0x26f44aec6250692144430386310a8614f420787a3093211ec4ae49bd869213d452049bb89ae1dc42684983874a05024aec5111aea20c2012c02517ad218e05980b1064920ee0e681cb124520c6288853c8fe70cec1cc47c1889232823d3c15b0692144431282bb05ae306c0be85bb08321284279874a89171474245474188ea25d2355c2890649122e23c908a84430d5c57d415b82b608842f583490a22189441d848b16ce2edc1a485110e821a7627687ba891717ac15983490a2218943188bb7069214442a48a2f173e309c32d86ab0a7205dc20a8143185a200a110c3490a2218943a285bb069214443128745044213bc39343f9882a2472110c3490a220aec11083f91a36321c0a18305179a0cb417481e509161a745338b0d19b6158608085608d3b28944fd8b051459122e5a489c9143229dc0e6810b0c423c721fccaf504430d2428882bb05660fe468d8c8702860c1419682e90916088434e84770f4e274c68789ae8f4f0acc418469d99b615241648ba70da20d5433d855d12b908861108a27160a27f2245ca1b1062272a1fcc349057617cc1598ae509161a741fc87a7039a26ec1aa8ae08d3b13e4431448b891633b43d38add06aa04045c7448b99da08821fcc4770a92289c50589fd0c2a1eaa110c549143e27d450384750c2a4344404415b8d3a315c5db869d18ae056c5cf82211681056e245869d18ae0d240ad85110c4a2d945948b5507a61f04229898316020d4c3f983f8930713b423085bb0dea344431847c196522d945aa83d30a22200c2a1852509da473437a837316020d4c7ca8f4502363b8234ec48b13062edc3e083490a922d9c34e84630e832e7c23b874116411ef64f681cd14811a761a485111006150c28d84ed02ee050c3de89db14622a4c34e8b108f7b11dc283872d0cfe1ef41aa8a6b0dce28323e0caf716ce2e7c30483490a22189460d8cf910fa26f4232845f082a05e40ac87c1180926f623b83490a22200c2a1851b097213042768c070286141c396867f0f7a0d5459049bb985e1ef23e0c3190f820c223d3c9bd0f4e26ea53dc34914e314442a14983869213bc28888838c4a1d14393c543096b105429c448b869214443938c5714f6122c5c38b9d0a3a12d4551448b86921444538822106ae276c5b9847509161c6c33d8983110529c659a8b2f14e22c1628e84b494f71c9c62b8b4d1a36050c5aa8c270a3a29ea544c2b518611c9e3938a888f4705643d14a89973e2e2428e8b670692144455284b588ea349c25a4a2f8c1a183c544493d85e60cb2393c3490a2228bc6438d1b02861c9c49e8a6788ee299c1aa848b0e2e1cac283851d1709299e5828d0f14cd24f65a48d0d14ed1c9e1a48a2f1a36050c2888c870e4e11dc49e4d758a62117c2a14d1b869214440bb493d8e82346a393c54916962bfc306851d08f224f430b886116c20e0c851857b0d361c9a49ecb4b08f229e4301893d028612d268dcb0714d2343e28e84b49a1b1474685c4790969342684b850699db14446434a2f945e2baa643c4f90f752d4e05a8530945f2d4c5488b711a16360c5174a7b896a29ea634c60910752bee1aa8afa930707244c14c578692144431285bb0e89309e23b847916993016232845f01912fa628a849a974f35d41644b8f839a321c5f44a359a2a315a388c61b0c02154e2a9871093bf00cc0f346e7856a183c373434986922ea2138c1ab04e2301239ac0df04ee430225ac61509690d2639a834917451cd639a8d1b15da34341a48d0f0a522e9c4ef8b79146a2a645c781cd021614746764ba795da34342a48a37172227840e68b7b08f22a6c15a82ed0c1e31a25a7cc2709211cd639a8ba693ab3424365473595da34342a489d516b228dc23b810113c22a6c0e6860f056a1cd416749d5969e275225ac10b09692be61ab835515f1360e15a82ed196930c608084e5186135d63c98be8896b12d42834c2f948a2fa2342c68507f12d3e5148a8b169e073415a82ed0fb2167c5c64b4f94522a2c5858b4f039a0bb40808c2e98c30f4c630415b805e056a699c08f0a71328603d8ca08f570d543d54d1b8c060d2428a88111a3616ea694c2b505da347a66dc1cb19b5349e0a181769a37145c8504d0f979a045401782c319b933f6306860f1501301e3128c0719b92ce615a82ed106307343ee46d583e215f225ac6d5096916be41885ae890b00cc242480789222914403483b8b7618c234ec35502020bb459c422187a60d5c3de883b0e36050c34e8221061d2ce60e686f0927b189466e830f005e00cc24281be8f7f29142b1434997520d245ac8d1b0f7e050c2d08cef146e2e9c5c88b3908ee0404396867f19f91efe1a48cef15da16846878b59172211dc51b8101127a05dc31787bf05660b2c36986a319fb12342728b14927b0bc4176893c96732e4467e8b389a1f0aec1798d0e9a430ad423b8c3089270ad408083510925347e08082ca9a3b04042494d1b9a1a2bb23e8c4750fa1346627284e11605345e07a81149a2b111c37a4d13887a1bd2687c6ed05a9343615d8d0b85e60b5a684c72b0a0d341e3958cfc99870ad40e38cc296df0c3c5b7830a996b040465a4d05888e0f9a3dfc30f06160a3c3df4d0386a2421267fc1b3199133f623b904c8f7f1efc11c8375803a00cc1ba4cfba0fe134258bc4e5162d1e8e05b87a28843)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61c02d843703461a5c34a90f322821adc04080e91aae07ac6af82231aca0a0c13a8d73169a110c3b64223832e0c1c0b041eb84f609146b28329169903a66b880e90a561c92082c4f30f06143429f869f0b92033c24a803f0fe201b429581050302068c34b869521e6450407483d501060204111822500b607ac35b42259be6140c6f64223879e37e421b8dec83d7090417d826f044a07ac6de85031b7507ae11b81c5805e0452082c0cf0f062f342e487f1007e1254036850d0c0e121c6c28d7f1b02061c02d833903461a6434b86950cea45045fc808104de09044718015020a069411181c5058e35e46bb823703d615cc40848e381ce04523f8c12f0b93181c28685c90a8613cc27a89088b93125403e891d0b921fc428688e30a7a13cc27a88ea91c7048c29b8d1b027639ca3f8cd8d0f06143429e8d5309e61a7c4718d4b095e34dc5e68d390a5635d447245c980fa247428686070b9238dc27a839f121117263c1839f0d3e01f448e84950a1a181c2e48a931a9638fc29e8eef09ea14ac3f88ee89c7f14dc09d8eec9b1b14dc68d8e3e98bb346c2354a93873e363462e85371c7e0eac5494e3f9aa237f60938d369b1b0e7c68d8c5c9aeb140c6a64d1b8f06143429b819d093611fc0894c5d87be1434303853d09ea37f2484c3df1bf91fc628189088b930e7c34f83df019e01b469c8e8500aa0eac74385371d12061c21b81a30d2a1adc68d8cfb0b923a0a24ac7f11b1a12543c18d7502d605bc286860718ba33ec0918e5e98bb059c0cb839f02c2057c408801b0062103c62e47f19b1a12540b3816b1b8205bc3038d391c6e13d465c839f0fe138de286853d049a126a6e4c43d08d935d62868dc91aea14f2719c5850c0137f63f886308b9309d413f827b1cfe39ec73e80e50b9218c26e4c6070a1a363424a839f02ce05ac6e084410eda0cba6e0c0bd120d1db6318840f0ed9365e13f86b6892b125442984f31b2d366e05880c508d912560b7816b02ce143424a853d049a34e409d8e869b2f1e0c0b7816b02ce143459084f50a7a126c628824d1a35363628685431aeb181c27984f50fe205bc1ef86309217006c48546ef8dde095417b4c51833a045a617c13118a12d366178b4d1a85346e72f81231a71314609a8c50921700c41bb48c5918a22240f8890a851b06e414686509a2306f490c80f501860442687c6170c32170690c80c3022d0036222834303ed002e0058387001a004c2e04d05867a341267dc19b022d30de0808c3699f3119412a86ef065533b6081878a83d7013c0f54cdb8bfe17cc26a4cc58906135a650d06f19f5321e02e8cf501e200d262bc5b90555311602a8c44837b06f40ff4c4b83ee00cc0ff438588620ce41c240e981d206040a84c2f825e048c73440d782463c72034c0d700d130b679884af1fe9301e7ff85791fe912ce23a84b297af0adc3224ba79b6215e46e747758a1e1dd25cec50f190d1cc62dc8730955f16d4557408581a202122e2c3c10b89299e3128a66883f0b04184441d883e18bc20e47038af21c0c0294b8f85520a9c0644b878b6e20425b9c4f30a792d9615f82d696b709b413582a7047d2d560268174884701d403d842296a7135c51784d4800703440014b4d825e046c6b04323833e0c8a4fdc37113f52c467dd8b111f892d261f5806296733f3c1048dca928b07844a2424b844e092a493c1351b1a312c6a2404787a2011c1ee4925925224941a88926966b0d8423e849e9087186c4214b2f80ee01e41874aab80f62aaa58bcb171fc239541238fb0962f2c5c12182491ca12c5e72282451f552c4631d8fc2961b0f4403181af08a92c261428236960b089c17f4047a19e011c122915495f70aec16b4add80ce37aa55dc197214d263e017898e95570cf401a4aa387d6153c19e857488d711ac74d8d511527048c739446b94ee11ac6b74a77823604746cc4a6b9f2e37ac0978ee483db0a3c11f41af83da06ba36ec6dd09ad299e019802f214e436c0628a6387da018a529cdd51fd208347e84a3181622d4a517c44b072d055e0ab8176945b429c0bb4a259ff6406c31d901c9433309c6628b5492af255c76c4945940e0b5a35dc33b0d7524e619d8a069107251449c46779106368c33b8fa0941b03d43004a07857a0afc01a49fb86c2276a389c04d0e2526f60628396910726f44414945862a2512116c281045927be55d831514c527ae58b8b5a93b71fbc16c82bd006926f610982051b61255e4ab8f3e92bb372c765812f1f09255e08e8de091073f2433b8dc08f4f298c17789568f472aac18a8a528ed714443a246c181e6135a283c1f113dd119618c876a82b71444318402582b600943d38bb6804b0d24288815b09ba14f42a187a30a36118c22f846512ba1e9c01285eb07f23302012c02516ce050c5cf84771642141c39686c110111e9e1a4851109ba220a366c6cd09ca138458441918322419a1f0cb6709c22e220c8c19107c241ba201c4030c6100961858cdd004a0c3a38ecae509ca138458346cd969a138c58042c9909e0b220adc625069214440ad86070c621e9c2dd834912ba13d4273871d13d62e745518b87039a183c15a82ed0d9a122a38ec4f50e3a26f24e4c2ed15491c762a484f509ce28bc5528b89056a122c23c871c937b276c59c8a928f4f18941a4851102b6181c31887a70b76) (ReplayFast.packedGroup 6 0x383c017863d055229f201dc0f5122d005670682791c1e09bc017823f0502388c2248e1b089a386419c844f1c42008c13c8e0f04e6384413f8e15014a028c0738031003600a417d8cf1060e381c3368687107a382c0d380150076348a361cc5d0cd90e1e1e0875680d30834034434589863142152c4a3022d07161948e090272384a002cd23038a0a9470e80051c3203141d78e17100a16246ab8e22838b0a9470e81c5085a38840ce8d6c838b348c70481c500de381c0ca8916838b07147068345000a38646ab8e230b120a9470e83bb070e0714706817f192a083c7098d5f07861c1a1ddc0dd1c110e1e6918577000a38641528e1d038a383402c817f018a0eec1c3839706fa0ccc19d8e1b1c2e01cc5f3803d1abe449c62286f3041e0d6470985590e950eee0e28e0d068b09fc1a24387870e357a1c4c8051c2d0e1e00283c31c3100161528e1d038a383402c817f018a030c2158d2f1c0a066c0ca819d1c2a381c7108e0904fe01bc06e9127223e348c1d48389000a129c70f8d711c4647ec1dd4005838a38346978e050336385413f817f032a381c03782a51c3a382406e80591a460ea42159127223e35ac00285790d86388a002c005070e082410783351c16384c3a68e168d87031406191fa8d6f00f470b4389838a38346978e050336385413f817f032a381c03782a51c3a382406e80591a460ea42159127223e031406183888c730e843b34389871218e42bb8c8c854b348c15283459aee3852152cbe51c0a382406a81951c0e01bc0ce8e21038a383413f805902fe03145f88bef1aae357c09c8e231c2618841a28e19086e1adc3618cb91c2208341524cb98792366c06280b108de1dbc2dc8cb89aef066c6bac9171c111a560df823e8b2b036c70441c59a4635b40618bf117de355c6af8e23243207142ca86949ae7163c0fe4d719aae348a6b6ce091a46245e0918e048487383c7058e1104ca090c48b4d6b9a46357e70f813b1c11355e70481231c0a066c70a819d187318ec71043bb878e30e41c343458786131c1dd839509fe13f41a2850d093d34de22681f69a63066c08941c5838a1942116c435045928360798a0c9a5f2f946914d1b824604447024d05878238725e8c18504ea1ada19fc33f17a132362e98e2298bb0bec1934c39866a385a437c07110dd30be1068d22981315e421c911f22b20e1c00980529567381c558c1811c11161e0cd81170986387c1d58d228b03161c2c04a5b8b6e328a52cc3bd0b9926c6044817c85c30b846f583a920710b861d083a51bf50a0e14182e0934f296c18a8ab2933b269c18a89b0827f04fc6cc8f8d02523c4209fcc39025604fc783489994b20c545584247825604dc09d8e60848b091412382431c51091671282451e3122464ce8899020222424cec0fd01fe26725c3cc8d027204a478543f597ce3b8a1f8c3f11de20fd470e43f187ee0fc470d4b2f8a7e1402586c6050c1206c40f44457a30e115a566c30f032e0c2247ac8f5020222d20b0c19902c105762fe82d3057a0afc1a68051006904d607b815c823f04d44938c2f1a76047c6ac4407880e34122ecc54b0bb12ad62da8ab4957b11dc07f848c901b01ec03a807900ee01fc7268e2f07a60524406470b80ea01dc3854ab58a260dac2114a938a1a13cc55e45af89e6214a282c3d30b5e141252ec247048a3a92519c5b920a11dfe7c281231e6100ae03a8079005609a21cec77f1cf105b671c8f5502da3a2a015c075003201e401585b703d20992125c39d049527de0b68e3a935b26b44fb8d2b048634c24fbc245048e3682204d1c90811277603c8077159926b66978d9f049236e24cfccab05990b16019803105891cbe2db83710e5d26160708094926b18145c348e78c0a1824473492f8c0a180c2d446a18bd600ac03c801900ea2cbc35080b8923724bc51981c9133d1d66027875906f1242648d89dd038e2612475d0fb12ed239e12e81e4880b10140718dc8906b18b441a80c891c710444be47f581a60e141f987f4906b149441a48bb91f6040445d489d856e0c0e11383028dab184c36a48698c0e2272413c1cb05d61f7615a87dc8fe31db42cc41bb8ca206ec16a476d8526003a3a4c01d0e911c9615e82d48e07144c1b584988d3f07c415c82e28d2f015434b46998c4e099c586469780ae016c6b44695897a003a33ac62f04d119be0258ad88cd70c5415c82fe8ccf11e41724495889e43da141c495050605b47ad46658a2a127a2e4c47b181112560b78282890f05bc0b48e2c829f036c0a74459956a0c5452e4409830a03748d143fd852208fa1eac43f07350f3e7068e7b02d63a32141ce3d02d238c213dc4390e0508de4c68935039a248a112c1c7039228ea111c22313ee071c4d64223839607244cb41d1862a302a042c04104920744042413d8cd61992098c131027a049c0928dd4827b04c46b1813d1add07ae43488e68347068c09d81231e5d068e0f58d6081af068c09d80d683d7049c6e341a39b5a049c6ad4131827604e40918f38820b00b41bb40e9878a150a01fc50d0b9204cc01f854318ba14f201fc5c902361fc43c18607007e14dc4138c51019e35b41f18d69085603a46b583f307fa199c337845881d31024682403f89e6172409880cf092a01f448e803f02361fc43c1806d0a1a181c29f869f020a35c41f18d69124e)) (q (ReplayFast.packedGroup 6 0x1e4c2af430f8b7209b2152c33d07d90a7e286854285230a4407f810111710a4647c80fd14350a1614288f101fa284a142c0ff020222c2137c91501fa2902121c29f16f908c630287b2845f32bc2a586da84570b841d78df083eb16e423641c5892a436209fc3d30d0a199a098c131027d05562db857482a3089c33540fb856a32d207ac19f0a5d03c60ed82d881ab038c04940cb881633a2003c42d01a60fcc28181510d1a1a24117866307b2001c04140a5866e0f6a051c0e104a62fd2034c33b0729014e02785710ea60cfa01ec46d002a4182005c42b07421cca002cd231c12002c0028d1a80770cec52c401588da143c2374013830e2fe2005cd231aea0054073803101e2381c037800b0196004c711828b052e0a4414a8e111c2a383c706859505fa0164029803b1c3219c471086bd1c3619b421987048077001408b800b0026388c14a8e0d0522383c0d5801500360a2c7088c2f00b203c470382971c2a0bf42ca80f30622032c03780f501ce00bc5f88bef048600ec0aa868b0d121ae4115850b086e090471081e7099e1d7a01dc00b0026388c14a8e0d0516384461782911c1e00ec0d5801503ea348c02c8595019603c4703806f007a19648de843108560e0470d8e1d00d214ac35b403d8016004c711828b052e03cc07882910622381c70a8e0f05fa006c70882951c1a30bc12181ab002a348c0638031005e44dc334850b046209040f383ed0ab215c470d8e1706720f4c1d2803d06b100ee00580131c460a54706805901e2381c1458e110b2a032c063806f002a00c48ac9127086200ea029c0131c4603d407980a48027032c00580f11c0e01bc07a80f3002a2fc45f780131c220a1c05180531a46035483c8e1881ab383402c843901aa46f2029c0a30d4a002c0098e11050e383402c80f11c0e0a1470781ab019601bc00a863d237a03ec70c805300ca348a07dc00b002638441438e0d00b2032c0788e0700de0054051863d237a0eec70e80c70062308a051c0f11c0e002c0098e11051238541428e0f05fa0a1c70681ab018e00540189137046216ac01dc3ed1c35004e0098e0d01e603d401780a303fd004e61785950076388421d8d23019601640788e0700de0054893911f2312432c00280fb1c3215e40298013054a0e2a07dc0cb01e2381c03780150016031c07a80f300622fc45f780fb073e1bf207dcc95188a15dc01e8388807700c407d842f0872387401d8e1881f7165469180cb00b203c4703806f002a449c00580c70062001407d8e1918120eac39b8e1e81f713340fb83950aee0e7c64a40cb81e22aca01dc4cd070d002e0058e1b038a008e01883ec801709bc71184350052008c00281c50192032c2c88e150076383402c80f11c0e01bc079801501ce002c70c830f01f60c9c71082fb031a1c14336430f84de388c21a8029004600140e280c90196164470a803b1c1a03c4703801501ce0c742988e20801709bc711803b1c1a15e41878029004600140e280c90196164470a803b1c1a03c4703801501ce10c418e8e211562161c005431d80b201bc343430f8052008c00281c50192164470a803b1c1a30bc7088d23041e384c194886284df03cc07a81c517e22fbc2c085d2838b164470a803b1c1a03c4079826f038a0f5c6178e111a46083c709830f06390f5e13781c51c1e03c470383d71c32112c222844d1c42386c71185030b5625fa1ebc3d71c3a00ec706826f038a383c21385911c2a01640788e0700de005407380050b9e388c22784491c42386c343c18d04561a2436145cf8356109c0788e07002a014c2bc86ad10de47240c686871c420ce42238e1a87af09bc0e28e0f084e02d42c88e15007638340788e07002a00a421f83d7088238647118e210af20634437426f9a46035606a8e08838b03c47038ab1084e02d42c88e150076383402c80f11c0e01bc00a822b2312449c34490cb223e09bc71185cf088a10f470c8e1d0af21a1c0098053185e384415781c51a451a1e3758d228b9f03c4703806f002a109c01d8e0d00b208ac344826f1c46449c88f80e7005e386c11f82fb0cda388422584411c3238742bc91951a4509be073802f089e11247108e1b04de19b22c8c0f11c0e03cc073802f0626173c2c886890d52113c2248e211c3619b417e86868d53173c07a80f317e22fbc2c085d30b9d19c62668d368b23173c38380f11c0e062c01d8e0d00b201bc07a80f3002a00c45f88bef045619c471086a9085610a470c8e1b099a164400646a9806203cc07a85cf01e2381c0c5806f002a00ec70680590e0e08ac0148023000a109c3388e210d520c4c0178e1d03f63844691820d0ba615dc42486868ce32fc45f7842d086e38642c88d050ce11c1e0118029000a032c1dd80c9088638722e7c0230052001471185cf01960eec0648e1d088230e2343c3071c1d18f607980f1087610e421a8e211c32386c07d800c8b9f388c0788e0703160c4c01d8e0d00b203cc00a8031005e0c1c70781ab05fa173c11885ab1c3641bc61c45cf80de005489b91bd087210d470c907f1c350c1e185823e84df0bec11f40a397de2fc400281170c3638ca00ac01504de00ee0178650802b09bc018801b004600a470682811c4600547048d23014633c42e7803b014b2fc45f78580814738341398e11000a00a4137801504fe385401180c904f2) (ReplayFast.packedGroup 6 0x207a5dec515166a1b0c24d847f10652e66023832e971f29c4389891c970f0d4459d4b7d968a2b640be4b45809605f23b4c32d0a7a1da42a14b27993a09a239ac54f0e692c6e00d8096961711ec26d4b0399b22e2a580c6070c0218a424d4afd835a011a52ec00514ba3a3a57ccbcd12b12b761338a5f04d12b3e2988802956710fc2184ab1905e150a4eac9d523092aae2408710954f11dc5a7918482e314340b8470789ce1c1a0b8c4e70a7900fe0b8803f02e529f6585851d160527ee048851702f114ae4fd80910a5529de06280149037143c40d46a58f121a944184a4f949e0c545534a5f809607a20dfc1bf0479296644a86fc8fb30ad43ec4a29809e207a510d18508f227560a489d4943b076c0ea8034941b1454250817d009a2f2a06bc0d70e023dcc0958f029413071c0e48a0890030cc4400832c940f3cb478d82131ac527ee28a849b094211f41bb804d02f9279e0cd84da902b065c40a8803082a30624edc19702ed1ed60708098802f005c3da46a5802e1a921c0c01707010f5e00b83d68aa7005c2a94711802e1c4219fc017067d014e00b8052906b005c41a415d802e057242ac01710a91bbe00b86ee92fb005c5c74969802e33e24b0c0171555251600b894488cb005c2324939802e281a48dc01713f523d600b8c0490fb005c4ed485f802e33c241cc01719e91d8e00b87628ed3005c3b441fb802e07ea419c01720ad17a600b85e88193005c064482f802e412a01ac0170069207e00b9046903716e460d48198d12009240acd9b10051fee2dc87448fd71e4c6144649820232da0a6c14b029a1922242c02f09091fa60a4807f02e50886580822116351f7e2b386008fb712bc182463f81ca18fa3e9ca0d02251f2e5e5817c8f8b16d42878c1a8f53403c7e8857920391e9615a82cc8f4324e416c479d85b217fc33246c385b217fc24d40fb9f8638041048fda80c316d4361405f92c20b6202eceb51a8608247524017802e0ba4419401790fa20cc4be8017102a0bcc030805d103620643f480fb0f950176030897d102a0bcc47a859f00be01743e987db0f3a1f140f8896880bf1e9441789690fd50176030859f11ea0174080805f0f521384235405f80be314c75e406192fa217c40a82f300c20174277861909ae11cc40f85a110721f7c4f3891b02021e843fd85dd0711279e15a891b80ba040416586d30d4612341238dfd123525f642f881f0a1a13dc074883c92d3017c02e810b1e4a017c02e810b18aa357240fc017103d25862ff885283470cdc0d1813b024e035c1028d5c9297082479049398bfe127a48dc05d048e35640908d3a861f024418749178b6e1daa482c66511fb17fc16b48f9970e373247ac4f910bd238e1058da0919b185c31148bd970e359c0928d908e1f084c6db439d8a2a12820b7c70f05cd05b6484891a82d305a41ce416b920a147447e416982da05bc0b48e2a800705ac00147518ea228a245dc00914c522e61d087ac90df01b40398e34909316845d4483d89e6203e28684a08f6b411c24f47b3862a2ae23d6c33500b610e4890477f8c4e46e413447679016031c223453b89de14ea0e2c1c500c51d5e20b897c860b18e44a588d2802710a406e801321cd04d60cb830502691d4e05880c508dd157e2a381cb0abd1d4628e8a208e6b1cd4832442f885e203a3a6ca5d000906560ca81748e6f2aec0ba444781ca11ba10fc2d12332087a011c199088e008c854433b867628ba082c01902091cd65178ca88e53013c2b887288e67233418a88bc8e0f11ec5cb40d1917603fc07e8a1c814f03440534705877a15d237cc5f30bd617e42ff86948d5303cc69840f781ee058a34cc6250d3100962ac80248007062c00145ef8a1a1aa22f3c5e70bdd18e62158638808f43c4023445d80ea11720cac1952189009e85480bd0c52009c03b803114c605f41448ce48dd7038c47146db885e1cd220fc6170f6906e60dc841e89171834245422d80b208b234ec12114ed06be31281ae8817143c34e433d8a1e150a170c04d067a102c1bb422b84560b841d583a7074637a2115c22b0db60ec41d68dee8db740d41d98de6845708ac81b40a1814240322f7c5ef0bfa17d41c546c386ca106a35ec29324311ae61a485b919811a7e309869e8d6f093426b46ad857230d2354c4f509351a962888bbd06591a362a68aae8d170d5456e46898b722042343c5470da91a1637c853e8ce3181c5cc422b845640fa336cbb50b7e2eda335c77f1b9519a60e381c9147115562aa823e8cc7346457e84e31689111603889e6848b11141228e268cb70b1444a465983e2042c173463da4320a4c18445cf839632fc16845b18ada16922cac2f30b230b542f986228b0f151c2ad45818d6a0b32297c37f09ad14ae28a817c8987130c5e6450b95f22bfc1a98b26899f05f4288889e85930adc16442a5888e0a92216c0611271029621a80a4838310b40e08968888b01f41228f1704923c9a01cc0390082010c6d24431912a0e520e0c1c1085a0d444b0442d8f5a07021edc8f501fe03f450b43d988662f8217fc5b118560bfa1ebca5f03ba05521ddc62115f50ace159865a871722541cc438983961d421c0c1dd067f18bc4fd8acf05b10c460e5831105a10cde19b833f1b1608247bc433f842608146c443379eda361c1068f6a863b00bc00d81e68623))) (q (q (ReplayFast.packedGroup 6 0x21f643e8cd9074a0ebc814487da046376c1d49020906f139447d468589ca25ca2f2c54d082d13fe3e5849583c207642b485a7082f210c555803487eb30fc77183a51dd50fc641b8d4e879f0fc41fa8ee0826b13fc3e581350bca1f1209acac906ba13fc3e583cf05e6169c16c85ff0bf20afc2738be50c12186c2a68417047a32b419786a9215e04d424a84bf0b12244c34287e3164209144918067066e2d343838c63114d1c1e69e82051a7d09164d68245023a048c52e46858aea01443178684892b186c24a84da879f1f2c27f82f306ba169c30d854d079e13fc1ae82d9057e17e45648be50f960bcc304832f215e336c293832701660a3c20b809919122c821e7c35d079e1c1a1b7cc4506be0dbc43e481580620de227fc2f3195a13fc28087cb07030cfc1c047cb85e616a2389c5f312260e4c44f8b0a89ff0bcc16c82bf09fe27ac366c32f215e11aa27fc2d90bfe32b4179849b067e16a21b0c737065d0d761b0835d05e613fc28b8331065a2bec87781768b2b067c40a44ff86c20d7417984ff0662144416d8b8d123913fe1b0835d0b2a13ec28a82f305ae17e460d890519721f2c42e435d8b2a0d8430486cd09fe1e242888331065a13f4482817d02ee32e48e9815b06ba2f2a366c59506c213f436688db0b511b361b0859509fa13fc48e8515195a16a433280f1070207843898097146214fa2cac59505e6316a0e9cf4f17be35ba09ec43106e604143a486c31452126a086c0410492043409e81d28b2b0d842d48bbd0d9a16b42ca856d0c12056c5d4459586c216545388ba88b2b16a41b0839d0b2a20c422086cd0b5a1f146cd8531106116561b0839d19ee16b423485170b5216d460d44318a2a145c1b94361911a0d84179843103b216a2218c88d06c200cc00e8c8c879f0bcc6574361911a16541b0843082d305a410483ce86c30bcc2d483710ae20d846464431911a0bcc2ca8cad0b5210c4651862f070133666ee83a11bbd10c64468cad05e616542d481e10862207c27f849c95f31754461476d8c1231743b6832a94a7277405c496fa15a25bc19547b793ba1eda46cc8d9163d1fc663687f10cae0caa4efccfb15f1217617983308e1f07c41e746a98cae24fc197458d8b1a21746d6820d1f6116367e6870f1f4d0e1e1ea858d070d12de2b884b6841f294c354820b041e371a354cdb7042e3f322cac6a913be33642ca8bb699b31aa45db89df0c120bcc82f81dd188d277e27e82f3111b2d9408f44b793be0de220bc1550b6e18c45ad804d082e1d5c4c2888d016612da404c25119fd111e21f84468d531aa440482e909fa316a2c6c58d112932fe10b8215041e3e7a4dcc29713711aa6404893d05d20b5c354811e99770fa409283e29973013c16d4cb7888214f2657c50d0c1216a41b5856d183620446748063216e1ec42368542995b27740bd48c98a6214f224fc0e5119110c6286856f093e17dc60d4321864210c264ac5970a420e842914c89932a27b403389ac98932e0428e8b9486db2e2428e8b9e814302846248c891ba50d761ae836c991b21f4564817a990f12bc8094c5da1620b6a404c80909ba3174366486190c216fc26f8b82901320245908809122a2e245b380ff0f9a1c7c3408aa5132a042c642c0670281306615d88c290130bcc5b2880911d229a45838aff01fe042c7354809990e306448180ff190a20245bf4c8585e621e4623cafb118520261aa8c85101130661798b651832232c0858c47111d30661798c18990f2d2c1798b6514f2042c62389708f5715243d54c4998920e846e6464d833e193407a4495892a1fc260cc93d06620b6c60c8c13050531761798c5298b72d940984c558ade1692629c6230be60b5a461c331065a2ffc14488c2988f019c6b14b35838e24ea46dc36b0cc9176e2ed84908f43236c16b46d58a9616fc36a4381966a1e841b8887c81e30e043eb81dd01e22b2c59a837112712f860cc911683ab20f45f081d500bd31162da8ca286db0db416b4c3b83ba0d9c0784c39839632ea4c1c50117f1246e1358c4704d91be61068fe4896f1be413343d787ae12da3f7c0ff020222aa247c2b51a3d0f5e4c1848e82af04540ab811681e31fbc1eb81550bfa03c21b6c5ff06d91cd62a687349033145c40c470b923619963858664977b1c2c5de479185da1e42361c5150d8521be037886e985f060462d818302ca30ea377c4650ddd05762ff815c90ab189442a422f8b7e08ba217c277085d25a64ee896897a3036c5e84c2b99e6321a1c0c7d707010f5e3eb83d6928b251416d4b6596ca045248dc70b1235244e30d85fd185624e2452c8d51226232c0a888a498570e4c2cc45398c6e2dba045c08b0a713016018839318090db61b68938848713742a1824297c30da440f85ae93ff0c544ff485389e6214a3ced1fd195a2762181c2b9060519963ce866503c22f82429c2f70d49098e27985150d86214c41e891d0bee2e3c60d89b104c5308e0cf8bfe971b2d14158c25d056127de67d832c8d831b0430047db9f1e3e2c71e8f871f121f6c78340079ff23fdc7fe8f61000e395a243c281035616ac22243cf879e121c4fb8f56904320845c642e588ee0b9260cc13505ad30260188c05890226ea5fcc5ff057e26ea5f8c93905ad2fbe197819f0336134a5f3c24d09a52f9615e82d8964f2c9c1334be183b2) (ReplayFast.packedGroup 6 0x3c1227fc74d1d4508e606182391599137e1ab8ad50ab5136e1508b6f03360c2a093c4db0276049c6b244db9b1e04ac78444c186122b3419241fd818e07f225fc12f1db10eae53e83aa88bf04dc6e543ab9db63e4c0978de285b70eac22f82da892b13d461285ee875740846ed83ab2049117e1d883a31bb906265288315155103ae0bb845f02f9001e0c48f311ec203ac003445f812e02c4853445d818e3162223ca55062a2ab2216c86116c6137c5c2442188420e9c1d98df4884337fc1d59040876b0ed45af835106aa2cf21dac35306aa2ca21b7c7c3044e204a1b0d02f1bc20ea4815435d8bca37821a0c66b068204e40928d6486833c240948d8e85b737841d2902a83b7158c5dc8357167d065633687fc83232d7484e8b9283070d5c5b3416182b204d618d8958816f17cc2ff803b89aa0f0c26d402d912a135a00cc03b21aa00ec00c8879026a27742d480b7005904d61ae85a90032182401d8619017200cc018801f09021694388855307260aec3f8861910ba24f401682a90ec6279a05cc2db03b62fc200cc01914a600ec4a2854f003e00c41ae85e90c1202e415d8aab0c0218642d340b98076230a04fc06712cd006601d82d7013e0afc15d82bd03ce012c00c40ad970e2d7200cc0190b521cdc49e407b86a60d545924019803200ec1ae87c70322058401d833100760b5c15f807b05120ab40588111023d027e01d8af880f700ec19640198076435400c402d832a217200cc03b06ba0064323807b10f200b465c84b705b500b601d801900f60d7443c802d0f6e17a40c185b50c32182447985691832180203dc5a5005b00ec16b8183003200ec623802d03b60b6a016c35d0c3217fc3b68c470b72166c323809f005a0de403d409f85760afc2ff86191272244c1c9813521ee1e74153832a80f701d4210807b015a02ec00a841c8033169c0c18019013e0ed401d835d07260b6c16b82bf0681027e03c807513ba02e433a836080330ed41b781830076111c00c82db05ae304c15f809f083a0d0c1a0c8330b51006600c807500f6277405c841d0fae0d021dac5a706de00ec16b835d0c36260a1b0c9dd06c202e21b7c18306ba2b0c2d443618b7210820c1c1830076064442e8afb06ba191c461825f0a321d120cacbff1279064601d82da8307169c0c1803b06ba186c16d82d70bfe0afc15e81948307169c01d818318ba0b5c16d835d0b5203c40f08c0d03220cb20cac03b06ba14044dd85a9072621e40f08a530069064649c82bf215e1c4a0c1c03b066105860ee85a8826b1ec449e409f997210b201dc35d094600ec09a862702c2060c0ca82a50652018c05483cd0c6a0d844018597028e0d1429385250322008c21583e308ba241c04f845a86c341fc31485ed0bee14dc86684db054205e2152c3e9030e189419783d11372190a0cac3e90c5217b42fb854302d2117c03190f706520f443218187830230420c1c161026a00ec179835d03061404561874a830731e44f585ac82c304d42f686250bee00ec1ae816100c60ca485b87b107d20f440c389b908da190c538880303060d141f141878bee17b40b0806306520f441f486250f6226e4321817f030e31f209ac135007604b43e5413580760d7409a83290f960a941b0908306ea06542888231093e332440182550a4e28b20cac03b0f960a941b082f30a0206521b0c70b0ae621a20cac35d195a00ec3e582a518f2420c2b88ac905b217cc5fc842d009a2d540ca90a70332336a152c35d05e600ec09a87cb0c120dbc24f8361100614440ad8527123a05dc5e58b4505490dbe0ee8a5a86c30d741798cad00761f2c33289eb0a020d843178177054211aa1b0c3610bfa0b4c2ba43618c12125416c41eb8a8614f4072844108d904d601d86090f9604d40f5856d02b507ae09a87cb0ae204d43e5803b195a0bcc1ae870b2106140456482d90be62fe4216804d06c104d63e5803b06ba18240f58511065e056c0bb823113b60a9416981350ad629c440184b909821802152cac917aa0b620f5c7cb195a0bcc1ae860903d60b4c24a41eb8f9600ec33282f313d6140416c82bf0d9904d6337891c80770bcc1ae8135065200ec2fb85ed0c52018c83f816102d216a40f582a507fe0dac59741eb8c5217d42f686270aea304c858842523261e7a0b4d07f137600c46504161946a00c41f5415d8332134a01dccad05e60d74304803b05a613fa01dccad05e61f2c1b78cad0f960e0416c813505e60d7430481610a0205742b68631007603843ab403b85e60d7409a83290f962b24656838105b20af435481610a020574304856d0c6214cc5ad85a7069e0af415f85f30bfe2b2458481690ede00ec05889d882d32b2407b84dd0bfa31941bf84c707ca0ed40b4888f00ce07aa0b4c169113e302a1dacc7b076a07ae0f58a68876b0ed437f86e1114905762fe857502aa1ed43178bcb093e14fc25f8d1502b9058609a82d9057a1aa42fe85f3195a1f2c1c08ac906520bcc1ae8bf90b8a169c2c489130f6a15b40268b5b0be62fe415e8ac916120f945d4854111ae0584235868512c629a445381eb91ca237c46781eb112d1a163428837114f05a463d47b582aa1ed4028489f929e0c544a145e5a05e0ebc8124135826a1f2c0f081dd0bca0cbc5cc90b70125179609a87cb03b207841ae82d3195a0bcc30485e50b4d)) (q (ReplayFast.packedGroup 6 0x95412c85bb004a2b7a075c61700320c7c0758663024e293c2108c5114fa40c2093c019063e182409389a70f461a2c441412786ba2acc16d40eb8a22055c2888019063e18242108321156603aa090c05f05b20afc08a85ff1592006417c80850c2e18243108121086204f431885eb18ae10640df842d0841048600c82f90c42017c16c82bd159204843318127053e0c7c14e429f88d212d4653429d91320d72090c01900be0be4310876b0a22048439385110b7629c421f89b108d9049e4af8a4f06e20c7c7dd8de10cae08247e9412180320be431082d9057e04545648421063e03ae16d89a70f46049c1aa8a6a80bf006417c862100320be4042859b053a017c0758121047b045468b801b00621d6a090c46b09c62b9a075c019047a277c075405f80320a7417c80850b36017c1698609053e048408a81171a2e04343a9907904550a7e331801906c2277c090429d80320be4042859b00be182414e85ef101e11f4286804f0c620ddc207829e853b0a744ef847e853b006417c80850b36017c14e831d09110a7600c82f9010a017c16986170c12206c23f811707ce345c06180b10c5e18041578555164d017e02f82d9057e045400c8ac9053a08f202fc2d900be0afc244c11508ff0064090442d863e049c491826488430c7c527826487cf314429e4321864208aa1d5c28d09820a4c12a4371949e0c7c7f68fbb042637821b5c0c72425021600c80850c4a0c7c03183cd01521db431a4085810a21c404280190052045403a807705f21884235824718f61e02075ca7d0a5203aa11eca4f063e08f21b0ca4f063e0cfe7c884bf1bc10a762358127863e049c271844684cb049c4ab423d8a520eaa0d2c4c105120952042c0850b49058e1468bed04c9043600d881481e30a741f340eb88d6091c620408580320be4310808501d62ef400c82f90b6204b43b590830cc60454235408580320be431080eb0fe600640428acb03ba16dc0788be50576246c37581a502c50216075857101d600643f982f9021a2b241558163034a1bac23885590c3e0cfc11e83ef06c216346708fc51fba3fc40428e5c86c300643048d11024108f6155837503fe08f42c68b1712410cfe00c871c834b0c7c0d283610e6611643d1844701fe1d520d2c471085a10820b1c31f08e22364244410d86e20dac3f1857100320aac2ac82c715920cfc24d881f08fe069408a8163021903ae00c82f90c4214e400c82f901d619bc09684690ade1daa337c2d308e2006417c8609120a2364380801914f60c7c244ca4f20663b7409b8de481d7006438082ab0a721994564871905b20c7c0968575057e18bc08a848901d60f5416d84590f46111c1c184e518ee37c2075c2ab01d608ac24440eb8732007c075453980320be4310887b03c2076448982d300320be4304866f120a0f5430f85690ade180431889390a7202c453b4939863e24e2482c22b0c3e0e2a337c4710e0221ec0f081d91226236400c82d303b20be4304861f0ad21804337831f1209244e40f849c90f71c0400c8ac910f60c7c155891307aa122449cc2db0e6611643d18447070603fc2728eec891311c418f88d9149e40cc7f78edd1f7a409c6f284890426256a491cb171339244e16c85fd057e15d408a862f0a861cba482ca4f0e3a40ca47dc5b5209d21ee19f84a08e032b2c0ee85fd02a914063428fae82431c74235410d88d614041238c7b0e02043400281211a491cbe331846a8887110c2e9427980b209e21b7c36f10f514262a8872f0a1123ce23890d891c7238c4ca4279835609e422248d78b6e246a2a8c5b70aa2075c2ba472f8bf61cbc40f41af835e115245ec8bd11ad23962ac85a291c70bc452047f180322bb23a6c74d0fe224823a6c1c9039a24ca094ca450d7d04960928d8702523c0a124c0050e9a092476148d79d4a085c69e48bd842208546a14207840e235a09cc2e91179049609281391ab5236e317817c91af32fc4718d9c840f084410382151b5d233e0a18178914b28dc1fac10116b10fc61fa83f0913f1f4c2ab811290b3139440e475b8eb60ddc24e483790b228fa2f5c5f90bd628ca03dc07b1f7d0de669983788dc31b8441b4897824630f244ac3c30b3121e6870832c835f06bc1e847e7936e1f9a2f1c5ed0bc52186048891c908300cc61948379a4e460a258c4b102ed1726231850f09e6150a248c357092103a6279850d033e150c07484610b9214c2419c50d16e5204e1758c388ffb18a4294854308c6344c03184610edd0536037814c850b059c142422f8c1608ba3f8c1cb13411f660e587d88faf0a5c197474188ca1d02157c2af146221023e5ccb70a851ede2fa85748f6b2a8c031479f80a200d2074c3c701d11e760818b4f19d91e3e17b83308ef33ee46ea82131fd11dbe0cf85308edb111c527838308b11d2e140878e810b069c04247418dde0cba392c8310792200a38cc5fd05b119d606186748e2713b453847119d72351c1048ea88e172ce47d946ff8a36295a333cb81172a2ebc3338b3c8d9b160c65446858b9636cc1028dc48ceb02c43bc466f99ba08e431b42b180960ac2131c2630031191e3438b9b185117a62ce80188bcb11dc3a045c583fe2eec39245738e2e1b5c173455397da4864149832e876b1c643e64221876a08820c1c183168114ce2a384de8a032d347488d8b023a) (ReplayFast.packedGroup 6 0x32c2088063035a45541148455028e03bc1fd82990352051486c83e30b5609f402b8444801318a42fa85ed178e16dc2b88423014a002413488f7084a464c83f843d01ca436429180c90c7e37048aa828908b61664054857905fa2b02004c0ef178e304c2db80a5011a090406680090c5215c420d907f079a036c06e911907a237048aa80a90b2e051c31a845b05fa10ac13840dd8232436206dc6290ae2106c83f83cd0a4237048aa80a9192a051c31a82fd1a020c82004c6290ae2106c83f8c13017a02fc07690d90012197c06d8cd119ae31c46178ccd193e15e406e88b881b7436406d80ef830e0fa2076c2970f81036e3148571083641fc88c80bd017e0fbc64a842f0b2d033660990cd00c637048aa83d107d208a48b6818101b6436400485ab086a09e422d40a58b6e18a42b88423178e02f405f83ef018602c4062817f019a00c462f8a6307da304c0cf8797083645b4290915507a20fa41f185bd0452436445d865f014a036c02b91dd040103362db86290ae2108c0eb8bc7048200d420c8c13019a03b4197819f000614fc42440cd82fe031405880c30bea17dc866834d00c608a48aa83d107d235cc0cf879722da03bc06d90d9019a121c22d40ed8ae2304c06280b1018618a421180bd017e189420d83cd06860c8c07687971b82455467580a881db02f405f8571182603b4312831f034103b606285291116067425180ed0c6a148405486970b2e0fa421584090c710c8e06186290c4a0fbc29f819d064618d41e880a90d2e32542cb83e9028e10ac5e890e6883315c43148bc707de16dc13488f7084a464c1e690d907ba18d42908dc122aa016c21c804304fa326c1f444058c4a27a485443a3829245c21c9c2f7191d0b7635185da85030064276871310621a94220828082a30ae40a883150dc61b1461a42958e860ad41758580850300640b084670e81092600c82f30f9108de80f8c871e7908b630285750c4e1802112cffd1fea129c7fd41a585760692105c20b115603fc502420b8fde03f447041f98ae20dca075c0eb0b19074e1cf87f307320f54018811503a5078e12484fe83471d8c03a84ce82a7054c11b418b968a078a0a9c153044a20ec4d14153931a08944f24003845a007c31280310066000c28f818b03fe24fc32b80a900c60cac1e8907f12c2220c4f78211192a166c22a84050efe054a0c5c01f0006147c11685f50bda00c4019845b031607e40d680ab20fe258431a85990a4232541d180e5087a11bc2d685a709de04540d141f98006147c22d818b21b2189401983d1041607e4031822903da45542d5899283f3436422d85f50bda0f3483f86350b3215e44c8418b8c4a00c401989b907fa47f42e880a900c6455485487c105ba241c14582fd07a2082c49b4003845a007c31280310066062c23889b907fa47f42e885890152018c8aa90a90f822584483828b192a0f4420283dd00060fa20c5c18b045a007c2fa85ed006200cc14081ad015607e2140c18b08b643641408059045a189401983d1052a018c114831f03da10d400c91550d320fa48a481ab0b5642ac0c3824108890a562fa85ed003e00c401983cd03f341fc4b086350b32325429083a30b2616b20c5c22d003e00c401991b90cae24fc328915507a203b405480630186031c14a90fd079a41fc4b090a90dea436431a8c950a42241c1f7805b087210140c581f907b908b63128033045a24fc05486a9149d08b6312822d137247f42e880a900c61f04527828b065d08b622d85f50bda1894018803321b223642bb859906fe0e4c1a1863500c606b40f68abb1a620f448aa9147045910062008b2088071d748c2440195c200645058361163229a458f882712c50dc60f5832e86c30dc41b08a0a86e310041b88b1488030bb4534437188022bfc1b887c7160e29a415a8c370db230d4189832d15c1100624a837186c2282c5348371160e1004368869b0b362c7453489630daa2c7a200c7911a5223a43258afe82df0ad40f8816f19850dc6534810b0b362c74307836114160ad4174837105ce07c44b143718b362c74534860f06c2282c15a8655163e152c2f08479161d0d8600c8ae086bb0c5434f42ff862a0bfa01ac1df03ae00d21accdf1095235a219acfd509523c8a17cc2f900320bda190c07104fa1eb218ec3f707421984379911f066a002c1ac857711c90b6e099813b1a8d0b4e2638114840f081c33b42bd9ba20abe6eb85031af50a7e1b38664853b170c1ea87f30835095618f8062848f181447d4105820a242c3a48052837f012c38681e6834732ec28f413d8802100a075c0eb027a068c1028685095635720d1cda70956356a09ec5cb0426083463740af88d6091c093869d015d049e1238dfd1a7503ae28084ab1e32252c6b040858346163202fc01905f2188400c805f0c4a0c7c2fc85f50bee0be40428617160202a42d68a4f09ca1e8a02fc01905f202142cd801905f2017c07585150c12188431886c317d20e7423e804f06ee048620c817c81d7006417c80850c2e182409082d30eca006417c8621010a0484169805f01d6277c3978617003218243b58511024e0c8455981bf08ba218c4ed846d21ba206409e41bf8c122acc00c825512b209640ac90dd0b76009409ec95300ce1c746b78e011be212bc57441278ed6144400c812708ba276c46441278032)))) (q (q (q (ReplayFast.packedGroup 6 0x11fe0808be9169510c65dc87390e861b5c35986b505ce086c08e843088fb0a840888b1b02e911ae017801b0aae215222bc6290b5a055c6404449800617b40b4806309621b72222c07905e60ca42c6843b978a42bc0574435877a26ea217c07905e628dc288817706c30a8405742eb9efe04cc760417f80f20bcc513407998a601e421788cd13fa00fc19581ac80f301e401f817f05e23b4a0bfc03f06c210bc03c86230be223346078435172e05fc1758a8709c229e20bfcbbb17da05fa21ac03f08762a6a175c1f105d603021b0c445085e01e44668c0f08922a7454385a106c21fcc21a4449885e233421d803e888b0d3c2178079007e157c21ec1cb0e861ad417882d0886b0e0c2718eec881f103c23441fd87320e6c01981fc885f10bc4668ba488630bac3d2442f8c4617c42f788cd16c210bc4668c0f1706360c54f442f98a6233451e416786ae1efc248407980f2188c2f982d7119a059c1ed84310c4617cc16b842e8863059c03c86230be60b5c46683db0d4a04045ab41678c4617c403c88cd0bde2e9203cc4350c4617cc16b843d02ce11142188078888b1124218c44505de10c2224c6230be217bc4c444458862188c2f888cd088a17bc19580c103e22622222c43d02ce10d421886230be60b5c466832b018207c403c443d919a0cac21e84350862188c2f888cd088a03040f888870bde2312222c4350862188c2f982d70be211142f78889035a10c2222c8ad05d6221a21ec4350c4617c43528be916b110ee0f882eb0656030221ac4310c4610d421d8101087a138408581ad05de343c79c443d8d4a188c2f982d701fe221221dc101086a1a9431185f305ae303c07f88ae886b188c2f982d7020228da219c979189e2dfa218c435086210cc08188ca886710cc53c443588661a945ac8101086110ce31185f10bde2a6a218c6230be60b5c4fe442f8d4a28da216c00314c510ae3fe853c8853071c4e8405d80ba1c1c109820d1d4110961778a6088472a746148a9e88433dcc6c381371d15107e5268ad70e1e2352082cc91020a2afa09cc13911f10b3616685df09bd106e130880088330ad464c44118a8e204c0e58794881316e43a285f508aa1694420840900c6298c83f80c708921e6c636440993721ec4859841e8623352477183b31dc90b7608181cb05a20c4416e86d287ff13945ac43fd80f203fc080888487f717dc2f743dd8a2208c201fc03f1311058e5dd816285db0d9c28442b381e60452131c769066100b6240802c842f098c4294083809e12da021c043010500fe4aa8995007e085c35283dd05e60aca10bc4f509f225c400c8933042e0bb44a043dd807e20c4125cc51015d00fe01f8994842f26544a082b5058e32d44bc82b3007f250444783dd007e24cc125801905e6085c4b8403f92f20bb415a879101fa1b2c36986d70d221a8c61a87cd062625c427a85ef101e17fc4c0803f02860524185894c87bb1e0c1fd824912e20a44499878b0da21b4c33d86a31302427427289630b3e16845ce89911316161c4b542b38a2205dc150811f231e02ba125c24905e625e423a84e10c2a260424586a704960acc16b424b932a175c1ee89790216147412589551266006405289910a8e16844c543dd932a0f741fdc2ed12aa092449943dd932a1b4c4aa8249091e24ca1ecc625103204b458c43718a2213bc1b8437580062d221b2c6bd1b1236dc0998d3e86572fb435e832a86bf083406043598396158c3c982cc835b07c40d6435396b20d5442c434d86a6072c4278812868f1fac40943438c42147a19ac4f309ee2ea2191c50f0d110c8667d832e862f0c5c219843b20790c5e81d843520890bfe3ff881d06a22c1a15cc00904610a6642b83b9068e15d214bc33504120d6213cc31b065d09c637c8dca84af012c564424b8fa21afa119c0d10009075627981d4842f23f42d7421581fe03f44f8411981c60462108c9fd03e224ca102c23306320c32100ceb11d7e08246a941b985d206e414981f583ea0c920dcc2e90f4e08040dc86230c2e469c67090328373080444181b905d21e9c46681fe84031e9c1748211040a085c10a82011f6108464668bec840b0ba46e382111b5a08064668bba83eb066c09841f39bb208347f541ed974e37620ebc5c5018106b617780c08303152c2df818083430ef43f9418d9e36368c0918f6e8303089c15c82fe82ff22f47538ec5042635120a5c1dd0555051655282ef1329046620a81f515b1020e21583f70742020a066c43f019903b621f918a818303047bd40d380ce1002041c0d308ae020a060c0c11b610376079811081b70f0c26284bb14b103361e086fc818304bc75b40a7849645e2052c59f003102362a885a106e901e644380fd1251001e601800680af018c8598afc801318a43128bc707de090400486e500ae075c128857104ae07b41fe88f7062e0f3483f8635223214846e083d107ba436421c804303e6029a02bc62500121b945e380bd017e17e42fa85ed0bee0fbc2db8241045a0d941af8dc108aa116c02c805704da0f740d6804107fe46cc060859721b206343a540578c4a1b9422d805900f20fbc12080cb011a104412980630452165c1e8842901be0814139805721b217343b185230b7a0ce41ec818d0401015e36d898102962532004c5f50e6218945e385b7048200241358bcf05be) (ReplayFast.packedGroup 6 0xc407986010b4a15a446b805d065230aa136c603022203142d2803d046210742a0851884770f7c17986030476044406283970232196a11dc2f30062263c1cb8ca500b907a605880b504760442009c079045e132c30c82f30c06004c04980e103d108be00d801f043f26f4088401380f20bcc1be84cb099a0f7c10e8abf00b2186430181e90652304c13082010e22169414c863104fe11c42a0851907de004c104806711b23aca009cd511a9a34ec6a783ff002507a61ef805d065e06dc02590af03d203cc3af421d8c32180c40280c508960f7c10c848309aa03cc3ef8bbe843734fc0edc4811d79021e58085670eb50196583806500aa01e41798067010e04240f8812703fe00bc0d7c115015d049e6db81331b1104264f980fd1181021e583806500f2021c033860307be187c53f81f11a7e3444057408780ca01e4179808713e607c4583806706ca34fc6a3820309d20c244ff4087960e019c032805500f20ba404388c103e20ad44cf81cb038e23fc44d85b71aa20f7c272867111dd021e583806700ca01e417480871aa21394539861303e20d9420c8d3f040613a418483151589021e583806700ca01e41748087024e04244d441278a1a01e41748a85035e0b44368867b183a049a0d7c50d0396049e54083fb0461021e03c850d160e019c03282e903e20ad43c88365133e1b440e181cb0d62087414d8087024e17dc31385f506ea018c24c826d155e0b82093c23116fd021e15a8b0700ce07c44cf81c713a5019602a807905e60ba4541806516ee1434583807905e6288c02a890115060ba4033806501fa126c6a88d17024d0196511890101fa2c1c5a384e51a422db202ac07900ca10bc02a808703b60ca40d787e713f506be301807905e618642cd859f0a2e0ca425881af10e2301439e8197043626ec269847b01f20de41ec86b9063223d4115421b80f20bcc2cd8517065212c40f2858f010906be28b8483178a211c662830f035e41e20edc619010e10cc03c817b0a2e180c197920d194a076c10cc111015d076e017801b0062120c4238a63082e41e40bb82a11951021e05786030542021c10c81db065d086625890af0c5204aa0edc0790542021c2cd859f05d2180c14d832906ea0dc409581110ee247f40f581db0e7e05d20f5c1cb1745076e58881db026604ec10f41db9ee23ddc31d8f74810f18642cd859f0c960dcc03c82f305d217ec2a285f50bfa160c2c289d71376021c5e2846904562c640e5855d08421d0c35a917903b60ca41858ad083b71634099805c825703cc4214119a41a09e202ac05500ca10bc03c82e9023204ac3258401153e2d8459f84e5092504ae08c842f0b4231e4095418f82ce177c1ac412b953e2eac5b081cb02020a540ed4119885e04642d08a9f1756209c5d941198b4a04ac2fb812c811b01e41798a3680cb019402a859f1705019603c82f300ca023408c85b5031d06460e58428831f28dc53f8b79104e2dd208cc6030d7201e428b82f305d2414c3a285ad0a52198c2de870309321d44581834f03960b24568408d80f2019428b87cb011a2fec00182a50652298a046c06507f229c2032cb7b0a2220c43e581eb0ede0cba02ac57700aa019458385a500ce046402a80650aee180c5e385b708ae21a40ad8663011a07fc6db81f114fd046603280550aee04642fb8d170b4a04b40c785110e8a07ac2a9856f0109063e02a807900ca2c1c217806705d2273c0e38a8703e232ac661411980aa01945838079085e019c174811908fe042208ccbe9160e15dc30189a9138a07c427281010b5a3af430f81bc8213071c16886d10d62086c0f88a8680cb015421785770b4a042403281c7031e0464095c12d0a2e112208cc5770256046403c86030aee186409581bd0b4a0bcc0c8873509ae13543008a2f06920b120c8c07905e60a840ba8191065e42bc4c7805d084204cc2c64191a41a038423e418f80aa04240c780ae823320c4043c5250a2229c43a2891d08da021c08c418f8906132c088920d17dd04262bb85a50c962f1c04681ff021211c40c7806707fe380c6db81f110ee2a620c7c57714d223640f882eb1fb905be2c6805d02d304cc19b412b8bee18a422441098f1220c429289170a4e25f41524065938615dc32589cb0b4a13942d6812d13c214444188a710a4a11b4071817c80ab10bc03c82f305d2015430f85a100ca31e408489af1396278c0f881010a8e1d343d286cb023b0ad430986d70ce632f4173857f08e6041c297410980f20ba40e38577021229e432484228213071c30981f1198605bc36886d30cf61ac43518c2904360474095819080cb0194543834716fd01964d487d913a10156217807905d2180c30f85a1031e31e411781cb00aa28cc82a809108aa05a402b405580aa072c53c8613056a07c421840558396151c02a8a6f02022ee43c982cc80ab09040f882b50c26072c2a38101192e1e944cf86af0db21d1c368805500ca086417382e30d0e15fc33d8275021210e42ad88290d9108be2bb8b5d153a04040f88445086608ba222c6bd06ca1114240c13b1d1908be59d81f1175a08bc1e98b9282f733cc0bd44338c0628cc82a816900c5063e03c82e9085e09042d0860b150e21344258b7f08660ad40f88547039611cc23f8c97133e1abc36c874700ca086417182e70afa09d40c785c70d91)) (q (ReplayFast.packedGroup 6 0x1004179829100f20ba443281cb0c060b4436886d30cf61a8c363904f06a500ae2cf80d2802b004c2cf8b0700ce05fc03280130b36015403c82f3002a07940e58d3d01fa240a00ac17f00ca072c009859b0b3e01e4179801500560154009817f00ca167c583807905e60ba40408549104e04241c44081950a0d34596402b8c061a2420440158026167c583805500f20bcc00a829100562d2a032c0130b362dfa015c4e51aa100562868b7a8027005403c82f3002600ec03c801500aa00ac00980af05e633ec5e68115005e006c01881ff1072229c46888af1182240447f81f103960c547d140138b42004a020c0af241a045a01dcbc5035d00ae00a801300aa00ac057860319f6045408b801b006202c4062809303ee298c2dc87fb1906104c1e5402b802a01540578029822a0c8400d8984802b004c02a801500560d8c23d85a10c3201e4179860321422afc31483bd06d206f402884d717e626ec0ce840700522f1401d8329130a229c388800510de00f402084ad048225f42138053030a0112029ce8d041234ea022c0cf0102086c32e80591b2d00f60438d3c8057180c03c8619015e0054179805507be3444150802b002616841748053065201140518c1300fa1c4410d80b700ca00f417e8e871a7204ec73b40b7816e039c18a8a9e81cf4614369869103e229e454e88cb1492072c17e8ea2816f02dc56b40458c0618641ef8d110542011420f40b783e2173c52340658a0e2802022c07905e6168402983290c0618641ef8d110542011410d8211116a07444fc404580f20bcc2d080530652180c30c83df1a220a8417480650089021e757813b1d1501968c286d10cf631fc54f81d11221014e197803b215d011615080451a7e31ec48681f1118d01160ed8bab03e22a7201ecd4104123a8a01dc02f178a07fc02e402b80aa0054009804500560e3c1c683bd0b421864301803d19e60cbc235897d0076021a01ec079007a0bcc194843b00b900ae03c803d0b421864179860300a208140328329063600ac029805c80cb18643018cf300c9021e043830d06120a840cc80b6810f08d4051879e80cb302423589bb0bfe0c2c4b28be6807733cc4be8809159a0c342ff82a1033200ea029cbc5215e18944dd84d30bfe09340da864f00a609641e5844120b6222a022c079007a168417981e5008a0ca402e405185420192022c0790b420bcc0f2803d0c32180c679804500a20d8418540658d6e134a028c5ff0bfa0b0c16089bb077a0e3402e885501460142022c361061900f610184e90c79005602a8015157e047403c401580aa01e4179829100f2186400983bd078a0bcc02a85a1002a0e7c301847b06c642841b48bf31376135c314840701ce0a840de803d00ca04dc022898502d1011602288a710de021c0ae805b070a0ce40aa86f7021e36d20aec1331b25055602d838506721fd437b8d2d021f069c320408782663652032c0450b1a261443a8065041234d46f88df70fea37ea032cfd91faa3f5c3fa8e46807b00f46d6812f1ee500f60998420802b2f14148847b086a2afa009c05500f20bcc0328013002a00f455f8290807b15c42d24035842a22fc08088a8802b01e41798015006a038414890a10eae2afa00ac0af007a01e401a83290c320a8400a830d061617fc07989bb03d22fd200ac079006a00f430c82f3021e169403c83290c320bcc301920d194a04440188483010e298c1cb820b0c0215942b386310456039400a403d80f200d419486190b4a16dc135803d02aa2d6c03c85a505e600bc2a88771022203144028bf3052105561508235061617fc2fe80f31376055411786ba807b01e430c803d023b0bcc1484035806a05ba043c4830062006c0438abe821f17fc07982c5043e26ea01ec47b157e135c19d84d4806b01e4179820309d207fc5dd921917da007401780330166030c06380350222058c18082451121004e032861900aa01e417982e9002607bc10184e903fe1af45dd921917da00740178033061202cc06180c702220e5c26b84d3060211cc28d803502c6078c132815d007a043c8c288a31142224c365854b023905764cb83151331043e01e82b713aa270461889c6807b26944d98a89136900d604982df0129004e032861900aa01e417986030436004c1ef8035007a043c4dd84d701e608ea087cc13090609b4057403d806a186402e803d137617ec057805d07be044406180e10b4a0ab411885b70eae15d201ec0e100ea18641ef86030036120c66289850126134408785b9054e07ec6418bc10456236474f8d5502763bea01ac5a500f218641ef81df006a0ca4301817b0b6e0aa4153826b04f20864062803d04fe229c4b2815c84ff02bc0ce8541118909e60178cc501e60a84183417b8c320f7c0ef80350c06329490682190906331413484d10542159c2b288a70c620f7c1a5852d048e14d411583cf11bd00d603c832902f6186460486030b4a15a41348035241a0862134c4830d81077e30c805d03be134c26885ff04f1077e03c82f318aa16940ef898f0ee202ba0efc6190ad215c403c8c0905e6180c015855103be09a41978855051e067c19342798c06186403c82f307be08ec241826da15e0cba11dc9bb0ebe2f1210ec5710ec9004e02a8065043a086c30c8abf015e132c266801300f208ec0f4822f06fa0f7c301826d005e) (ReplayFast.packedGroup 6 0x45541148c43080901b6049887f002a13e400c80ad0fc202f4046801509f213bc26e806d016e033c059406d80de01b43bb80b10f7102f605e80be819f01bc0368101151e0bfc3c6871f0d26292205bc50f0ff502ce037806d0f0a2094058c3b5149102b6049887f002a13d427c801900de01b405887ce811b005427c801909ea01bc036808d0f9e02b4058c78719a61fb2056c01509f2006412080ac811b005427c80190fc2005426e84ef09f20064046824101621c7c35a8d290ef602b6056800180021daa058c01509ba040454784ef0ffe20fa056c071017e45d48aa408d811a1a3c367867f015a040c24685df00f20b2a056c7cd0fa90236037806d0119024e4338851002a137404987f7146e02b442284eb16b2040454740ad802a13740378d0c81270bcc052832b10e61fdc0d687ae811b03fc0b9408785760eaa03cc079007d01ee2778a3680f30bbc17889fc80bb13e451b40558c4a0952029d0a1008b1e0c5d4403d974a07c454d40398e9a278a01acc1f184218c2014c31d11a5005601c8617002a1614014859f006a004c25186630c0616b405b403b8362297a00ac0790026128c17980390b3600ec03c8035007e00a400984a3007200542cf859b06e6198c179852901f61d445818a7d039601ea01cc035005200fc009807905e60ba401e85a1146e2d6435f81010e2e1b5c01c8a6500aa2c4a01ec07905d20bcc009803f002a00a401a8a3716b211d401e8ba1166e072c0808166807b184401e8a950d7e0ad408581f10ae500f60948c7e806b00f41ce803d0026128c28a8157008a166c2b681a1006a21a2022c04500a6167c2a94053808a00543a486a8808b00f4029859b0b3e01e40228013094614540ab802905e6035c295816c80a7011401e8013094614540ab8015007e068401a80eb141a21a201ec03d008b01e41798013094601142b8803a807b00f4022c0130946017424e403d8052005403c82f3007a00fc0098053010e023402285a106d2261404980d703d628da049c4a3179a229c04984a302d5024e07d8201026e2314093404580f2004c25180af0c3e0112046c0130946185c2cf8045015d021e5f686570b36167c3a44053815e004c2518320808b345c159823d0ace2c0201ec013094614a4014c029002a004c25180af022e314405880c508da150201cc06709c63542014c0130946092c04680870a1a1444314859f002a00fc00984a300f21504230846700520ca467d86bd01da03aa014c01501da0cbc26c807917da0bcc30f83c505220cbc00a803f0026128c30187110402064c0498bcd0566045c01488a701e24834002803d10de090401c8053008a10dc18b409390460a5c25784a71ce5023603c82f30026128c2d0803a810f004c2518064808348640638c4a802b01e400984a3011a143c1f3808700820bcc00a803f173a313406b8247044621ac504899a811b01e41798015146d021e03c82f3002a28dc2dc80130946143c5fd83e70a86118c01a808d00061d8200ac0150026128c287806587ce02ba020c50f0026128c03c82f303ca263c2cd85a10b6a045414e8247006b16b41f184ab0a45005603c82f3012600d400a85a103c9005601a8093002a0194009808700f20bcc05985a1121100d6049801500ca00fc00984a300f20bcc33180ad0082033c06a8eaf006a0f6c105838303e23f040fe8fa681ab071c4488ec704263542067c59b121202ce1488eae8083024c00984a3008102b600984a300f20bcc4c781ae8127024c05686290026128c03c86030c3e02cc2b480b7815e345c1598600816702b400984a300f20bcc01d40ad8b72005403280130946092c00984a3015a166c2d0866301660a345f68266816700fc00984a301f6208453e80af0706019c08381d31be102b601f8013094601e417982e9015a02cc0e58b031df2354c10086630426167c5f68ec88167004c0438eae815b20ac01a88b703961f72049c01500ca00fc00984a300f20bcc3fd85290012024c1ef8455039620aa049c4a3178a0454046c5bd0b5a12a41f14015978e01e41798065002a004c28b84a302ae0fd40f284a312123abc73184a90a523ac2043c4e116b1005600984a3002a168433140818166473a032c5130936004c251805d9a2e02ba02ac2b50c2a1962026cd8316b100ae35686e10db100562d6812c802700fc02a8013002a00ac046878300f20bcc148807905e60134033808d0f0635442728a1a809b01e4179859f141500ae00a801300aa00ac057804d0b36167c58c807905e6180c150806507be0174040850f0ff6079419e853d0ee2006c09580d50b0a229c03384ad1a79020603c804d00ca166c2cf82e916322d6454a8b8b07fe348202ec59b0b3e2c641b9805d08d202b4188405d87be185c602859b0b3e180c04083df099a1dc4292826907e22f14236858501ca0172040c6030a82366c088848301e603345fb40658b362adc2868ba2809b185c2cd859f00f23014179882b19222afc23d8377121626ec027804d0b1e02bc15088a7121d00ae009801500aa00ac0e580790c2e30142cd859f0c06019423d808119222afc3c1875b009a242c234804f1a5626ec6d583e51b5203f41f988ec8103072c55b8629020a34f2032c07905e60a44032850b06e63522032c07905e60a4404083df00c90206200835514f2209c5b1406580f2))) (q (q (ReplayFast.packedGroup 6 0x2c073402b801600aa0aec00b0439033600580cc827b002c09e415b801606fa0abc00b113d00b6005802c82ab002c1c54141801641e209fc00b108504e600587d28257002c344412980163442093c00b14650486005815a823b002c660400f8016003a081c00b0e1903f600581b681a3002c82d40b7801618c2059c00b0c01019e03384f7002a02cc3ba8aec8167019c27b851306c61eec294409f802a2bb2049c2f710f1023e6df8f8102463caa033c5c91751013600588108077002c090815a806b220c1a0400395d62e4401d8019173e00d403c8511002a13bc0ab84f50802000c53a896d01262d0a001c03b00322e7c01a8079002a13bc00184dd08020d4404f8101103a023c38f86810d6a02cc8c2804d1276251c4ba897f0bca0ad430a86250f560f744bd404d800600ec2008351013e00645cf803500f2040400a84dd103a1c7c35a918509de023c34080b30a2201340338141016e042c5468935148502de5cf801509de00d42888ac7126a2daa059c03b080224640598c84813f00ec00c8b9f006a01e4288801509de055c20089f5125a287c049c067021618846b1408f8076100408080b70de20ad459a4003973e005426e803b0032034427784f5000629b45078b2316560ad40808079021630dc33e809f0281000e0058b9f002a13d401a84ef09ba00ec00c8401000620646778a2b151a2d445b58cfd056a31d408080790216024c3c5400381fa00542778003118604740474003802a13d428887fb0b720244081800318bd0476005851106521ec40be82a50c62165420a8ace811f002c288832f241a329448e842d0a62023c318825b100503f60968bc7054a230c1948ca50859037e03c834281a3002c01a80d10d722cc2068cb33173e00d400a8bc70c42230a04fc03b013e100201dcb9f00762baa059c9ab0216273204dc00b1031013e1aa8400806b00d4575404380160c8a01acb9f006a005426e803b08022e4427a84ef008622c44fa8a13143e0a143e6810b00f21c7c49686811909010e00a8b9109de2dc40218d83152101360e580b2808700545c884f50076100426e803511e229d4142807902161e44369896d0ca6321201dc01509ee13e4278803b009a026c5b4403b80ba00d65c88b9f006a13e400a8aea806f017c446403580322baa014c3ad0801002e30189950016033c0148035006e2f4a01ac20d182e04bc635402981a2033c093400b8c0a180c2d186050c0618242c7800b03ca00a40a98bc88053163c00580290c0a18240f286030c1200fc06782130725002e12080290aee0474068862b006a162c5f5804f17c609dc5ee80df17b2002c15186fa806b00a401a803f042604a46494035823a04ac09c80290c5a1814301862b0c12290401f80cf042600dc6478cdf0076300401a80fd008504e6301860900f20bdc671412b81a218ac027c04f027100a608e80d10c5633542c78ccf005204ac09cc28d04cd04ae068811d0b1e333c66a802919161814301860902a5049e66380378c06049a014c0d10c0a180c304804f161a00ec0f28ccb006e2ff41208028809f013c586412981a21814315860903620a3456e81e4823b180c08e81278c120bda08ec6050c0604a45e985a90792049a068c0d1027204740958bc8823b034430186090c0a054c5e386090c06047409f8a410c06072c4ca413f8c0a180c303860917022d7c51d86bf0e2e1cac6248666827318b4473817c81a31824094862d0c0618ac06882f70069034630186070c120342095cc67025e305208ec11d0253182403c412798e604ec673411d824e24bc08e82a9054e1a843018129018a20d45d44129823a0aa415386a10c06182417b8bd3065a31cc3cb8896824f1814301860903ca054c1c9411d8c062bda087c51119650426312876b0691041607883dd065e0ac4004410397860dca07dc28b0fad03d62bc901081e3143c15c40ed82b605dc533818a8003000436440eb8002430206dc0db0729039e20b854d03cd03961ab81cb031e033e17780ce801316dc00487b481af117407a40cf828a033c212801509f22a6a067c0cf00f103561aa8138819f006421240838106206c0fc40bf8a3a29fa050c621014102f634a8485047d02de2728d1c816701e42b040b189ea0052056c6210029017602e80148137360c545404d94ea01345a14093986e1b4c33e87230d460f5a039c2f3014a075a015c43f01b60e1a00bc01715b6200c0398a41005620c4273809280e71e2400c816108ce11843a08968802f20c400b802b14820064276808c802f14440bb883109ce005c4018073011a20cc6cd401785f6429c017801b10060db45cf8b8908a61e2428880731682023400b8bb7069e04fa049cb8910621374288817702862e7c1b68d0b15490236418872509f901ce41888030a22118c27e817d082a21a41b685bc80572d9c0808b67005620c426e8b9f154a0cb41748d20805702345c488030f1200ac56d831b063223d44178b410802340c38f86b5139201ca015c02b14821c9400c402b862602345c48511058e2a9403c802a811b20c4276801914822a940b88b6700f213746908b9e80e71e2c552407198760a7c03889dd156a1f0c3cc885b105a0dbc406407186ce0e040ec81e1066a244a037c257013501b60e3803e8003205c049887f002a13e400c806d00e601c40008625017e) (ReplayFast.packedGroup 6 0x6cc566815e81b30b4416780cf056a250a029c6270f6d01168028dd3024a4032009c053008a1434275801315d9032644e8bb6817b132425c816a8177265406781c705a22d9c68386ca816b18940908ba8815727743f240a39752028c05540b182b21fe2055c0470a2218942dd80b68147011c012409793da011e0238ba8811f059480a408d811e168c04680028127238c03b408f8b46002c049808f016a169c23080bb05da00240ee80f1193a08cc21382410cda11c477b8d55012e15c4773409787ee234c8c380d881272ed45db854b0176168c2d382ed01e2146c2928003184e19b42828b40811f2ed45db854b0b4e11842d180f10cda11c4047854f00060fac228837f0c1615ec3a3874f0bb22d02047c4610b6e15d4382835b07d61142046c0f1001611c45db866d0dea3bcc1e98b4080df01bc002407d96ce1b4c3518abc80ef245456d8a21171101964f6807f1681008e03c807700ea0a0c3cc400b8016008c050806516cd002e01180a1001603fc48a40618a36012e1728bb68047019400c82910017144448e8789001205dc011853f01c602ac025862722ea433485480630036025c47a84630512006400586988097008c288891d106205c4310802300960194046404b801214440bb80ab123a20c427684ef0032009e28882f7065a438c0b84023923a02c401180b501c20cbc01384ef0edd009e48e802301c20cc419780b5216a0bdc048876e804714440bb8027136e14440bb80b1123a009c03e84c3023e008c00482f70f62095c0128096804714440bb80b1123a009c03e802309da130c08f8be10a6e00243c487630332050c064846505260bdc5db808f05b2070c025809700c22ec45528adb183a1ce436f9170811f17cc2fe808e80470024288802305f205c2011d175004607148aa82290b562eda03ec91d0a22028400c807900fa147c0b8407d8c4202c2013c0b1065a1884004832f055a14440bb8199194a009c090828b050e2474058832d09861e2437782f9014617cc0bb8199065e0a6c0a1807d01260b640e18bb7154a27b456d83031496093a051c17703320cbc65280f9004e028c049808f0bfa0b642b580fd02b5023e44a866d176e023c56d822713d902c6058832f123a29c4288817703321f2c013812104b6006c07186a5002a1e2437790a68163247453880e30a221f2c0bb819900121e2423280b108c62b6400d90a681631a9400a82f880cb02c405e816f00ca09ba0b8c331016e038420d416f8f0614340bb8169979a047a05ec0b105f220f427980bd02d201963c1850d003213cc0324169816209ba0b2d0190a063d9a0b0c3e500a905565d881cb14810536431845d08dd03d607a901e828f0edc200413987421002093c3a7080104961d2840082370ea42004105875e1002081c3b1080103ee272840081ef0ecc20040ef89c61002075c383080103a6092818c81bf02c410b40d5819e281a015c3bf0055032e314842a8123277404840c7819e0d7205ec009171d01c62d080708027128c00940b9819e147a055c1970ce9027603c89268133033c138409184920a02044c0cf0ef10216067870a80d708246b1405b9f1218847cc405980f20ff47664025804a33bc5d840578a1e0132024cad3062a2a72023c00915ed00ee0008126800f0054200862f0c4e1e2401d832d06621654003828911e900861a8840080030004313802104ce46e412083d108b60164139915701de0cbc8a4864300d603aa010c00100420a9c00080090122094c8aa80bd08aa0fa4023816507be046c1f140478b7a06a40018625120e1ba428186f5219a032c90083eb0c6a109c0a3852121b20ccc02d804904fa053456840218c52189c312891b14ce05e2000c0010a3e033c04e8331054e097412890b100f2015c8aa845b0156006405c9201035618d41cf833304f64362000c0470152018c0008629231900061e6863500b609041e8827521fa021437a8d15084e008400040858c522f0a004c0090a22021400c82310112037c00a40898a220214118891d020a051428f804786520a92004c0850a2208c405080470b3a06540044047810a1444118817d04ba011a042c0c7065e02240cf851101320284258878901d2035429b882f052602144ca40e9818e011c28881031239035604480990e26028428880c7065e03a41218861176228640c18b6719622eda044c7250131011e19783e9030e011c1e880890c8603ec0d191691005031e04c8861015a1c9405ec6251a2a308c03140ad8a2202dc130891c814313e400a4099803216a403c891d015a1444198851f04c202da04ac4f10029007e2dc850f016d001e31080070142033c0b48afb073e0064441831f10f9001e310816f0a7e143c314862f1006187427784f5073e170c0b9817100320c7c0b0801f0b06001c1ca803105a600d406a80cf1b963fcc1d78ff8800f0e7c00c831f018e02d4062836b017a1e8409c8b27006a035404c8006803f0c7c1cf85c30736179c0aa8399016a031407b801f012a04e401a80d5000f033c0034161873e1884277859b0736179c062816082f7402480185031ec505ce0b7880309ea188457d817180f20a444a4416f868a188408f40d5934e03543d1416d839a0b420b5c22b079610020b4c0790141058609c811e81db081c01f400b801603b205ec00b0179036e00580da81cf)) (q (ReplayFast.packedGroup 6 0x3ff2016c01700ce4864060800d002a010c1928197000600b480d90171f1e04ec157402d805a02fa036c017002a019c2bb92190182012c0218c07092e035c036405b80de019c2bb9219008613740388b65078607b4294801700ce15dc90c80c1046e15e479a812300b501c603780670aee012c03885d3018a113c2268117185a3ff2038c0670aee174c57d87b080df010c5bd406d81821ea407a84a9094e3cd2033c01700a20a2442e806380a22bec18f40618032007c18f405f82363fd202bc1051ff1011e00b8249014a00b601681f1008d01464ae804b86260cb4025404d8b36005a025caed00872bec00b80570096167c5dd8043009a01444414057802e010c026804b0f8e007c223888300ca033c07780d31baa13d43d18057134e013c0418dcc80af005c021804d003e220c025859b1776014622c81ad14c1010e021804d802e028400c4043802e1f1c0218cfb063e007c27c81308087005c3e3804305ad012e00b804b09f21642025c0170baa0064032804d0c2e166c31184f500961e8c44189a7019e034c0278da31b9a07241b9881b1339013600b80190baa1f1c02588830eda033c0698dcf03fa0e6c1b582068097005c00c85d5063e1f1c16a8043857e04541a0402f810a00d2016c51d12ed00960678dcb1f66084c7f24021857a0494026401f802e0eec15d801909b62b2400b8625057604c402f861f005a004c4ee815d003e18bc010816b004a120c50e8109002e04c402f86250576187c009815d003e00840b58025005a27742418a1d005d0096016814116a5008600b862f0c4a0aec098805f0c3e00b400c8021004a143c0a6875312b2014431b80cc804b18942348d9b01a22dbc31b84d48043005c087811d08d1007e00b81310c4a0aec02f861f005a00644ee80b70ade1694366813f143a007c0108b7d01362bc2010c625057604fc017401f802e189415d813100be187c05b856f0b4a1b34059801302ba02f429d87f08037143404f801795ee000c5d4800b003e005c00980570036290400480210a3a024a010c0171752006c5db801f1482015c2868625008608c45d885491682012c396808e803727b4033801b004a018a00dc0170042007c0308bb71482006c0e1868d02a5006e5d4814500160b4436586df15b60adc00d80a680cf0514033801f1481019e030801700ae2ea40058013132a2a9428e80770c4a091c5db8827176101865a083ef00c2018e00b8ba9003e004c06f814505ee147c196833110d21654652849f159d018600f8a41132a245403f8ba90016007c0e380d90da20dec127829b0f1d015e00b80131711012e00b801317122a9423c86e68043169c00b85a315262ea200fcba9002e006400f888103a9007e00c850d00e2019c63484f30026032a00dc77d1609005e5d4801b16ce2bdc005850f0042290400f80f10b6a27b402b8adb009604b400b908920a62edc2f185f90006089c4718bdb154e100c5c4834f06261494116806321560fb2025caf70042290448a81450b6a015c56d80f113da002c8c286cb00061b7c0a480c8803f006c0108a410a1e2bdc0058b671762007c025891500c22b6c09589ed028a0f84001807d02d901865c48a4111c62f6a025cbb11482002c4308025028a27b43de8adb176e089c053877d0805007e5d880211482143c57b800b16ce007c56d814500062a9c205804e80432bdc00c840b15ee00845db800b16ce2e2423a804b0012010c48a800315b61ffc0a4851d1a11012e5c48aa513da00fc0678b6702a22b6c05180030b662452010c0190f8a167433688f280372d9c57b8ba9001601b400d87ff1711006e57b8ba900de0084025801b15b601845da89ed154a06045db406d80c22ed457b8ba900de0084025803f0e2e1b5c036801b15b6031c552406d8e2e1cac5a08b89011e000a030caf7004200642ce806e809717a4046402180de2bdc5d48b67168229040258009011a2454471800308ee1674010879d1549012e5208af71752002c5b38b4113da012c2ee8145196a0b2c5c486cb0da6006c395869115b6000c3f4891500c2005a025c9ed148201b4520809116822d9c5208af71752002c16786cb0e56025c5c4801b00062b6c23b8bd70c66012a04bc4750c1a1912048c2b5154901be5d8809113da00fc0e48b4116ce2bdc5d4800b00de059a048caf717522d040058bb116ce26540728a410012245403784910e2e000c36f871b0cf6060c552856303862b241d18ada811f31845db406f88ee000a022c013002a18844fb811e804f009c02240658c4a02e433c88830151016604782bd023601368088f650a06402a023c51d1705009e0138dcd02364002013c139020a373a011c0dd09b5007e00d80470c4a08c42d1861b003e277400c84ed0722014409a82051561007e17b8625003608c40a2804700260134005801f00460cc4131825f09da3a9c1b9822102aa016200dc01b06922bdc0488a410036028c05a8af70692004c048862f000616d40588bb7012e002c5a08027119e02ea00dcaa51752183c0098b67000611dc00d82b5122a1c241638625176e238c3c5879d0d9619142a58549176a2ec41238b410b3a0082017c2bb0dda00bc11c815e8037019452082bb0156189457b811915921bb401780e70036057a032ca410c4a2bdc5d489150b46002c123806500dd00be01782c1036a) (q (ReplayFast.packedGroup 6 0x212017c01719f604c2014c095013d009600b8028803b015c054809d00ea005c0ff86bd177601048d285c1003a00bc05080ab014a009404440a581563f9c7db82131b9d00960558017001a029c41b8025010a023405285bf094a012c0248c4f1541029e00b8fff014e3cf2055cce1012e3ffa050c5c1234a010435e80cf0032028467080971e8612ac816409d850e0272054c05702c5029e255808c80e703040f981ed0af221b202bc07300ad02261078bbb011100b628e8002805300a405381a1005a403a014c0a9005203dc6e640a9a00e04146ea40a7824e046c6ea4065a4320174076400180020192011c00100450296000876c814700043d940a1800206e204fc0010d5502760008772812f0004441409580024762049c001034902460008766811f000444c408d8002111a045c0010311021e0008732810b000422c408380021e8a03fc00112a1005e607801680fb13c400b407b89de005a03bc619002d01ce30b801680e30004571406f80022372036c001063d01ae0008af080d3000457a406780022bba031c00114c1017e00082aa80bb000417a405b8c42005a02bc623002d015600089be80a713d400b405180022ae2025c5a1002d011e2b88758808b03ec00240438002021a01dc00115e500d600680788067003403c8dd31f1604bc768402f8066217c11a8308805b03dc6e7402b80022bb2010c001140500660008ae8802b167c00b400b802e034c6a286211aa1001e00b80010c3217dc02a81611a2a1342002cae50003005c00a86210042000401781070139000601780790002128c4fb8e6a800300640008b4b002e000400c801509de2d62000c0070202005c00585a1002e001c0058095014200fc0178079002a00b412083c907860f1c7688d451d9e3b341828005000223ac7534001805e01e4000802b12de304c060820d1d8900b600b800b012a00fc0178079000e07940c88ea68017005c01f802f00f2006400a802d09f6002c021402d802e00fc0178019002a13bc452802f00f2010a015c017005e00640008291007e033c2cf8042804300bc00c800b1149002603c802080030cc401a800100120ac448e846900120cc401a82b1123a00ac01780788057005c01a80090002006400a84fb03f200b2004c001006a0cb400c8009210642bc08f4009805600240008035002e006400a84fb08d200bc03c802d804e131c08f402b802e000400c8035005a0cc419690c9002a00ac48e84fa8057005c00c802f00f2001c00a84ef121200aa016c32d066200d400090c9003200b4841891d06921cda016c05306620cb4864802d11b615d2016c017002a0cc465280350002127c01785fd0a9e036c0164001800200ec196833105120ab407081748003005c2d080150c3a00042cf8095065a047c0cd81568077005c04a8168806b00ec19683310512022c156402b86e63ed46d180d30381001e00b802f00ba005c00a8621002e00bc00c8035002a13ec005807900563b34003804381a63512003c007005e0064492402b802e00bc00c8035002a13ec0058079000e0dcc6a2859b01a624c43f9892b01d63b3a003c017006a006400a8043008a13ec3108017005e00ac0038bfa8087010c022c017005e0172021c043005e01140268a38808b010c01a802f003201145088a15142e16d40758a370016143c14e892901a6352a022c03f005e00d451380d3147a005c01a8019002a13ec287800b005e010c07580450f9a22cc2da829d1a95011600b80eb0c22005426e871b0e2e1a0c39081470dfe12ca021c017005e017400b80350032005427d800b005e289c50d8475009e201c51f4035802e00bc03d8014805f005c179800c805b01e40134021804205ea015c0790a3d00660228016801b010c00680cf1311003600b8019001a010c015859f130d00ae00b8051001a010c01585d5063e0924052807316ca2e0c54b810b00d603a2015c0170032167c00b80670f3603040288019001a010c01584f119f6018c57d864d10ba230c120825d078e0f241e187db005a2a5c0238002805b3cec0918dd68057005c0338051002a07d200cc06700321e6c0dd4019805a01840258dcb0032019c060802b1fe600fc04c880b06d63fe4034805e805700b4030804b1b96147c00f801900ce010c0818125020a3fec7fa8ff90056202c3a982bf005e044c01a402d80c2012c6e5802d1ff203dc08d8ffb1fea131c335402d809601840168ff3008611a4207840d0a3e306a017c06100ce012c04c80250f360302016c02d00c2012c6e5801f0032019c0818125020a3fec7fa8ff9098e202c2c78fe506be00d2016c0610096372c00c800d00ce010c90c80c1005a3fcc0828056805b012c0308dcb00b63fd4016801300ce486400f801907723fe407b8ffb098e1ca4017405b80ce486406080610096372c00c800d0086046c02bcff9101602644c3402d8fe60f5402b8ff2801b0034030801900ce15dc90c80c1009600b47ff85a519c202140a58098805b15dc016844d0ba500b60258dcb0aee3fd408d84431ff1003600b87c9002e15dc033804b00de016c00a800d0ba61174227844d0449003600b805b002a012c021800d01ae3fec7c2813b1b95003600b857700de016c036800d002a019c025802d179a125c7b08ff71ffa140c001402d80de016c0368577009600b47fd8f310952) (ReplayFast.packedGroup 5 0x2c00a803b00c600040018027007e004c00b80110d0e191c3a3873b0b0e0154038881b0055000e007806a8003003c002800909ba000400682a1003a2564047801d0049000600580190012137400a800708160034150801d0002256406180c50a4e174c2a0853d123e0f141e085110006008c6c78dc31afa376c6f1814f1bb9003600f80088003003c00484dd054200740888959001a0094000804901160d5c6c881331a91001e00580290012137400a840b000e000c010801b004a008e000808708ee03fc011401b8576006c16c4023801e0214024853301150086056805e803f13740574019803201b400484dd0026138404680248033002426e89df015d0026004803f0032002c0078005002a010c35e91a51bc2380c00b8084803300640058015007500666db81f100c5003e025800b8026002c030801f007e008c00c40018002020a006c001039d0016010802d005e00fc01880010396001400a804f001e01bc04d800d00a100c6013803a805f00040168005004201c401f810101c900b60138067002a002e01f8001000a03ec01081010015009e016802700d500b6016800100960112016c03f0012012c01080d31aa204040094027802600840808021007e31fc010843d007d009619f82db1d2a04dc6c7401b9012024a009c00500030094000833500360f142504001802600dc00040258056143402985428047028c031401981a603ec0048de0802f16fc034400b805e002a007c02f05b9003601782c880030174000400980b6000608f8017001a0024009807700f601f426384bd0032000403c8025004e011c0868111018602540078022804b005c004800d0002006408f84bd00fa01ec03b875301020244088800f178a008e103807e8033047c00b800900f601dc00680790a3e013409480190181002608f8115006233ec08b80c514c6005c1a28bcd001a008c1ca80250ea6366c09e80530006091c0868008804b047c08a8031022e03140118395002e0d145e6800d00f20fb402c80028047030c006804b002a02545e28064803b066c011806c803300f401f4017801a007400c804b03ca00941e0802d00ae005c01f8033019e022402082071f6e170425580d4806719a401c402d803a017a00cc019002e3144098401980ae006402080eb0075006600b8019006a009402b801707aa00b4808402580ae003403c8073004a00ca039c00d009600fc035803b00c610440104041802e006200ec00d00f20072017c0cf007d007600b8131003a031408b401d805e005c0988bcd003a015c6288115022e00c407980c3012a07dc18585d30082289438a809708bd0106060809900e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32625 : (runProg 6 (evenMask 217) (s32625,get4 s32625 0) p32625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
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
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h63 h64 h68 h74 h76 h80 h84 h91 h94 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have good : Claims4 f s32625 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4369 u32 32),Z7741,(R u1 Z4 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z5335,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1952,Z6062,Z1952,Z1952⟩,⟨(R u121 Z2964 121),(R Z6878 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z268,(R (R (R Z4724 u56 56) u60 60) u120 120),Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5475 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z6336 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3439,(R Z7058 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z456 12),Z5024,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5670 u60 60),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2294 u76 76),Z6620,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3656,Z7185,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R Z5805 u60 60),Z1771,Z1771⟩,⟨(R u116 Z2640 116),(R Z6773 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨(R Z4072 u32 32),(R Z7433 u80 80),(R Z4072 u32 32),(R Z4072 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4503 u56 56) u120 120),Z7769,(R u65 Z24 65)⟩,⟨Z1023,(R Z5383 u48 48),Z1023,Z1023⟩,⟨Z1974,(R Z6132 u74 74),Z1974,Z1974⟩,⟨(R u116 Z3117 116),(R Z6898 u74 74),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4932,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5503 u56 56) u91 91) u117 117) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2188 u74 74),Z6412,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3495,(R Z7082 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5705 u56 56) u60 60) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u63 Z2417 63),Z6708,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3716,Z7216,Z3716,Z3716⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5205 u56 56) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1819,(R Z5838 u48 48),Z1819,Z1819⟩,⟨(R u116 Z2706 116),(R Z6795 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨(R (R Z4130 u84 84) u91 91),Z7491,(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4592 u109 109),Z7826,(R u1 Z41 1)⟩,⟨Z1076,(R (R (R Z5415 u56 56) u60 60) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z6200,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3319,(R Z6942 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),(R Z4957 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),Z5537,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2221,Z6480,Z2221,Z2221⟩,⟨Z3531,(R Z7106 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u12 Z570 12),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u65 Z1695 65),(R (R (R Z5750 u56 56) u60 60) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z6736 u68 68) u74 74),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3782,Z7262,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z856 65),(R Z5250 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1850 116),(R Z5964 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2837,(R Z6829 u68 68),Z2837,Z2837⟩,⟨(R (R Z4243 u56 56) u120 120),Z7548,(R (R Z4243 u56 56) u120 120),(R (R Z4243 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4663 u48 48) u56 56) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R (R (R (R Z5440 u32 32) u56 56) u91 91) u120 120),Z1118,Z1118⟩,⟨Z2061,Z6272,Z2061,Z2061⟩,⟨Z3375,(R (R Z7038 u74 74) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),Z4992,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R (R (R Z5595 u32 32) u56 56) u120 120),Z1358,Z1358⟩,⟨(R u12 Z2246 12),Z6544,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3591,(R Z7146 u74 74),Z3591,Z3591⟩⟩,⟨⟨(R Z649 u109 109),(R Z5132 u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1746,(R (R Z5780 u56 56) u120 120),Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6753 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3835,Z7353,Z3835,Z3835⟩⟩,⟨⟨Z910,(R (R (R Z5295 u48 48) u56 56) u120 120),Z910,Z910⟩,⟨Z1898,(R Z6008 u68 68),Z1898,Z1898⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6852 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4303 u56 56) u120 120),Z7639,(R (R Z4303 u56 56) u120 120),(R (R Z4303 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4396 u48 48),Z7745,(R u1 Z11 1)⟩,⟨Z973,Z5357,Z973,Z973⟩,⟨Z1956,Z6084,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6886 u74 74) u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z287,(R (R Z4914 u48 48) u84 84),Z287,Z287⟩,⟨(R u71 Z1163 71),(R (R Z5479 u60 60) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6356,Z2151,Z2151⟩,⟨Z3446,(R Z7065 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z5034 u60 60) u109 109),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1495 u94 94),(R Z5678 u60 60),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6640,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3671,(R Z7193 u80 80),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5175 u48 48) u56 56) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R (R (R Z5814 u56 56) u60 60) u120 120),Z1790,Z1790⟩,⟨(R u116 Z2645 116),(R (R Z6780 u68 68) u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4084,(R Z7446 u80 80),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4543 u56 56) u120 120),Z7777,(R u65 Z28 65)⟩,⟨Z1034,(R (R Z5390 u48 48) u109 109),Z1034,Z1034⟩,⟨(R u7 Z1981 7),(R Z6148 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3198 126),Z6906,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4937 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R Z5510 u32 32),Z1222,Z1222⟩,⟨Z2196,Z6428,Z2196,Z2196⟩,⟨Z3503,(R Z7086 u74 74),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z554 12),(R Z5078 u84 84),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1637,(R Z5715 u60 60),Z1637,Z1637⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z6716 u68 68) u80 80),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3722,Z7232,Z3722,Z3722⟩⟩,⟨⟨(R u1 Z817 1),(R Z5213 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,(R (R (R (R Z5850 u48 48) u56 56) u60 60) u120 120),Z1825,Z1825⟩,⟨(R (R u116 (R Z2718 u84 84) 116) u120 120),(R Z6800 u68 68),(R (R u116 (R Z2718 u84 84) 116) u120 120),(R (R u116 (R Z2718 u84 84) 116) u120 120)⟩,⟨(R Z4154 u84 84),Z7506,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4602,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,(R Z5426 u91 91),Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6212,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3324,Z6974,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4962 u91 91) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5559 u48 48) u109 109),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2226,Z6500,Z2226,Z2226⟩,⟨Z3550,(R Z7125 u74 74),Z3550,Z3550⟩⟩,⟨⟨Z609,(R Z5110 u84 84),Z609,Z609⟩,⟨(R u65 Z1703 65),(R Z5757 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),(R (R Z6740 u68 68) u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3787,Z7268,Z3787,Z3787⟩⟩,⟨⟨Z877,(R Z5273 u117 117),Z877,Z877⟩,⟨(R u116 Z1861 116),(R Z5974 u68 68),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2848 u56 56),(R Z6838 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4260,Z7578,Z4260,Z4260⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4668 u48 48) u60 60),Z164,Z164⟩,⟨(R Z1126 u94 94),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2077 u120 120),(R Z6296 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3382,(R Z7042 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4999 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1394,(R (R (R Z5622 u32 32) u56 56) u120 120),Z1394,Z1394⟩,⟨Z2270,Z6560,Z2270,Z2270⟩,⟨Z3610,(R Z7152 u74 74),Z3610,Z3610⟩⟩,⟨⟨Z653,(R Z5142 u84 84),Z653,Z653⟩,⟨Z1753,(R (R Z5789 u48 48) u109 109),Z1753,Z1753⟩,⟨(R u116 Z2590 116),(R Z6757 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3854,Z7367,Z3854,Z3854⟩⟩,⟨⟨(R Z914 u84 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6020 u68 68),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2952 121),(R Z6858 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4322 u91 91),Z7693,(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4412 u56 56) u120 120),Z7751,(R u1 Z16 1)⟩,⟨Z981,Z5373,Z981,Z981⟩,⟨Z1963,(R Z6108 u74 74),Z1963,Z1963⟩,⟨(R u57 Z3032 57),(R Z6890 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z293,Z4921,Z293,Z293⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5485 u56 56) u91 91) u109 109) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6368,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3456,(R (R Z7071 u74 74) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5048 u56 56) u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1499,(R (R Z5685 u60 60) u109 109),Z1499,Z1499⟩,⟨(R u126 Z2390 126),Z6658,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3690,(R Z7198 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1799,(R (R (R (R Z5820 u48 48) u56 56) u109 109) u120 120),Z1799,Z1799⟩,⟨Z2651,(R (R Z6785 u68 68) u80 80),Z2651,Z2651⟩,⟨(R Z4096 u48 48),(R Z7457 u80 80),(R Z4096 u48 48),(R Z4096 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4556,Z7791,(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5395 u60 60) u109 109),Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z6172,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6922,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4944 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5514 u32 32) u48 48),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2209,Z6448,Z2209,Z2209⟩,⟨Z3512,(R Z7092 u74 74),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z558 12),(R Z5083 u84 84),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5725 u48 48) u109 109),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6720 u68 68),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3739,Z7248,Z3739,Z3739⟩⟩,⟨⟨(R u65 Z840 65),(R Z5222 u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,(R (R (R Z5860 u56 56) u60 60) u120 120),Z1833,Z1833⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6808 u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4171 u84 84),Z7518,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4623 u48 48) u109 109),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1103,(R (R Z5432 u32 32) u91 91),Z1103,Z1103⟩,⟨Z2024,Z6232,Z2024,Z2024⟩,⟨Z3331,Z6978,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z337 7),Z4970,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5569 u48 48) u56 56) u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2236,Z6508,Z2236,Z2236⟩,⟨Z3568,(R Z7132 u74 74),Z3568,Z3568⟩⟩,⟨⟨Z621,(R (R (R Z5120 u32 32) u48 48) u84 84),Z621,Z621⟩,⟨Z1723,(R Z5762 u109 109),Z1723,Z1723⟩,⟨(R u121 Z2542 121),(R (R Z6744 u68 68) u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3805,Z7284,Z3805,Z3805⟩⟩,⟨⟨Z887,Z5279,Z887,Z887⟩,⟨Z1876,(R Z5988 u68 68),Z1876,Z1876⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6842 u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4276,Z7593,Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4688 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5462 u60 60) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2082 u120 120),(R Z6308 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3388,(R Z7048 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),(R Z5013 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u12 Z1408 12),(R (R (R Z5640 u32 32) u56 56) u120 120),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2276,Z6580,Z2276,Z2276⟩,⟨Z3633,(R Z7158 u74 74),Z3633,Z3633⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1758,(R (R (R Z5793 u56 56) u109 109) u120 120),Z1758,Z1758⟩,⟨(R u116 Z2602 116),(R Z6761 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3875,(R Z7402 u80 80),Z3875,Z3875⟩⟩,⟨⟨Z926,(R Z5317 u91 91),Z926,Z926⟩,⟨Z1925,(R Z6032 u74 74),Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R Z6865 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4334 u91 91),Z7729,(R Z4334 u91 91),(R Z4334 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4474,Z7760,(R u65 Z20 65)⟩,⟨(R Z992 u52 52),(R Z5378 u117 117),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨Z1969,(R Z6120 u74 74),Z1969,Z1969⟩,⟨(R u121 Z3047 121),(R Z6894 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z297,Z4927,Z297,Z297⟩,⟨Z1177,(R (R (R Z5490 u48 48) u91 91) u117 117),Z1177,Z1177⟩,⟨Z2183,Z6392,Z2183,Z2183⟩,⟨Z3471,(R (R Z7077 u74 74) u80 80),Z3471,Z3471⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z5065 u84 84) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1581,(R (R Z5695 u56 56) u120 120),Z1581,Z1581⟩,⟨(R Z2396 u109 109),Z6680,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3710,Z7204,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z746 71),Z5194,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1815,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1815,Z1815⟩,⟨Z2665,(R (R Z6789 u68 68) u80 80),Z2665,Z2665⟩,⟨(R Z4116 u60 60),(R Z7470 u80 80),(R Z4116 u60 60),(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4578 u56 56) u120 120),Z7808,(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R (R Z5405 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),Z6188,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 (R u63 Z3221 63) 64),(R Z6932 u80 80),(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4949 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5518 u32 32) u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,Z6464,Z2216,Z2216⟩,⟨Z3524,(R Z7098 u74 74),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z563 12),(R (R (R Z5089 u32 32) u84 84) u91 91),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u1 Z1672 1),(R (R (R Z5735 u48 48) u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2491,(R (R Z6732 u68 68) u74 74),Z2491,Z2491⟩,⟨Z3775,Z7253,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R Z5231 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,(R Z5956 u68 68),Z1845,Z1845⟩,⟨(R u126 Z2818 126),(R Z6818 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4219,Z7527,Z4219,Z4219⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,(R (R (R Z5436 u32 32) u48 48) u91 91),Z1109,Z1109⟩,⟨(R (R Z2054 u48 48) u56 56),Z6248,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3352,Z7003,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4983 u32 32) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2240,Z6520,Z2240,Z2240⟩,⟨Z3574,(R Z7141 u74 74),Z3574,Z3574⟩⟩,⟨⟨Z628,(R Z5127 u84 84),Z628,Z628⟩,⟨Z1735,(R (R (R Z5771 u48 48) u56 56) u120 120),Z1735,Z1735⟩,⟨Z2560,(R (R Z6749 u68 68) u80 80),Z2560,Z2560⟩,⟨Z3824,(R Z7295 u80 80),Z3824,Z3824⟩⟩,⟨⟨Z899,(R (R Z5288 u109 109) u117 117),Z899,Z899⟩,⟨Z1893,(R Z5998 u68 68),Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z6847 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4284 u109 109),Z7623,(R Z4284 u109 109),(R Z4284 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z6320 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3427,(R Z7054 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5018 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5660 u56 56) u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2285,Z6600,Z2285,Z2285⟩,⟨Z3645,(R Z7167 u74 74),Z3645,Z3645⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z5162 u56 56) u84 84) u120 120),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1762,(R (R Z5798 u48 48) u117 117),Z1762,Z1762⟩,⟨Z2632,(R Z6767 u68 68),Z2632,Z2632⟩,⟨Z4060,(R Z7412 u80 80),Z4060,Z4060⟩⟩,⟨⟨Z943,(R Z5322 u91 91),Z943,Z943⟩,⟨(R (R Z1945 u46 46) u54 54),Z6052,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),(R Z6871 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4344 u48 48) u91 91),Z7736,(R (R Z4344 u48 48) u91 91),(R (R Z4344 u48 48) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4388,Z7742,(R u1 Z5 1)⟩,⟨(R Z969 u91 91),(R (R (R Z5349 u32 32) u56 56) u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1953,Z6068,Z1953,Z1953⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6880 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z269,(R Z4904 u84 84),Z269,Z269⟩,⟨(R u7 Z1149 7),(R Z5476 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R Z6340 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3441,(R Z7059 u74 74),Z3441,Z3441⟩⟩,⟨⟨Z459,(R (R Z5026 u56 56) u120 120),Z459,Z459⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5673 u48 48),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z6628,Z2310,Z2310⟩,⟨Z3663,(R Z7188 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5170 u60 60) u84 84) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R (R Z5808 u56 56) u120 120),Z1773,Z1773⟩,⟨(R u116 Z2642 116),(R Z6775 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4076,(R Z7440 u80 80),Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4504 u56 56) u120 120),Z7771,(R u65 Z25 65)⟩,⟨Z1024,Z5385,Z1024,Z1024⟩,⟨Z1975,(R Z6136 u74 74),Z1975,Z1975⟩,⟨(R Z3120 u128 128),(R Z6900 u74 74),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4933 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R (R Z5504 u60 60) u91 91) u117 117),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2189,Z6416,Z2189,Z2189⟩,⟨Z3498,(R Z7083 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5071 u60 60) u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1603 u127 127),(R Z5709 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2423 u48 48),(R (R Z6713 u68 68) u74 74),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3718,Z7220,Z3718,Z3718⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z5206 u60 60),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨Z1820,(R (R (R Z5840 u48 48) u56 56) u120 120),Z1820,Z1820⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),(R Z6796 u68 68),(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,⟨(R Z4147 u84 84),Z7492,(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4594 u48 48),Z7827,(R u1 Z42 1)⟩,⟨Z1077,(R (R Z5423 u91 91) u109 109),Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z6202,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3320,Z6953,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4958 u91 91) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R Z5538 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,Z6484,Z2222,Z2222⟩,⟨Z3545,(R Z7107 u74 74),Z3545,Z3545⟩⟩,⟨⟨Z599,(R (R (R Z5100 u60 60) u84 84) u91 91),Z599,Z599⟩,⟨(R u65 Z1698 65),(R Z5753 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6737 u68 68) u74 74),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3783,Z7264,Z3783,Z3783⟩⟩,⟨⟨Z864,(R (R Z5255 u56 56) u120 120),Z864,Z864⟩,⟨(R u116 Z1852 116),(R Z5968 u68 68),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u63 Z2839 63),(R Z6830 u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4248 u60 60),Z7561,(R Z4248 u60 60),(R Z4248 u60 60)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R (R Z4664 u48 48) u56 56) u120 120),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1121,(R (R (R Z5441 u32 32) u60 60) u91 91),Z1121,Z1121⟩,⟨Z2067,Z6284,Z2067,Z2067⟩,⟨Z3376,(R Z7039 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z364 71),Z4993,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1363,(R (R (R Z5605 u32 32) u56 56) u120 120),Z1363,Z1363⟩,⟨(R u12 Z2251 12),Z6550,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3593,(R Z7147 u74 74),Z3593,Z3593⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1749,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1749,Z1749⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6754 u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3837,Z7354,Z3837,Z3837⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5300 u56 56) u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z6010 u68 68),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u121 Z2949 121),(R Z6853 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4304 u56 56) u120 120),Z7654,(R (R Z4304 u56 56) u120 120),(R (R Z4304 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4402,Z7748,(R u1 Z13 1)⟩,⟨Z975,(R (R Z5360 u56 56) u120 120),Z975,Z975⟩,⟨Z1957,Z6092,Z1957,Z1957⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6887 u74 74),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z288,(R Z4915 u84 84),Z288,Z288⟩,⟨(R u71 Z1165 71),(R (R (R Z5481 u48 48) u91 91) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6358,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3447,(R (R Z7068 u74 74) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u12 Z503 12),(R Z5037 u48 48),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1496 u94 94),(R (R Z5680 u48 48) u109 109),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6644,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3675,(R Z7194 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R (R Z5817 u48 48) u109 109),Z1791,Z1791⟩,⟨(R u116 Z2646 116),(R (R Z6782 u68 68) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4088,(R Z7448 u80 80),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4544 u56 56) u120 120),Z7778,(R u65 Z29 65)⟩,⟨Z1044,(R Z5391 u109 109),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z6152 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3204 126),Z6918,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4940,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5511 u32 32),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2198,Z6432,Z2198,Z2198⟩,⟨Z3505,(R Z7088 u74 74),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z555 12),(R Z5079 u84 84),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5717 u109 109),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6717 u68 68),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3733,Z7237,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5214 u91 91) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1827,(R (R Z5854 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2735,(R Z6801 u68 68),Z2735,Z2735⟩,⟨(R (R Z4160 u84 84) u109 109),Z7508,(R (R Z4160 u84 84) u109 109),(R (R Z4160 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4609 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5427 u91 91) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z6216,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,Z6975,Z3325,Z3325⟩⟩,⟨⟨Z334,(R (R (R Z4963 u56 56) u91 91) u120 120),Z334,Z334⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5561 u109 109),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2230,Z6502,Z2230,Z2230⟩,⟨Z3563,(R Z7128 u74 74),Z3563,Z3563⟩⟩,⟨⟨Z615,(R (R Z5111 u84 84) u117 117),Z615,Z615⟩,⟨(R u65 Z1704 65),(R (R Z5758 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R (R Z6741 u68 68) u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3789,Z7274,Z3789,Z3789⟩⟩,⟨⟨Z879,(R (R Z5274 u56 56) u120 120),Z879,Z879⟩,⟨(R Z1866 u68 68),(R Z5976 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6839 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4266,Z7581,Z4266,Z4266⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4683 u56 56) u120 120),Z194,Z194⟩,⟨(R Z1127 u94 94),(R (R Z5452 u60 60) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2078,(R Z6298 u80 80),Z2078,Z2078⟩,⟨Z3384,(R Z7043 u74 74),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z398 1),(R Z5000 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1396,(R (R (R (R Z5629 u32 32) u56 56) u109 109) u120 120),Z1396,Z1396⟩,⟨Z2271,Z6568,Z2271,Z2271⟩,⟨Z3613,(R Z7153 u74 74),Z3613,Z3613⟩⟩,⟨⟨Z654,(R (R (R Z5145 u56 56) u84 84) u120 120),Z654,Z654⟩,⟨Z1755,(R Z5790 u109 109),Z1755,Z1755⟩,⟨Z2593,(R Z6758 u68 68),Z2593,Z2593⟩,⟨Z3861,(R Z7398 u80 80),Z3861,Z3861⟩⟩,⟨⟨Z915,(R (R Z5308 u60 60) u117 117),Z915,Z915⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6026 u68 68),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2953 121),(R Z6859 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4330 u91 91),Z7696,(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4416 u60 60),Z7753,(R u1 Z17 1)⟩,⟨Z982,(R Z5374 u109 109),Z982,Z982⟩,⟨Z1965,(R (R Z6112 u74 74) u80 80),Z1965,Z1965⟩,⟨(R u57 Z3033 57),(R Z6891 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,(R Z4922 u91 91),Z294,Z294⟩,⟨(R u71 Z1172 71),(R (R (R Z5486 u60 60) u91 91) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6374,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3458,(R (R Z7072 u74 74) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1553,(R Z5688 u48 48),Z1553,Z1553⟩,⟨(R u126 Z2391 126),Z6660,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3691,(R Z7199 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1805,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1805,Z1805⟩,⟨Z2656,(R (R Z6786 u68 68) u80 80),Z2656,Z2656⟩,⟨Z4100,(R Z7458 u80 80),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4562 u48 48),Z7793,(R u65 Z33 65)⟩,⟨Z1051,(R Z5397 u48 48),Z1051,Z1051⟩,⟨(R u7 Z1992 7),(R Z6176 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 (R u63 Z3217 63) 64),Z6923,(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4946,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z5515 u32 32),Z1235,Z1235⟩,⟨Z2210,Z6452,Z2210,Z2210⟩,⟨Z3515,(R Z7094 u74 74),Z3515,Z3515⟩⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5085 u56 56) u84 84) u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1659,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1659,Z1659⟩,⟨Z2481,(R Z6725 u68 68),Z2481,Z2481⟩,⟨Z3754,Z7249,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z843 65),Z5223,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1836,Z1836⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6811 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R (R (R Z4178 u56 56) u84 84) u120 120),Z7522,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4624 u48 48) u109 109),Z88,Z88⟩,⟨Z1105,(R (R Z5433 u32 32) u91 91),Z1105,Z1105⟩,⟨Z2030,(R Z6236 u80 80),Z2030,Z2030⟩,⟨Z3337,Z6986,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),(R Z4975 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1316,(R (R Z5574 u56 56) u120 120),Z1316,Z1316⟩,⟨Z2237,Z6512,Z2237,Z2237⟩,⟨Z3569,(R Z7133 u74 74),Z3569,Z3569⟩⟩,⟨⟨Z623,(R (R Z5121 u32 32) u84 84),Z623,Z623⟩,⟨Z1724,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1724,Z1724⟩,⟨(R u121 Z2547 121),(R (R Z6745 u68 68) u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3806,Z7287,Z3806,Z3806⟩⟩,⟨⟨Z889,(R (R Z5282 u56 56) u120 120),Z889,Z889⟩,⟨Z1879,(R Z5990 u68 68),Z1879,Z1879⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6843 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4278,Z7601,Z4278,Z4278⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4699 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5464 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z6310 u80 80),Z2083,Z2083⟩,⟨Z3390,(R Z7049 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),Z5015,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1433,(R (R (R Z5644 u32 32) u56 56) u120 120),Z1433,Z1433⟩,⟨Z2279,Z6584,Z2279,Z2279⟩,⟨Z3635,(R Z7162 u74 74),Z3635,Z3635⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5155 u60 60) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1759,(R (R Z5794 u60 60) u109 109),Z1759,Z1759⟩,⟨Z2605,(R Z6763 u68 68),Z2605,Z2605⟩,⟨Z3881,(R Z7407 u80 80),Z3881,Z3881⟩⟩,⟨⟨Z938,(R Z5318 u91 91),Z938,Z938⟩,⟨Z1928,Z6036,Z1928,Z1928⟩,⟨(R u121 Z2957 121),(R Z6866 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4340 u91 91) u109 109),Z7733,(R (R Z4340 u91 91) u109 109),(R (R Z4340 u91 91) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4478,Z7763,(R u65 Z21 65)⟩,⟨(R Z994 u52 52),(R (R Z5379 u56 56) u120 120),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1971,(R Z6124 u74 74),Z1971,Z1971⟩,⟨(R u121 Z3058 121),(R Z6895 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z298,Z4928,Z298,Z298⟩,⟨Z1182,(R (R (R (R Z5491 u48 48) u56 56) u91 91) u120 120),Z1182,Z1182⟩,⟨(R Z2185 u74 74),Z6400,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3472,(R (R Z7078 u74 74) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5066 u48 48) u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1582,(R Z5696 u60 60),Z1582,Z1582⟩,⟨Z2401,Z6688,Z2401,Z2401⟩,⟨Z3712,Z7205,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z748 71),Z5196,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1816,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1816,Z1816⟩,⟨(R u116 Z2694 116),(R (R Z6790 u68 68) u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R Z4123 u84 84),(R Z7479 u80 80),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4579 u56 56) u120 120),Z7820,(R u1 Z38 1)⟩,⟨(R Z1073 u117 117),(R Z5406 u60 60),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),Z6192,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z3231 63),(R Z6933 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4950 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1268 121),(R (R Z5519 u32 32) u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z6468,Z2217,Z2217⟩,⟨Z3525,(R Z7102 u74 74),Z3525,Z3525⟩⟩,⟨⟨(R u12 Z564 12),(R (R (R Z5094 u84 84) u91 91) u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1689 65),(R (R Z5740 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2501 u128 128),(R (R (R Z6733 u68 68) u74 74) u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3776,Z7254,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R Z5235 u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1846,(R (R Z5958 u68 68) u74 74),Z1846,Z1846⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6823 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z4221 u109 109),Z7535,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4644 u60 60) u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,(R (R Z5437 u32 32) u91 91),Z1112,Z1112⟩,⟨(R (R Z2055 u48 48) u56 56),Z6252,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3353,Z7024,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4987 u32 32) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R (R Z5584 u56 56) u60 60) u120 120),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2241,Z6524,Z2241,Z2241⟩,⟨Z3575,(R Z7142 u74 74),Z3575,Z3575⟩⟩,⟨⟨Z631,(R Z5128 u84 84),Z631,Z631⟩,⟨Z1741,(R (R Z5772 u48 48) u60 60),Z1741,Z1741⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6750 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3825,(R Z7297 u80 80),Z3825,Z3825⟩⟩,⟨⟨Z907,(R (R Z5290 u60 60) u109 109),Z907,Z907⟩,⟨Z1894,(R Z6000 u68 68),Z1894,Z1894⟩,⟨(R u57 Z2945 57),(R Z6848 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4294,Z7627,Z4294,Z4294⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4716 u60 60) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5471 u60 60) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R Z6324 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3428,(R Z7055 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R Z436 u74 74),(R Z5019 u60 60),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1447,(R Z5661 u60 60),Z1447,Z1447⟩,⟨(R Z2290 u76 76),Z6604,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3649,(R Z7169 u74 74),Z3649,Z3649⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5166 u84 84) u109 109),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1763,(R (R (R Z5799 u48 48) u56 56) u120 120),Z1763,Z1763⟩,⟨(R Z2634 u52 52),(R Z6769 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R Z4063 u91 91),(R Z7413 u80 80),(R Z4063 u91 91),(R Z4063 u91 91)⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5323 u91 91) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6056,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z6874 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4346 u91 91),Z7737,(R Z4346 u91 91),(R Z4346 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4390 u109 109),Z7743,(R u1 Z6 1)⟩,⟨Z971,Z5353,Z971,Z971⟩,⟨Z1954,Z6076,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6884 u74 74),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z270,(R Z4905 u84 84),Z270,Z270⟩,⟨(R u71 Z1158 71),(R (R Z5477 u91 91) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u109 109),(R Z6348 u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3443,(R Z7061 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z465,(R (R Z5029 u48 48) u109 109),Z465,Z465⟩,⟨Z1485,(R Z5676 u117 117),Z1485,Z1485⟩,⟨(R (R Z2316 u46 46) u61 61),Z6632,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3666,(R Z7191 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5172 u48 48) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1787,Z1787⟩,⟨(R u116 Z2643 116),(R Z6776 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z4079,(R Z7444 u80 80),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4519,Z7772,(R u65 Z26 65)⟩,⟨Z1025,(R Z5386 u117 117),Z1025,Z1025⟩,⟨Z1976,(R Z6138 u74 74),Z1976,Z1976⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6903,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4934 u56 56) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R (R (R Z5506 u56 56) u60 60) u91 91) u120 120),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2191,Z6420,Z2191,Z2191⟩,⟨Z3500,(R Z7084 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z552 12),(R Z5076 u84 84),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5710 u48 48),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2432,(R Z6714 u68 68),Z2432,Z2432⟩,⟨Z3719,Z7223,Z3719,Z3719⟩⟩,⟨⟨Z811,(R Z5208 u91 91),Z811,Z811⟩,⟨Z1822,(R (R (R Z5844 u48 48) u56 56) u120 120),Z1822,Z1822⟩,⟨(R (R u116 (R Z2715 u84 84) 116) u120 120),(R Z6798 u68 68),(R (R u116 (R Z2715 u84 84) 116) u120 120),(R (R u116 (R Z2715 u84 84) 116) u120 120)⟩,⟨(R Z4150 u84 84),Z7494,(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4595 u48 48),Z7831,(R u1 Z43 1)⟩,⟨Z1079,(R (R Z5424 u48 48) u91 91),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z6204,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3321,Z6955,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4959 u48 48) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1282 u91 91),Z5542,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2223,Z6492,Z2223,Z2223⟩,⟨Z3546,(R Z7118 u74 74),Z3546,Z3546⟩⟩,⟨⟨Z603,(R (R Z5102 u32 32) u84 84),Z603,Z603⟩,⟨(R u65 Z1700 65),(R Z5754 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R (R Z6738 u68 68) u74 74),Z2507,Z2507⟩,⟨Z3784,Z7266,Z3784,Z3784⟩⟩,⟨⟨Z869,Z5268,Z869,Z869⟩,⟨(R u116 Z1856 116),(R (R Z5970 u68 68) u80 80),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u63 Z2840 63),(R Z6832 u68 68),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨(R Z4254 u91 91),Z7563,(R Z4254 u91 91),(R Z4254 u91 91)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4666 u48 48) u60 60),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1123 u94 94),(R (R Z5447 u48 48) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2071,Z6292,Z2071,Z2071⟩,⟨Z3378,(R Z7040 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z370 71),(R Z4994 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1364,(R (R (R Z5614 u32 32) u56 56) u120 120),Z1364,Z1364⟩,⟨(R u12 Z2257 12),Z6552,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3594,(R Z7148 u74 74),Z3594,Z3594⟩⟩,⟨⟨(R Z651 u109 109),(R Z5138 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1750,(R (R Z5784 u60 60) u117 117),Z1750,Z1750⟩,⟨(R u116 Z2587 116),(R Z6755 u68 68),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3840,Z7355,Z3840,Z3840⟩⟩,⟨⟨(R Z912 u84 84),(R Z5301 u60 60),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1919 u109 109),(R Z6012 u68 68),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2950 121),(R Z6855 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4308 u60 60),Z7688,(R Z4308 u60 60),(R Z4308 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4408 u117 117),Z7749,(R u1 Z14 1)⟩,⟨Z976,(R Z5361 u60 60),Z976,Z976⟩,⟨Z1961,Z6100,Z1961,Z1961⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6888 u74 74),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z289,(R (R Z4917 u84 84) u117 117),Z289,Z289⟩,⟨(R u71 Z1167 71),(R (R Z5482 u91 91) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6360,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3449,(R (R Z7069 u74 74) u80 80),Z3449,Z3449⟩⟩,⟨⟨Z519,Z5042,Z519,Z519⟩,⟨(R Z1497 u94 94),(R (R Z5683 u109 109) u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2386 126),Z6652,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3677,(R Z7195 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5181 u60 60) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1793,(R (R Z5818 u48 48) u109 109),Z1793,Z1793⟩,⟨(R u116 Z2647 116),(R (R Z6783 u68 68) u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨(R Z4091 u109 109),(R Z7449 u80 80),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4548 u60 60),Z7781,(R u65 Z30 65)⟩,⟨Z1046,(R (R Z5393 u109 109) u117 117),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z6160 u74 74),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3205 126),Z6919,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4942,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5512 u32 32),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2204,Z6436,Z2204,Z2204⟩,⟨Z3506,(R Z7090 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z556 12),(R (R Z5080 u84 84) u109 109),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5721 u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6718 u68 68),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3737,Z7238,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z825 1),(R Z5216 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1829,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1829,Z1829⟩,⟨Z2738,(R Z6802 u68 68),Z2738,Z2738⟩,⟨(R (R Z4162 u48 48) u84 84),Z7512,(R (R Z4162 u48 48) u84 84),(R (R Z4162 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4611 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5428 u56 56) u91 91) u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z6220,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z6976,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),(R Z4966 u32 32),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u58 58),(R (R Z5562 u109 109) u117 117),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2233,Z6504,Z2233,Z2233⟩,⟨Z3564,(R Z7129 u74 74),Z3564,Z3564⟩⟩,⟨⟨Z618,(R (R (R Z5112 u56 56) u84 84) u120 120),Z618,Z618⟩,⟨Z1706,(R Z5759 u60 60),Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R (R Z6742 u68 68) u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3801,Z7280,Z3801,Z3801⟩⟩,⟨⟨Z882,(R Z5277 u109 109),Z882,Z882⟩,⟨Z1871,(R Z5980 u68 68),Z1871,Z1871⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6840 u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4268,Z7584,Z4268,Z4268⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4684 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5456 u91 91) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2079 u120 120),(R Z6300 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3385,(R Z7044 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z404 1),(R Z5005 u48 48),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u12 Z1397 12),(R (R (R (R Z5635 u32 32) u48 48) u56 56) u120 120),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2273,Z6572,Z2273,Z2273⟩,⟨Z3620,(R Z7154 u74 74),Z3620,Z3620⟩⟩,⟨⟨Z657,(R (R Z5149 u84 84) u109 109),Z657,Z657⟩,⟨Z1756,(R Z5791 u109 109),Z1756,Z1756⟩,⟨(R u116 Z2598 116),(R Z6759 u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3866,(R Z7400 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R Z916 u84 84),(R (R (R Z5310 u56 56) u60 60) u120 120),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6028 u68 68),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),(R Z6863 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4331 u91 91),Z7701,(R Z4331 u91 91),(R Z4331 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4458 u32 32) u56 56) u120 120),Z7754,(R u1 Z18 1)⟩,⟨Z984,Z5376,Z984,Z984⟩,⟨Z1966,(R Z6114 u74 74),Z1966,Z1966⟩,⟨(R u57 Z3034 57),(R Z6892 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z295,Z4923,Z295,Z295⟩,⟨(R u71 Z1174 71),(R (R Z5488 u48 48) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,Z6376,Z2164,Z2164⟩,⟨Z3469,(R (R Z7073 u74 74) u80 80),Z3469,Z3469⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R (R Z5054 u56 56) u60 60) u120 120),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u63 Z1566 63),(R (R (R Z5690 u48 48) u56 56) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2393 126),Z6664,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3696,Z7202,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5190 u56 56) u60 60) u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1813,(R (R Z5826 u60 60) u109 109),Z1813,Z1813⟩,⟨Z2657,(R (R Z6787 u68 68) u80 80),Z2657,Z2657⟩,⟨Z4104,(R Z7462 u80 80),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4564 u48 48),Z7798,(R u65 Z34 65)⟩,⟨Z1054,(R (R Z5399 u48 48) u117 117),Z1054,Z1054⟩,⟨(R u7 Z1993 7),Z6180,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 (R u63 Z3219 63) 64),Z6926,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4947,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z5516 u32 32),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,Z6456,Z2212,Z2212⟩,⟨Z3519,(R Z7096 u74 74),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z560 12),(R (R Z5086 u60 60) u84 84),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u1 Z1663 1),(R (R Z5730 u60 60) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2482,(R Z6727 u68 68),Z2482,Z2482⟩,⟨Z3756,Z7250,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z845 65),Z5225,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1842 u52 52),(R (R (R Z5866 u56 56) u60 60) u120 120),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z2815 126),(R Z6813 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),Z7523,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4635 u109 109) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R (R Z5434 u32 32) u91 91),Z1106,Z1106⟩,⟨(R Z2052 u48 48),Z6240,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3339,Z6988,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4976 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1336 u94 94),(R Z5577 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2238,Z6514,Z2238,Z2238⟩,⟨Z3570,(R Z7134 u74 74),Z3570,Z3570⟩⟩,⟨⟨Z625,(R (R (R (R Z5124 u32 32) u56 56) u84 84) u120 120),Z625,Z625⟩,⟨Z1726,(R (R Z5766 u60 60) u109 109),Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R (R Z6747 u68 68) u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3808,(R Z7293 u80 80),Z3808,Z3808⟩⟩,⟨⟨Z895,(R (R Z5285 u48 48) u109 109),Z895,Z895⟩,⟨Z1885,(R Z5992 u68 68),Z1885,Z1885⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6844 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4279,Z7614,Z4279,Z4279⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4700 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5465 u91 91) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z6312 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3415,(R Z7050 u74 74),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z428 65),Z5016,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R (R Z5647 u32 32) u56 56) u117 117) u120 120),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2280,Z6588,Z2280,Z2280⟩,⟨Z3642,(R Z7163 u74 74),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R Z5157 u84 84) u109 109),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1760,(R Z5796 u48 48),Z1760,Z1760⟩,⟨Z2611,(R (R Z6764 u68 68) u80 80),Z2611,Z2611⟩,⟨(R Z4052 u84 84),(R Z7408 u80 80),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z940,(R (R Z5319 u91 91) u109 109),Z940,Z940⟩,⟨Z1931,(R Z6044 u80 80),Z1931,Z1931⟩,⟨(R u121 Z2958 121),(R Z6868 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4342 u48 48) u91 91),Z7734,(R (R Z4342 u48 48) u91 91),(R (R Z4342 u48 48) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4486 u48 48),Z7765,(R u65 Z22 65)⟩,⟨(R Z995 u52 52),(R Z5380 u60 60),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1972,(R Z6128 u74 74),Z1972,Z1972⟩,⟨(R u116 Z3105 116),(R Z6896 u74 74),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4929 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1194,(R (R (R Z5496 u56 56) u91 91) u120 120),Z1194,Z1194⟩,⟨(R Z2186 u74 74),Z6404,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3488,(R (R Z7079 u74 74) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u12 Z548 12),(R Z5068 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1600 u91 91),(R (R Z5699 u56 56) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u63 Z2413 63),Z6692,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3713,Z7211,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z749 71),Z5198,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1817,(R (R (R Z5833 u60 60) u109 109) u117 117),Z1817,Z1817⟩,⟨(R u116 Z2695 116),(R Z6793 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨(R Z4126 u84 84),(R Z7483 u80 80),(R Z4126 u84 84),(R Z4126 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4580 u56 56) u120 120),Z7822,(R u1 Z39 1)⟩,⟨(R Z1074 u117 117),(R (R Z5409 u56 56) u120 120),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2007 71),Z6194,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3317,(R Z6936 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4953 u32 32) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),(R Z5524 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z6472,Z2219,Z2219⟩,⟨Z3527,(R Z7103 u74 74),Z3527,Z3527⟩⟩,⟨⟨(R u12 Z565 12),(R (R (R Z5095 u48 48) u84 84) u91 91),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u65 Z1692 65),(R Z5741 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6734 u68 68) u74 74),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3778,Z7256,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5239 u32 32) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1847 116),(R (R Z5960 u68 68) u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2825,(R Z6826 u68 68),Z2825,Z2825⟩,⟨(R Z4226 u48 48),Z7538,(R Z4226 u48 48),(R Z4226 u48 48)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4654 u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z5438 u32 32) u91 91),Z1114,Z1114⟩,⟨(R (R Z2056 u48 48) u56 56),Z6260,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3372,Z7033,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4988 u32 32) u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1346,(R (R Z5590 u32 32) u109 109),Z1346,Z1346⟩,⟨Z2242,Z6532,Z2242,Z2242⟩,⟨Z3579,(R Z7144 u74 74),Z3579,Z3579⟩⟩,⟨⟨Z646,(R (R Z5130 u84 84) u109 109),Z646,Z646⟩,⟨Z1743,(R (R Z5776 u56 56) u120 120),Z1743,Z1743⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6751 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3830,(R Z7298 u80 80),Z3830,Z3830⟩⟩,⟨⟨Z908,(R Z5292 u48 48),Z908,Z908⟩,⟨Z1895,(R Z6002 u68 68),Z1895,Z1895⟩,⟨(R u57 Z2946 57),(R Z6849 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4296,Z7629,Z4296,Z4296⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4722 u56 56) u60 60) u120 120),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5473 u91 91) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z6328 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3433,(R Z7056 u74 74),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z452 12),(R Z5022 u48 48),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1461,(R Z5665 u48 48),Z1461,Z1461⟩,⟨(R Z2292 u76 76),Z6612,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3651,Z7175,Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),(R (R Z5167 u84 84) u109 109),(R (R (R Z704 u74 74) u80 80) u94 94),(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1764,(R (R Z5800 u48 48) u60 60),Z1764,Z1764⟩,⟨(R Z2635 u52 52),(R Z6770 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R Z4064 u91 91),(R Z7419 u80 80),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5324 u56 56) u91 91) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6058,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z6875 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z4360 u56 56) u91 91) u120 120),Z7738,(R (R (R Z4360 u56 56) u91 91) u120 120),(R (R (R Z4360 u56 56) u91 91) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4392 u109 109),Z7744,(R u1 Z7 1)⟩,⟨Z972,(R Z5355 u109 109),Z972,Z972⟩,⟨Z1955,Z6080,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6885 u74 74),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z284,(R Z4911 u84 84),Z284,Z284⟩,⟨(R u71 Z1161 71),(R (R (R Z5478 u56 56) u91 91) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6352,Z2136,Z2136⟩,⟨Z3445,(R Z7064 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z493,(R (R Z5032 u109 109) u117 117),Z493,Z493⟩,⟨Z1487,(R (R Z5677 u56 56) u120 120),Z1487,Z1487⟩,⟨(R (R Z2318 u46 46) u61 61),Z6636,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3670,(R Z7192 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5173 u48 48) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R (R Z5812 u60 60) u117 117),Z1788,Z1788⟩,⟨(R u116 Z2644 116),(R (R Z6779 u68 68) u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4083,(R Z7445 u80 80),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4539 u117 117),Z7775,(R u65 Z27 65)⟩,⟨Z1032,(R (R Z5387 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1977,(R Z6144 u74 74),Z1977,Z1977⟩,⟨(R u126 Z3197 126),Z6905,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4935 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,(R Z5509 u32 32),Z1210,Z1210⟩,⟨Z2194,Z6424,Z2194,Z2194⟩,⟨Z3501,(R Z7085 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z553 12),(R Z5077 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5714 u56 56) u120 120),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2434,(R Z6715 u68 68),Z2434,Z2434⟩,⟨Z3721,Z7227,Z3721,Z3721⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5209 u32 32) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,(R (R (R (R Z5847 u48 48) u56 56) u117 117) u120 120),Z1823,Z1823⟩,⟨(R (R u116 (R Z2717 u84 84) 116) u120 120),(R Z6799 u68 68),(R (R u116 (R Z2717 u84 84) 116) u120 120),(R (R u116 (R Z2717 u84 84) 116) u120 120)⟩,⟨(R Z4152 u84 84),Z7497,(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4596 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z5425 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6208,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3322,Z6967,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z332 71),(R Z4960 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,(R Z5551 u109 109),Z1288,Z1288⟩,⟨Z2224,Z6494,Z2224,Z2224⟩,⟨Z3547,(R Z7124 u74 74),Z3547,Z3547⟩⟩,⟨⟨Z606,(R (R Z5107 u84 84) u109 109),Z606,Z606⟩,⟨(R u65 Z1701 65),Z5756,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),(R (R Z6739 u68 68) u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3786,Z7267,Z3786,Z3786⟩⟩,⟨⟨Z875,(R Z5269 u109 109),Z875,Z875⟩,⟨(R u116 Z1858 116),(R (R Z5972 u68 68) u80 80),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u63 Z2842 63),(R Z6835 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4256 u91 91),Z7572,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4667 u48 48) u60 60),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1124 u94 94),(R (R Z5450 u91 91) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2074,(R Z6294 u80 80),Z2074,Z2074⟩,⟨Z3380,(R Z7041 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z387,(R Z4998 u117 117),Z387,Z387⟩,⟨Z1365,(R (R Z5618 u32 32) u48 48),Z1365,Z1365⟩,⟨Z2269,Z6554,Z2269,Z2269⟩,⟨Z3609,(R Z7151 u74 74),Z3609,Z3609⟩⟩,⟨⟨Z652,(R (R Z5140 u84 84) u109 109),Z652,Z652⟩,⟨Z1752,(R (R (R Z5786 u56 56) u60 60) u120 120),Z1752,Z1752⟩,⟨(R u116 Z2589 116),(R Z6756 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3841,Z7357,Z3841,Z3841⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5304 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1920 u117 117),(R Z6016 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),(R Z6856 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4316 u91 91),Z7690,(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4411 u56 56) u120 120),Z7750,(R u1 Z15 1)⟩,⟨Z978,(R Z5365 u109 109),Z978,Z978⟩,⟨Z1962,(R Z6104 u74 74),Z1962,Z1962⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6889 u74 74),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z291,(R (R (R Z4918 u56 56) u84 84) u120 120),Z291,Z291⟩,⟨(R u71 Z1169 71),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u58 58),Z6362,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3454,(R (R Z7070 u74 74) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z532,(R (R Z5044 u56 56) u120 120),Z532,Z532⟩,⟨(R Z1498 u94 94),(R (R (R Z5684 u56 56) u109 109) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2388 126),Z6656,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3689,(R Z7197 u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5183 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1796,(R (R (R Z5819 u48 48) u109 109) u117 117),Z1796,Z1796⟩,⟨(R u116 Z2649 116),(R (R Z6784 u68 68) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4094 u48 48),(R Z7450 u80 80),(R Z4094 u48 48),(R Z4094 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4554,Z7787,(R u65 Z31 65)⟩,⟨Z1047,(R (R (R Z5394 u56 56) u109 109) u120 120),Z1047,Z1047⟩,⟨(R u7 Z1987 7),(R Z6168 u74 74),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3207 126),Z6920,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4943,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5513 u32 32) u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2207,Z6440,Z2207,Z2207⟩,⟨Z3509,(R Z7091 u74 74),Z3509,Z3509⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5081 u48 48) u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5723 u60 60),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2452 u127 127),(R Z6719 u68 68),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3738,Z7244,Z3738,Z3738⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1831,(R (R Z5858 u60 60) u117 117),Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6807 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4163 u48 48) u84 84),Z7515,(R (R Z4163 u48 48) u84 84),(R (R Z4163 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4614 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5431 u32 32) u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z6224,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,Z6977,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z336 7),Z4967,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5563 u56 56) u109 109) u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2234,Z6506,Z2234,Z2234⟩,⟨Z3566,(R Z7130 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z620,(R (R Z5113 u60 60) u84 84),Z620,Z620⟩,⟨Z1712,(R (R Z5761 u48 48) u109 109),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R (R Z6743 u68 68) u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3803,Z7283,Z3803,Z3803⟩⟩,⟨⟨Z885,(R Z5278 u48 48),Z885,Z885⟩,⟨Z1873,(R Z5984 u68 68),Z1873,Z1873⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6841 u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z4275,Z7588,Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4686 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1129,Z1129⟩,⟨(R Z2081 u120 120),(R Z6304 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3386,(R Z7046 u74 74),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z405 1),Z5012,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u12 Z1402 12),(R Z5638 u32 32),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2274,Z6576,Z2274,Z2274⟩,⟨Z3632,(R Z7155 u74 74),Z3632,Z3632⟩⟩,⟨⟨Z663,(R Z5151 u84 84),Z663,Z663⟩,⟨Z1757,(R (R Z5792 u109 109) u117 117),Z1757,Z1757⟩,⟨(R u116 Z2599 116),(R Z6760 u68 68),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3868,(R Z7401 u80 80),Z3868,Z3868⟩⟩,⟨⟨Z917,(R Z5313 u91 91),Z917,Z917⟩,⟨Z1924,(R Z6030 u74 74),Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z6864 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4332 u91 91),Z7704,(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4459 u32 32) u56 56) u120 120),Z7756,(R u65 Z19 65)⟩,⟨Z987,Z5377,Z987,Z987⟩,⟨Z1968,(R Z6118 u74 74),Z1968,Z1968⟩,⟨(R u121 Z3046 121),(R Z6893 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z296,Z4925,Z296,Z296⟩,⟨(R u71 Z1175 71),(R (R Z5489 u48 48) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,Z6380,Z2173,Z2173⟩,⟨Z3470,(R (R Z7075 u74 74) u80 80),Z3470,Z3470⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z5059 u84 84),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R Z1574 u32 32),(R (R Z5691 u48 48) u60 60),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2394 126),Z6672,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3707,Z7203,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z745 71),(R Z5193 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R (R Z5828 u109 109) u117 117),Z1814,Z1814⟩,⟨Z2658,(R (R Z6788 u68 68) u80 80),Z2658,Z2658⟩,⟨(R Z4105 u117 117),(R Z7464 u80 80),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨Z35,Z4570,Z7799,Z35⟩,⟨Z1070,(R (R (R Z5400 u48 48) u56 56) u120 120),Z1070,Z1070⟩,⟨(R u7 Z1995 7),Z6184,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z6928,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4948 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R (R Z5517 u32 32) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2213,Z6460,Z2213,Z2213⟩,⟨Z3521,(R Z7097 u74 74),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5088 u84 84) u91 91),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1666 1),(R Z5733 u48 48),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,(R (R Z6731 u68 68) u74 74),Z2485,Z2485⟩,⟨Z3763,Z7252,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z847 65),(R Z5227 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1843 u52 52),(R (R (R (R Z5869 u56 56) u60 60) u117 117) u120 120),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 Z2816 126),(R Z6814 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R (R Z4180 u56 56) u84 84) u120 120),Z7524,(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4636 u109 109) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R (R (R Z5435 u32 32) u91 91) u109 109),Z1108,Z1108⟩,⟨(R Z2053 u56 56),Z6244,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3351,Z6992,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R Z4979 u32 32),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5578 u56 56) u120 120),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2239,Z6516,Z2239,Z2239⟩,⟨Z3572,(R Z7136 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z626,(R (R (R Z5125 u32 32) u60 60) u84 84),Z626,Z626⟩,⟨Z1729,(R Z5769 u48 48),Z1729,Z1729⟩,⟨(R Z2556 u117 117),(R Z6748 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3823,(R Z7294 u80 80),Z3823,Z3823⟩⟩,⟨⟨Z897,(R Z5287 u109 109),Z897,Z897⟩,⟨Z1888,(R Z5996 u68 68),Z1888,Z1888⟩,⟨(R u57 Z2939 57),(R Z6845 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4280,Z7619,Z4280,Z4280⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5469 u91 91) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z6316 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3425,(R (R Z7053 u74 74) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),(R Z5017 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R (R Z5650 u32 32) u56 56) u60 60) u120 120),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2282,Z6592,Z2282,Z2282⟩,⟨Z3644,(R Z7166 u74 74),Z3644,Z3644⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R (R Z5158 u48 48) u84 84),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1761,(R Z5797 u48 48),Z1761,Z1761⟩,⟨Z2613,(R Z6765 u68 68),Z2613,Z2613⟩,⟨Z4055,(R Z7410 u80 80),Z4055,Z4055⟩⟩,⟨⟨Z942,(R Z5321 u91 91),Z942,Z942⟩,⟨Z1937,Z6048,Z1937,Z1937⟩,⟨(R u121 Z2959 121),(R Z6870 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4343 u48 48) u91 91),Z7735,(R (R Z4343 u48 48) u91 91),(R (R Z4343 u48 48) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4502 u56 56) u120 120),Z7767,(R u65 Z23 65)⟩,⟨(R Z996 u52 52),(R Z5382 u109 109),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1973,(R Z6130 u74 74),Z1973,Z1973⟩,⟨(R u116 Z3106 116),(R Z6897 u74 74),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4931,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u32 32),(R (R (R Z5500 u56 56) u91 91) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2187 u74 74),Z6408,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3491,(R (R Z7081 u74 74) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5069 u84 84) u117 117),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u63 Z2415 63),Z6700,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3715,Z7212,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z751 71),(R Z5201 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R (R (R (R Z5835 u56 56) u60 60) u109 109) u120 120),Z1818,Z1818⟩,⟨(R u116 Z2700 116),(R Z6794 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨(R Z4128 u84 84),Z7490,(R Z4128 u84 84),(R Z4128 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4591 u109 109),Z7823,(R u1 Z40 1)⟩,⟨(R Z1075 u117 117),(R (R (R Z5412 u56 56) u117 117) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2010 71),Z6196,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3318,(R Z6937 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),(R Z4956 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),(R (R Z5529 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z6476,Z2220,Z2220⟩,⟨Z3530,(R Z7104 u74 74),Z3530,Z3530⟩⟩,⟨⟨(R u12 Z566 12),(R (R (R Z5098 u84 84) u91 91) u117 117),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u65 Z1694 65),(R (R Z5744 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z6735 u68 68) u74 74),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3780,Z7261,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5244 u32 32) u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1849,(R Z5962 u68 68),Z1849,Z1849⟩,⟨(R u63 Z2836 63),(R Z6828 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4239 u117 117),Z7542,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4662 u48 48) u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R (R Z5439 u32 32) u91 91) u117 117),Z1115,Z1115⟩,⟨Z2058,Z6268,Z2058,Z2058⟩,⟨Z3373,(R Z7037 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z344 7),Z4991,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1349,(R Z5592 u32 32),Z1349,Z1349⟩,⟨Z2244,Z6538,Z2244,Z2244⟩,⟨Z3589,(R Z7145 u74 74),Z3589,Z3589⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5131 u48 48) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1744,(R Z5777 u60 60),Z1744,Z1744⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6752 u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3833,(R Z7303 u80 80),Z3833,Z3833⟩⟩,⟨⟨Z909,(R (R Z5294 u48 48) u117 117),Z909,Z909⟩,⟨Z1897,(R Z6004 u68 68),Z1897,Z1897⟩,⟨(R u57 Z2947 57),(R Z6851 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4302 u56 56) u120 120),Z7637,(R (R Z4302 u56 56) u120 120),(R (R Z4302 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4723 u56 56) u60 60) u120 120),Z267,Z267⟩,⟨(R u7 Z1146 7),(R (R Z5474 u48 48) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z6332 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3437,(R Z7057 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z453 12),Z5023,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5669 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2293 u76 76),Z6616,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3653,Z7179,Z3653,Z3653⟩⟩,⟨⟨Z705,(R (R (R Z5168 u84 84) u109 109) u117 117),Z705,Z705⟩,⟨Z1765,(R (R Z5804 u56 56) u120 120),Z1765,Z1765⟩,⟨(R Z2637 u52 52),(R Z6772 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z4068,(R Z7422 u80 80),Z4068,Z4068⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5331,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1951,Z6060,Z1951,Z1951⟩,⟨(R u121 Z2963 121),(R Z6877 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4364 u60 60) u91 91),Z7740,(R (R Z4364 u60 60) u91 91),(R (R Z4364 u60 60) u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32625 ok32625)
