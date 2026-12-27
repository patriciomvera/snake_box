import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s36001 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3547567) (lf 1071957878195994672) (lf 155659)) (node (lf 125905692565667) (lf 1026943867054456839) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 1035937872303685684) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 16443621486) (lf 1892455) (lf 1892455))) (node (node (lf 253963) (lf 3424627) (lf 253963) (lf 253963)) (node (lf 8707709976289488486564) (lf 9371783744745506291740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 12482953274) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 12349292570) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777031044682629126) (lf 123151745089547) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16577454231) (lf 123151745187880) (lf 16577454231) (lf 16577454231)) (node (lf 53332287348821) (lf 8412724213885960978504) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956185305) (lf 15973417070) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4228112411) (lf 105562176667712) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 8264979109117012951084) (lf 35738356162593) (lf 35738356162593)) (node (lf 139653010940062) (lf 126450683035734) (lf 139653010940062) (lf 139653010940062)) (node (lf 3244301) (lf 8191246162823429537812) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3490125) (lf 1044946171204288580) (lf 1597603)) (node (lf 1035923583015338118) (lf 1117019160485757030) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127557846040777) (lf 1144030862041055284) (lf 127557846040777) (lf 127557846040777)) (node (lf 131407143526599) (lf 134705744511044) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 918820091930968092) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 918839883140268096) (lf 123709085573325) (lf 123709085573325)) (node (lf 974931) (lf 118757993938976) (lf 974931) (lf 974931))) (node (node (lf 118759605141654) (lf 94564040146955) (lf 118759605141654) (lf 118759605141654)) (node (lf 11585104751532957909018) (lf 13422362664) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16711885013) (lf 9150539935839179931724) (lf 16711885013) (lf 16711885013)) (node (lf 2105589) (lf 127556637229126) (lf 2105589) (lf 2105589))) (node (node (lf 53330676293663) (lf 1026930675263766600) (lf 53330676293663) (lf 53330676293663)) (node (lf 7121298999747529801888) (lf 918828887755554860) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025212121) (lf 16643981398) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293463) (lf 7674611231267590848538) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 954848888546983964) (lf 12550774955) (lf 12550774955)) (node (lf 59928820162629) (lf 1117015860944044084) (lf 59928820162629) (lf 59928820162629)) (node (lf 57731139051561) (lf 118756651761676) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1543675923) (lf 774704900767711243) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 1116978477548617756) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839151171) (lf 9150593972437638709312) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 12349390886) (lf 1859795) (lf 1859795))) (node (node (lf 837756402512576650) (lf 5771788299) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12685107357) (lf 123151745466408) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 9371954907919625748556) (lf 6241869901) (lf 6241869901)) (node (lf 14093884496544365527102) (lf 828747003226963980) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15100813469) (lf 13690830859) (lf 15100813469) (lf 15100813469)) (node (lf 55530505150531) (lf 1144008871808516140) (lf 55530505150531) (lf 55530505150531)) (node (lf 9445746397715736690848) (lf 9150612004428334268512) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3309863) (lf 8191246169420499304480) (lf 3309863) (lf 3309863)))) (node (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532859376786292772) (lf 837755296490618908) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062970472097464460) (lf 8412616119798322495546) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040681643) (lf 87970996813846) (lf 16040681643) (lf 16040681643))) (node (node (lf 46732801187861) (lf 10469212171) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 9372062967922403770396) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510599237781) (lf 8265096218100487585864) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523800679) (lf 12349472816) (lf 8523800679) (lf 8523800679))) (node (node (lf 103914654638229) (lf 954865384644313146) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691405471) (lf 16643981352) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690034775) (lf 14227816532) (lf 53332690034775) (lf 53332690034775)) (node (lf 1157564758855778496) (lf 936849886958714892) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15235063971) (lf 123151745466379) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 918836583665713204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 16442900502) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 8560289139485441769508) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 111063023042628) (lf 1138821)) (node (lf 1026915284114751620) (lf 1117015861950873696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 954875276826345524) (lf 57730333810761) (lf 57730333810761)) (node (lf 56631493189671) (lf 1103486372243030036) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187979) (lf 3408249) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488437388) (lf 8265006121918684200988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 123157785346106) (lf 16040714439) (lf 16040714439)) (node (lf 1648378493358686254) (lf 114359544709146) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12416376981) (lf 1105960) (lf 12416376981) (lf 12416376981)) (node (lf 1107986675349635222) (lf 864793387331960872) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769431) (lf 8486529204579442917448) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360920) (lf 114361960628286) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6375858207) (lf 1026926274868150279) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 8412580083304722071596) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 1026943867054456918) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 8191102048734865047574) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 1071978764487606340) (lf 2483134469)) (node (lf 57727649128485) (lf 16644104312) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175202411205714526218) (lf 126450683002932) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9076870068535266394278) (lf 81373255860236) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 9150503880653881835548) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 8412670166292385923136) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007667) (lf 93469494558756) (lf 1007667) (lf 1007667))) (node (node (lf 50031738724379) (lf 11543085063) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399583387) (lf 112156226453544) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 13690912844) (lf 16711885001) (lf 16711885001)) (node (lf 2007277) (lf 118761215164496) (lf 2007277) (lf 2007277))) (node (node (lf 53330676293649) (lf 13422362635) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933327044768) (lf 9150503889449974857772) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345490641) (lf 1035951066443415642) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244315) (lf 7453340374375221149722) (lf 3244315) (lf 3244315)))) (node (node (node (lf 106507) (lf 3539291) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 1026906483658653724) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344237589254090412032012) (lf 1144039658134208564) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915977) (lf 87970862596116) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5570224147) (lf 900805692213133323) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912544912) (lf 1116978477548650524) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 136352327729216) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 111061815083046) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 125353654517812) (lf 15944730714125) (lf 15944730714125)) (node (lf 864795044787617948) (lf 136347495612456) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510321693) (lf 126457528238156) (lf 6510321693) (lf 6510321693)) (node (lf 140204310388927) (lf 8781343810401557757964) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12953329809) (lf 116554273030155) (lf 12953329809) (lf 12953329809)) (node (lf 55531042054213) (lf 1144008871808548908) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913024067) (lf 139653010145376) (lf 6913024067) (lf 6913024067)) (node (lf 3309867) (lf 828755800930730020) (lf 3309867) (lf 3309867)))) (node (node (node (lf 112710479126669) (lf 3506533) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 85767678754844) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 7822338323837052616762) (lf 5436465223) (lf 5436465223)) (node (lf 130857723052202) (lf 12349259798) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10537312403) (lf 94567328481320) (lf 10537312403) (lf 10537312403)) (node (lf 1387172460461588500) (lf 954857684640038952) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1098999269653364884) (lf 9150539933640156676168) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 111062486171696) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 102260621656075) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 918828887084269612) (lf 17114341567) (lf 17114341567)) (node (lf 53332690001999) (lf 123159530176596) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227907) (lf 8191210129628363997196) (lf 3227907) (lf 3227907))) (node (node (lf 12013887651) (lf 1138774) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 12482723892) (lf 127007486173379) (lf 127007486173379)) (node (lf 59930162274341) (lf 16443031590) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 1044936279760633894) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 936859785516154954) (lf 1138823)) (node (lf 1368103) (lf 15301640203) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 13690830900) (lf 119311039013063) (lf 119311039013063)) (node (lf 108203214782563847118798886) (lf 134702523777060) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695889) (lf 3506553) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 7822320292945868685340) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412365) (lf 136351925076026) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911023) (lf 93469226123296) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139159) (lf 136348770959400) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 12482723880) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865737) (lf 9150620998433449492552) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445854496202495295672) (lf 13959299140) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10671579287) (lf 12885426187) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389089) (lf 7527172396562072010796) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018337) (lf 1144037459110920278) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326223) (lf 7453205266386399789082) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 8560262136579375169606) (lf 10000375941)) (node (lf 1400875) (lf 17046683659) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 123151745499188) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66527500755045) (lf 91268860657676) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 8412670146501176623132) (lf 16040583343) (lf 16040583343)) (node (lf 941365585509941392) (lf 1035933474257289280) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 111830139851395718072385586) (lf 11006410788) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 102263641554996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 1117004865827602472) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608357357961290) (lf 1026932871938129996) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1941693) (lf 122060286967896) (lf 1941693) (lf 1941693))) (node (node (lf 10805829789) (lf 1144024264971190283) (lf 10805829789) (lf 10805829789)) (node (lf 5033746499) (lf 8412670155297269645356) (lf 5033746499) (lf 5033746499)) (node (lf 141302345441489) (lf 1144039658134208602) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 8191264180520473935898) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155211) (lf 3342687) (lf 1155211) (lf 1155211)) (node (lf 59926672416811) (lf 6862963500321660567580) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323595) (lf 1144050653250650164) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108541542600) (lf 104463537258516) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10403111059) (lf 954848888546885643) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 9150593952646429409308) (lf 3959857203) (lf 3959857203)) (node (lf 51133264076821) (lf 918844281186779208) (lf 51133264076821) (lf 51133264076821)) (node (lf 958517) (lf 127554489745446) (lf 958517) (lf 958517))) (node (node (lf 10478164980977407000588) (lf 1105972) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956091) (lf 737320) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 1008922871206690900) (lf 15101305045) (lf 15101305045)) (node (lf 1153061708849987774) (lf 7305676342096147333132) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8265006124671624773776) (lf 1035944471588290644) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1630279) (lf 125355869110316) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 136354743648356) (lf 1876195) (lf 1876195)) (node (lf 3522861) (lf 8191147092427720228900) (lf 3522861) (lf 3522861)))) (node (node (node (lf 112711552835717) (lf 3457383) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460059277) (lf 10469408796) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 9371864826031473524794) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 114359276273686) (lf 7315693645) (lf 7315693645))) (node (node (lf 14295474325) (lf 105557411561483) (lf 14295474325) (lf 14295474325)) (node (lf 12819308711) (lf 1026915279751708712) (lf 12819308711) (lf 12819308711)) (node (lf 48934106488855) (lf 13422477384) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023655) (lf 12752191550) (lf 2023655) (lf 2023655))) (node (node (lf 8117414157133615939724) (lf 1035930178205564986) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 1008900880973856812) (lf 12819325087) (lf 12819325087)) (node (lf 69825364451415) (lf 9150611997831264501844) (lf 69825364451415) (lf 69825364451415)) (node (lf 3318163) (lf 8191327223218675843084) (lf 3318163) (lf 3318163))) (node (node (lf 29139809902627) (lf 123151745499147) (lf 29139809902627) (lf 29139809902627)) (node (lf 1035941177416278150) (lf 1026926274868150324) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 107598678076771388835266596) (lf 16443228222) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244351) (lf 936849888971980842) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1335435) (lf 3260747) (lf 1044953873154637912) (lf 1335435)) (node (lf 11745419427) (lf 1144039658738401380) (lf 11745419427) (lf 11745419427)) (node (lf 1044953874766045382) (lf 1008922871206674484) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407277777095) (lf 101166881873968) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 109961632350236) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 8265042170506912530496) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203773452463) (lf 10737975328) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14564139169) (lf 918828887084204043) (lf 14564139169) (lf 14564139169)) (node (lf 34638576115739) (lf 1026926274868150312) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930389) (lf 954875277229064268) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007725) (lf 111063962566726) (lf 1007725) (lf 1007725))) (node (node (lf 14966841503) (lf 918844284206678088) (lf 14966841503) (lf 14966841503)) (node (lf 106115557105825) (lf 8265042159511796252716) (lf 106115557105825) (lf 106115557105825)) (node (lf 12986944728738600517664) (lf 1144039658134208598) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162391) (lf 828755800259641370) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3408215) (lf 8781650092559614853200) (lf 1105927)) (node (lf 102816082665643) (lf 85765396955164) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 139646433181748) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500754985) (lf 9395798028) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14026940557) (lf 1105931) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605737) (lf 1008892084881113116) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 12885639232) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 118758262374436) (lf 2007219) (lf 2007219))) (node (node (lf 6862900449933387776138) (lf 112155286732811) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 846779546229620890) (lf 1026937269984591912) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584825607806998102042) (lf 8412724216084984234060) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 69826438225983) (lf 6272568601973985820684) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15100813471) (lf 112156226453515) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 1026915279752052780) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397716005191888) (lf 17046683738) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211553) (lf 828755800662294560) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 8264916049926136627228) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472298815690) (lf 7822320309438543102010) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040960227) (lf 118757188632596) (lf 16040960227) (lf 16040960227))) (node (node (lf 1220629) (lf 1008892084880637963) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 9371972895929856196636) (lf 1466531) (lf 1466531)) (node (lf 102762974726246480931749908) (lf 112163608428616) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 11409063978) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 139647037456436) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893935505438) (lf 15301640232) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832803997) (lf 1117009263874195540) (lf 14832803997) (lf 14832803997)) (node (lf 17249067201) (lf 828759097855049740) (lf 17249067201) (lf 17249067201))) (node (node (lf 3422871587) (lf 1144030862645379156) (lf 3422871587) (lf 3422871587)) (node (lf 56630687948871) (lf 136350985551916) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007363) (lf 9372063008604333998182) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 1044936279626416164) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7527046280383705464964) (lf 3309935) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 837755298638151708) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 116560715481146) (lf 14027448523) (lf 14027448523)) (node (lf 1941733) (lf 87971265249306) (lf 1941733) (lf 1941733))) (node (node (lf 1237015) (lf 9060401192) (lf 1237015) (lf 1237015)) (node (lf 16577405079) (lf 105557411659816) (lf 16577405079) (lf 16577405079)) (node (lf 103367511432038939215151126) (lf 1026930672914874440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264583256) (lf 13960151120) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214846487) (lf 12483387450) (lf 2214846487) (lf 2214846487)) (node (lf 17114325167) (lf 7379535393577343860780) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862863) (lf 136353669906516) (lf 140202833862863) (lf 140202833862863)) (node (lf 3514795) (lf 8191120062033862934548) (lf 3514795) (lf 3514795))) (node (node (lf 29139809902597) (lf 1138778) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166964805) (lf 109956934729780) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099008067021611234) (lf 16443375696) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3408193) (lf 909828291610361904) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286731) (lf 3178821) (lf 104465953226814) (lf 286731)) (node (lf 125905692565637) (lf 1026943867054456843) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 13422362676) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273482311) (lf 792710508485935116) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 385035) (lf 3506547) (lf 385035) (lf 385035)) (node (lf 8707655931444491223180) (lf 7527136358968959959068) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1026922976333479994) (lf 14966972619) (lf 14966972619)) (node (lf 15906480301) (lf 10335322138) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237139) (lf 125353654517800) (lf 1237139) (lf 1237139)) (node (lf 855785096216887446) (lf 426024) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 48934106603593) (lf 123158724870216) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956185273) (lf 12751241278) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375596059) (lf 105558888153099) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 102266124582956) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621381278) (lf 737366) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260685) (lf 8560181044298291658772) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 972891874627551300) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 1117019160754192486) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 6040502324) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 1103509465611436106) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 3506557) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 8265060165114212745244) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 8265060184905422045248) (lf 123709085573321) (lf 123709085573321)) (node (lf 974899) (lf 122056528871456) (lf 974899) (lf 974899))) (node (node (lf 118759605141652) (lf 1008900880973791243) (lf 118759605141652) (lf 118759605141652)) (node (lf 11585104751532957843482) (lf 1117002666804314152) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136904298930377) (lf 9371900864724097204300) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 130855172161606) (lf 2105581) (lf 2105581))) (node (node (lf 35736342732817) (lf 1035937874518523976) (lf 35736342732817) (lf 35736342732817)) (node (lf 9445602264933595545776) (lf 918828888023990316) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025212113) (lf 17046683734) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 7453277323980437848090) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 85767678656540) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1144037459110920244) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 122055186694156) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1812111379) (lf 85770967089180) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 1026906483659063324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 8486529200181396406336) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 104464745218086) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 9060433972) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 125351037157416) (lf 12953559213) (lf 12953559213)) (node (lf 6241869853) (lf 125358016593996) (lf 6241869853) (lf 6241869853)) (node (lf 141304358953199) (lf 7010456379322219577356) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 106113677893777) (lf 13691347020) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021443) (lf 1008900880974168108) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746396616225063072) (lf 9371972933313251541088) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3408169) (lf 8560181050895361425440) (lf 3408169) (lf 3408169)))) (node (node (node (lf 86321394720901) (lf 3391845) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532857727317475340) (lf 864776894657495068) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1062970472298815628) (lf 8486403096093294919738) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15235375275) (lf 90170020102166) (lf 15235375275) (lf 15235375275))) (node (node (lf 46732801122309) (lf 10470121500) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387172460461703204) (lf 94561490010152) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098999269854716114) (lf 8412670170690432434248) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8523800663) (lf 104465416306736) (lf 8523800663) (lf 8523800663))) (node (node (lf 103914654638221) (lf 954865381221548043) (lf 103914654638221) (lf 103914654638221)) (node (lf 140200686117051) (lf 17046683688) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034767) (lf 1144030862041104468) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162371) (lf 999900281742016524) (lf 3162371) (lf 3162371))) (node (node (lf 11476983971) (lf 125351037157387) (lf 11476983971) (lf 11476983971)) (node (lf 113812943986883) (lf 954865381221548084) (lf 113812943986883) (lf 113812943986883)) (node (lf 59930162520101) (lf 16442933274) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522869) (lf 828759099599880230) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 114361557975108) (lf 1204357)) (node (lf 125355399856260) (lf 1144037459110920203) (lf 125355399856260) (lf 125355399856260)) (node (lf 99135754527527676485877828) (lf 112155958018100) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 65428391780423) (lf 1103509462390210586) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1187975) (lf 3424633) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 8412580074508629049372) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 125356808634426) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538181550126) (lf 118757591285786) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14563860629) (lf 327691) (lf 14563860629) (lf 14563860629)) (node (lf 1107989974287171734) (lf 954865381221548072) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526426882121) (lf 125357748158536) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445854497302812360888) (lf 122058542137406) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805829787) (lf 1026926277485690944) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 105564659515436) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690051161) (lf 1035951066443415638) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244303) (lf 999900282413105174) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 1071984262045827140) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 16643981323) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893214411) (lf 704564) (lf 13893214411) (lf 13893214411)) (node (lf 9076843046387410583718) (lf 82472767504396) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473613) (lf 3408255) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 9371864809538799108124) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 116561118134336) (lf 123709085524113) (lf 123709085524113)) (node (lf 811091) (lf 96768029491236) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 11543830572) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 1008918473160097832) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454554312) (lf 1117004865827684428) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2007261) (lf 122059750096976) (lf 2007261) (lf 2007261))) (node (node (lf 10625612834976808796176) (lf 13422911560) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602263833815416992) (lf 9371864818334892130348) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025113761) (lf 15033172058) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277083) (lf 1044919782925172762) (lf 3277083) (lf 3277083)))) (node (node (node (lf 221195) (lf 3244383) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 10469310492) (lf 1417261) (lf 1417261)) (node (lf 100344827939107644646129676) (lf 15435874356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835899593) (lf 91269397528596) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403094675) (lf 918820094950866972) (lf 10403094675) (lf 10403094675)) (node (lf 105564995960976) (lf 1144000075715526684) (lf 105564995960976) (lf 105564995960976)) (node (lf 48933972369429) (lf 139650862661696) (lf 48933972369429) (lf 48933972369429)) (node (lf 991349) (lf 114360350015526) (lf 991349) (lf 991349))) (node (node (lf 18143888187405) (lf 126452897726516) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 139646433148968) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 136353133035596) (lf 6241820749) (lf 6241820749)) (node (lf 140203773386943) (lf 7453232280287582666764) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15100813457) (lf 1008922873824018516) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 8412724198492798189612) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024035) (lf 9372063005305799114848) (lf 6913024035) (lf 6913024035)) (node (lf 3391789) (lf 828759099465662500) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112711552868493) (lf 3539301) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 85767947190300) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 918836584605384762) (lf 6376005711) (lf 6376005711)) (node (lf 129757540335786) (lf 10066886678) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14295408787) (lf 3489988619) (lf 14295408787) (lf 14295408787)) (node (lf 12819308723) (lf 94563771711528) (lf 12819308723) (lf 12819308723)) (node (lf 1098999269854716052) (lf 109957203279944) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2040055) (lf 114361021104176) (lf 2040055) (lf 2040055))) (node (node (lf 6936696433977169445004) (lf 1026922976333217803) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140200686117039) (lf 954857684640104492) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701911) (lf 9150593983432754987092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260675) (lf 7453376395475658784780) (lf 3260675) (lf 3260675))) (node (node (lf 15235113123) (lf 136348502523990) (lf 15235113123) (lf 15235113123)) (node (lf 927851487757353094) (lf 1144016568389681204) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 107598678076773038304280644) (lf 16443064362) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 8191210143922015158310) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 999913478834339920) (lf 1204359)) (node (lf 56628003282983) (lf 15301959780) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107132035271) (lf 1117004865827602484) (lf 128107132035271) (lf 128107132035271)) (node (lf 108203214755541699262988326) (lf 1103500666968145956) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302667) (lf 3539321) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 900805693153017884) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 139650460008506) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 96767761055776) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416458901) (lf 139647037456424) (lf 12416458901) (lf 12416458901)) (node (lf 2039993) (lf 1116994970222805032) (lf 2039993) (lf 2039993)) (node (lf 66526963769417) (lf 136352864600136) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040507) (lf 14496235588) (lf 1040507) (lf 1040507))) (node (node (lf 12819095707) (lf 1116998269764829248) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 7822320301741961707564) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332689952801) (lf 1035953265466703958) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178773) (lf 7453223280784909303834) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 8781623065464292442182) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1144050653854679160) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 125351037190196) (lf 1679437) (lf 1679437)) (node (lf 57731273498697) (lf 93467883945996) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436219409) (lf 105562176487435) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 116558702215196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322190992) (lf 12885606464) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023669) (lf 108862657576996) (lf 2023669) (lf 2023669))) (node (node (lf 87421711769747) (lf 105557411659787) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221098) (lf 1144026463994478632) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 104576584825608357357961242) (lf 13690945612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1810621) (lf 127557845188696) (lf 1810621) (lf 1810621))) (node (node (lf 106113677910173) (lf 954875280248963148) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 116559775957036) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 15435874394) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490077) (lf 8560199061995336056858) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1269899) (lf 3375457) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 7527046286976412385308) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 7527136375461634375738) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129425608) (lf 9932668948) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161207443) (lf 85770967367708) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 9371954881531346681884) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 8265060189303468556360) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040053) (lf 130853024677926) (lf 2040053) (lf 2040053))) (node (node (lf 10478164982626875768844) (lf 425995) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 69823350956079) (lf 1026943867054456872) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305037) (lf 1026937269984608340) (lf 15101305037) (lf 15101305037)) (node (lf 1148553160883421374) (lf 7453250294686092181516) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2617548835) (lf 14227767307) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 9150611975841031946284) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369789635) (lf 139653278580836) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 8560081973902582349860) (lf 3178801) (lf 3178801)))) (node (node (node (lf 112711552966797) (lf 3309933) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390243469) (lf 7527109337371195686940) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 954865381355978810) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 118757322850326) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295408773) (lf 105562444922920) (lf 14295408773) (lf 14295408773)) (node (lf 12819308695) (lf 11543085096) (lf 12819308695) (lf 12819308695)) (node (lf 52232641470535) (lf 1117002666804428872) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 1507396) (lf 2039929) (lf 2039929))) (node (node (lf 8117414155484147122316) (lf 12482723847) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325179) (lf 11543150636) (lf 17114325179) (lf 17114325179)) (node (lf 105784551419033653416149022) (lf 9371972926716181774420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326211) (lf 8781650055176219508748) (lf 3326211) (lf 3326211))) (node (node (lf 55528894275619) (lf 125351037190155) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 12885426228) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 107598678076773038304034852) (lf 2007108) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3309887) (lf 999900283755282474) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1597579) (lf 3293515) (lf 1044957171689521246) (lf 1597579)) (node (lf 127005338427555) (lf 1144039659006836836) (lf 127005338427555) (lf 127005338427555)) (node (lf 118761216090310) (lf 1026937269984591924) (lf 118761216090310) (lf 118761216090310)) (node (lf 131407277777063) (lf 101166881923120) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 9150485866255372320796) (lf 7449468967) (lf 7449468967)) (node (lf 12396576851988690042896) (lf 109964048269376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1144045712428351662) (lf 108862389141536) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 101165808402580) (lf 954857684640038923) (lf 101165808402580) (lf 101165808402580)) (node (lf 34638576050203) (lf 12885426216) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 8265096220299510841420) (lf 15101272277) (lf 15101272277)) (node (lf 1007709) (lf 114362497499206) (lf 1007709) (lf 1007709))) (node (node (lf 8191210140627843104918) (lf 109960223178824) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288670369) (lf 109962706092076) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600452128) (lf 15435874390) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211543) (lf 765696603612069914) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3424599) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 837755296490520604) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 1026943867054456884) (lf 59928551710789) (lf 59928551710789)) (node (lf 57731273269289) (lf 108861046964236) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 11879587985) (lf 136348502523915) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 1026906483659030556) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 1144019866924826688) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 127554355527716) (lf 2023651) (lf 2023651))) (node (node (lf 711654513434574986) (lf 116557292929076) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 855786745484361882) (lf 14227767336) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810525) (lf 8486511192379956658252) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529118) (lf 7010438364923710062604) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123708011454623) (lf 1026932874287022156) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235375299) (lf 1035922479141011500) (lf 15235375299) (lf 15235375299)) (node (lf 8302034753247350751392) (lf 1144050653250650202) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244321) (lf 828759099197227040) (lf 3244321) (lf 3244321)))) (node (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416781) (lf 8412490002516081475612) (lf 59926672416781) (lf 59926672416781)) (node (lf 990906280989769868) (lf 900822185827434554) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040960203) (lf 122055723565076) (lf 16040960203) (lf 16040960203))) (node (node (lf 29139004465171) (lf 1026906483658555399) (lf 29139004465171) (lf 29139004465171)) (node (lf 1466515) (lf 126454307012636) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400518164) (lf 9150503904843137646664) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523817079) (lf 108863060230186) (lf 8523817079) (lf 8523817079))) (node (node (lf 121506572230805) (lf 139646432870411) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732696719070832476190) (lf 1117018059967332392) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832738461) (lf 1144030862041071700) (lf 14832738461) (lf 14832738461)) (node (lf 17249018081) (lf 7453277316283856453644) (lf 17249018081) (lf 17249018081))) (node (node (lf 11208532131) (lf 1144030862041055243) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 139649520484396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007331) (lf 139654620758136) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 8560145024297365651492) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103915460010125) (lf 8264979100320919928860) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 9371900854828492554298) (lf 14027448519) (lf 14027448519)) (node (lf 1941709) (lf 90170288537626) (lf 1941709) (lf 1941709))) (node (node (lf 1252017190627065862) (lf 5771689995) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819259559) (lf 112155286732840) (lf 12819259559) (lf 12819259559)) (node (lf 103367511405016791359471638) (lf 13422510152) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693419988130267224) (lf 14497022040) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 4228128799) (lf 1116994971229945914) (lf 4228128799) (lf 4228128799)) (node (lf 17114325151) (lf 7527109346167288709164) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 139652204838996) (lf 140202833862815) (lf 140202833862815)) (node (lf 3383707) (lf 936849887495585812) (lf 3383707) (lf 3383707))) (node (node (lf 55528894308389) (lf 136348502523994) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729259987013) (lf 109957203165236) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099005867797004452) (lf 16443441240) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3440961) (lf 936849889374634032) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 909831590682116158) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 15033491552) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 1117002666804314164) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 1103469879568367636) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385031) (lf 3252619) (lf 385031) (lf 385031)) (node (lf 8707709976289488486540) (lf 7822284264148849655836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 12482986042) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 108861986488346) (lf 1957999) (lf 1957999))) (node (node (lf 1302679) (lf 126453166161960) (lf 1302679) (lf 1302679)) (node (lf 1107989974287270054) (lf 136347495333928) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526426882133) (lf 9150593976835685220424) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956054201) (lf 108864402407486) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 4228112407) (lf 105559156588555) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 9150422824656682041388) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621381278) (lf 136347495645270) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326221) (lf 7969930269934786052116) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3211601) (lf 999917870841004100) (lf 1089541)) (node (lf 57727112241189) (lf 1144040758250029158) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 123151745466420) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143297191) (lf 1103509466550960216) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574581133446) (lf 3539325) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 8412634117704157593628) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556937) (lf 8412634137495366893632) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007715) (lf 127554087092256) (lf 1007715) (lf 1007715))) (node (node (lf 1269787) (lf 1026915282369413164) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 954875276826345512) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272265) (lf 1008918473160179788) (lf 15101272265) (lf 15101272265)) (node (lf 2105565) (lf 114362765934666) (lf 2105565) (lf 2105565))) (node (node (lf 53328528777233) (lf 13422362631) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595545760) (lf 8265060173910305767468) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025179345) (lf 1144050653250650198) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162395) (lf 909828290133966874) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 85767947091996) (lf 12550791339) (lf 12550791339)) (node (lf 59928820162573) (lf 15301640244) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835916005) (lf 82473304375316) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3422724115) (lf 85765396856843) (lf 3422724115) (lf 3422724115)) (node (lf 105564995961004) (lf 1035913683048022044) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 125357211287616) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 11140628518) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 6040223755) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 126450683002920) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 9150611993433217990732) (lf 6510321749) (lf 6510321749)) (node (lf 141304358887647) (lf 7453178237092054122508) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123705863938193) (lf 116557292945492) (lf 123705863938193) (lf 123705863938193)) (node (lf 46734412161093) (lf 1026915279752085548) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 9371981940512506298464) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 8191291205416773091360) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112709673787525) (lf 3424613) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532859376786243596) (lf 918820090991247388) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 109963645616186) (lf 1695823) (lf 1695823)) (node (lf 130857723248842) (lf 91269531746326) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10182836931262867980292) (lf 1116978478555529244) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387172460461703188) (lf 864785690750451752) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9003002018649834406036) (lf 8486457146985404858440) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798679) (lf 11811717168) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682637) (lf 102260353220619) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575599) (lf 864785690750517292) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701915) (lf 8412724220483030745172) (lf 69825498701915) (lf 69825498701915)) (node (lf 3187075) (lf 7305766414088694906892) (lf 3187075) (lf 3187075))) (node (node (lf 12013854883) (lf 1106006) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 102260353220660) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930430971973) (lf 16442982432) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359035) (lf 891813892429758502) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 999907981276201030) (lf 1335429)) (node (lf 1026915284114751620) (lf 1035953267949748324) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098593321030) (lf 112156226453556) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 61029808136231) (lf 101165808181280) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302673) (lf 3449251) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 105563585773596) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 9371972912422530613306) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718439) (lf 90170691190816) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458903) (lf 1138728) (lf 12416458903) (lf 12416458903)) (node (lf 1107989973884518550) (lf 102260621656104) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287332425) (lf 9150611991234194735176) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445854497302812229816) (lf 13288128580) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12819112095) (lf 1035933476740448320) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421857) (lf 9150449846254446313516) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690051105) (lf 15033172054) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260687) (lf 8781541974282720559126) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 8560226107782356140102) (lf 2483200005)) (node (lf 1333122667058085924) (lf 16644137080) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 13758980291) (lf 136347495612468) (lf 13758980291) (lf 13758980291)) (node (lf 9076870067985174806694) (lf 84671790792716) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957261) (lf 3441023) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 954848888949997596) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322191048) (lf 1008911876090413120) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 811059) (lf 12349374500) (lf 811059) (lf 811059))) (node (node (lf 50031738707987) (lf 11543085067) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276699) (lf 1026932871938015272) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909905947) (lf 1144026463994560588) (lf 52232909905947) (lf 52232909905947)) (node (lf 2007229) (lf 127557308317776) (lf 2007229) (lf 2007229))) (node (node (lf 10625756950164884652048) (lf 1117002667811340360) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 954857684774584364) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 1117015860944044122) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375389) (lf 7453376403172240179226) (lf 3375389) (lf 3375389)))) (node (node (node (lf 352267) (lf 3277151) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 1144000075715117084) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114897932) (lf 16643981364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129425608) (lf 96766955749396) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 12013707411) (lf 954848888546885639) (lf 12013707411) (lf 12013707411)) (node (lf 105564995944592) (lf 8412724189696705167388) (lf 105564995944592) (lf 105564995944592)) (node (lf 46734814781461) (lf 7822338331533634011208) (lf 46734814781461) (lf 46734814781461)) (node (lf 958565) (lf 118758396592166) (lf 958565) (lf 958565))) (node (node (lf 10478164982626875818004) (lf 126453166161972) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356244527) (lf 123151745499176) (lf 35738356244527) (lf 35738356244527)) (node (lf 6241820701) (lf 139651667968076) (lf 6241820701) (lf 6241820701)) (node (lf 1153061708850118878) (lf 828755799320117260) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 15101075617) (lf 1026937272333533268) (lf 15101075617) (lf 15101075617)) (node (lf 97926090784102505085681668) (lf 123156845821996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13060754226330580041762) (lf 126459138850916) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3457325) (lf 7305703376888051138596) (lf 3457325) (lf 3457325)))) (node (node (node (lf 95118293049477) (lf 3359079) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 1008892084880834588) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 8265060181606887161914) (lf 7449747535) (lf 7449747535)) (node (lf 130857051963562) (lf 108861718052886) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 117108525670547) (lf 9328558120) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416606375) (lf 94564040146984) (lf 12416606375) (lf 12416606375)) (node (lf 52232775721031) (lf 1008916274136924232) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114783975) (lf 118759067680816) (lf 17114783975) (lf 17114783975))) (node (node (lf 8117288054694580748428) (lf 1026922978950807610) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140200686117023) (lf 94563771777068) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690001951) (lf 9371954912317672259668) (lf 53332690001951) (lf 53332690001951)) (node (lf 3285391) (lf 8191264172823892541452) (lf 3285391) (lf 3285391))) (node (node (lf 8338730055520019054755) (lf 139647037456470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 918839882200645684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 16443113520) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 8191327237512327004198) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1044949475108126800) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 1117018061242564708) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906183) (lf 1144026463994478644) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608643271) (lf 1103509463061299236) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433739) (lf 3187075) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 900805693421453340) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 9372062984415078187066) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 12349341728) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563942549) (lf 139647305891880) (lf 14563942549) (lf 14563942549)) (node (lf 16711688377) (lf 918839882200645672) (lf 16711688377) (lf 16711688377)) (node (lf 12691792317210438565960) (lf 139651399532616) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007707) (lf 14898937924) (lf 1007707) (lf 1007707))) (node (node (lf 14966579355) (lf 1144019867529101376) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 900814489246040108) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332555800657) (lf 15301640278) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195157) (lf 8560027925209495666714) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 8560289158177139441734) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 1144050654123114616) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921925) (lf 737332) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273498665) (lf 96766418878476) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805715085) (lf 112159246352395) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 9150539909450900865052) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 1116998268757917760) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007267) (lf 111061680865316) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 105562444922932) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 116554004594728) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357895706) (lf 1117004865827717196) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153055660864929980) (lf 127558247841886) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 123705863954589) (lf 954875276826345483) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 94564040491052) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441441) (lf 1144040757645852762) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522845) (lf 8560027928508030550048) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1400971) (lf 3408225) (lf 1400971) (lf 1400971)) (node (lf 59926403964965) (lf 7822194192156302082076) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510062301325) (lf 8412580091001303466042) (lf 121510062301325) (lf 121510062301325)) (node (lf 136355080093896) (lf 108861583835156) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 12013756563) (lf 85767678558219) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 8486529180390187106332) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632900) (lf 8412634141893413404744) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007269) (lf 96768432144426) (lf 2007269) (lf 2007269))) (node (node (lf 88521223397517) (lf 1138740) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956063) (lf 15033172008) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101304989) (lf 1035944469373567060) (lf 15101304989) (lf 15101304989)) (node (lf 17249067257) (lf 8191120057635816423436) (lf 17249067257) (lf 17249067257))) (node (node (lf 2885984291) (lf 14228217940) (lf 2885984291) (lf 2885984291)) (node (lf 56630687899719) (lf 9371972904725949218860) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789603) (lf 136354877866086) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 891813892295540772) (lf 3211569) (lf 3211569)))) (node (node (node (lf 6346382602072256233604) (lf 3342701) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 7822257242551085383708) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 954865381624414266) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 122055857782806) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670533) (lf 116553870016519) (lf 117108525670533) (lf 117108525670533)) (node (lf 16577454265) (lf 1116987273641295912) (lf 16577454265) (lf 16577454265)) (node (lf 52232641372183) (lf 1144024264971305032) (lf 52232641372183) (lf 52232641372183)) (node (lf 13872496543863466164312) (lf 13289062470) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8117414157133615890572) (lf 12483354682) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 140200551866543) (lf 1116987273641361452) (lf 140200551866543) (lf 140200551866543)) (node (lf 105785658228184424395685918) (lf 126458065109076) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3350935) (lf 828750302298767380) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 737287) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 918844280247222324) (lf 1646665) (lf 1646665)) (node (lf 128108474425509) (lf 16443293766) (lf 128108474425509) (lf 128108474425509)) (node (lf 3350935) (lf 1044928579018194986) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335443) (lf 3391821) (lf 1044939574134472766) (lf 1335443)) (node (lf 15503515811) (lf 15436144742) (lf 15503515811) (lf 15503515811)) (node (lf 127557309112518) (lf 14227767348) (lf 127557309112518) (lf 127557309112518)) (node (lf 135805324288199) (lf 134704671424600) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 7822338307344378200092) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502292496) (lf 9150485886046581620800) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007735) (lf 111061412429856) (lf 1007735) (lf 1007735))) (node (node (lf 118757994446996) (lf 94563771711499) (lf 118757994446996) (lf 118757994446996)) (node (lf 32439015923739) (lf 954873077803057192) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762026697) (lf 8412670172889455689804) (lf 136903762026697) (lf 136903762026697)) (node (lf 893021) (lf 118760544075846) (lf 893021) (lf 893021))) (node (node (lf 1318945) (lf 109960223211592) (lf 1318945) (lf 1318945)) (node (lf 141300197695665) (lf 9150485875051465343020) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738332016672) (lf 1117019159478976598) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227927) (lf 7305676349792728727578) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3490135) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 864776894657396764) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 1035951066443415604) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738633) (lf 111060070252556) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14027071633) (lf 139647037456395) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 1035913683047989276) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107603027) (lf 8412724209487914467392) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 93469628776486) (lf 2023635) (lf 2023635))) (node (node (lf 837756402579759242) (lf 116553870114827) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12953559227) (lf 1117009263874179112) (lf 12953559227) (lf 12953559227)) (node (lf 6510321755) (lf 123158993305676) (lf 6510321755) (lf 6510321755)) (node (lf 14093884496544902529086) (lf 7453160222693544607756) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805813393) (lf 1026932871938015243) (lf 10805813393) (lf 10805813393)) (node (lf 1017928978064261315) (lf 11543429164) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 9445746397716005191840) (lf 8486529217773582450784) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227943) (lf 909828290536620064) (lf 3227943) (lf 3227943)))) (node (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 94568469331996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697804) (lf 900822186095870010) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040960171) (lf 127553281785876) (lf 16040960171) (lf 16040960171))) (node (node (lf 46732801122323) (lf 1026906483658555403) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 136349911810076) (lf 12550824099) (lf 12550824099)) (node (lf 121510599237843) (lf 954873077937373256) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121147495) (lf 111062083518506) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386186381) (lf 900822184887795723) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575611) (lf 1144039658134208552) (lf 12953575611) (lf 12953575611)) (node (lf 1008927826794610844) (lf 1008922871206723668) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 17249018049) (lf 101164465553420) (lf 17249018049) (lf 17249018049))) (node (node (lf 11476967587) (lf 6040502283) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 9372062976718496792620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859779) (lf 16442818572) (lf 1859779) (lf 1859779)) (node (lf 3424565) (lf 8560181053094384680996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 253969) (lf 3359091) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 8412553052910864777244) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 1026922976333447226) (lf 14966989007) (lf 14966989007)) (node (lf 1941677) (lf 91269800181786) (lf 1941677) (lf 1941677))) (node (node (lf 10256777031044682629126) (lf 9060433960) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819259543) (lf 5771788328) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038939215052822) (lf 1117002666804461640) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956299993) (lf 14899675230) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 6375612447) (lf 1144016568994218042) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588751483038) (lf 837764094462738476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 139653010940110) (lf 9372062998708729348180) (lf 139653010940110) (lf 139653010940110)) (node (lf 3178765) (lf 999900282278887444) (lf 3178765) (lf 3178765))) (node (node (lf 55528894341157) (lf 139647037456474) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 1008916274136809524) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008066820260004) (lf 16443490398) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3506497) (lf 999900284157935664) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1106053) (lf 3162439) (lf 999903583229689918) (lf 1106053)) (node (lf 125355869642914) (lf 15033171979) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745221) (lf 1144024264971190324) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273252903) (lf 1103478675661520916) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 3375481) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 864776896402423836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 1144016568389943354) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291535) (lf 111061009776666) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805764245) (lf 327687) (lf 10805764245) (lf 10805764245)) (node (lf 1107989974287270038) (lf 139646432870440) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332287348809) (lf 9371954905720602493000) (lf 53332287348809) (lf 53332287348809)) (node (lf 136904835801273) (lf 111063425695806) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6375596055) (lf 1008911876090232843) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 9371783753541599313964) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 139652943691934) (lf 139646433181782) (lf 139652943691934) (lf 139652943691934)) (node (lf 3162383) (lf 8191075027137100775446) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3244369) (lf 1044957166320730180) (lf 1409392645)) (node (lf 57727649128487) (lf 1144040758518464614) (lf 57727649128487) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 125351037157428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394310) (lf 1103509466953613406) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 112160655638556) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 112163071557696) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007699) (lf 91270471270436) (lf 1007699) (lf 1007699))) (node (node (lf 50029859676187) (lf 1035922481624170540) (lf 50029859676187) (lf 50029859676187)) (node (lf 105016045559979) (lf 112155958018088) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711950553) (lf 1035940071327055948) (lf 16711950553) (lf 16711950553)) (node (lf 2105533) (lf 118760812511306) (lf 2105533) (lf 2105533))) (node (node (lf 53330676293661) (lf 13422878792) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 112161729380396) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345490649) (lf 1026943867054456922) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195163) (lf 999900282681540634) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 12550758563) (lf 1008892084880736284) (lf 12550758563) (lf 12550758563)) (node (lf 59928551661581) (lf 1117018059967332404) (lf 59928551661581) (lf 59928551661581)) (node (lf 128108608659657) (lf 84672327663636) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812127763) (lf 837755296490422283) (lf 1812127763) (lf 1812127763)) (node (lf 97318457409680) (lf 10469720092) (lf 97318457409680) (lf 97318457409680)) (node (lf 116562394103954) (lf 9371972915721065496640) (lf 116562394103954) (lf 116562394103954)) (node (lf 1108019663920054450) (lf 108862791794726) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143888236557) (lf 125351036878859) (lf 18143888236557) (lf 18143888236557)) (node (lf 12684992669) (lf 704552) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 9371972922318135263308) (lf 6510321741) (lf 6510321741)) (node (lf 141304358887615) (lf 8191048000041778364428) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123708011454621) (lf 116554004594699) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505183301) (lf 11543461932) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 136354475212896) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 828753601907441700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 95118293082253) (lf 3457381) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 954848888547082268) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 9150485882748046737466) (lf 5436465227) (lf 5436465227)) (node (lf 130857723248810) (lf 96767089967126) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10182981046450943836164) (lf 1144000076319801372) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11363716796102272647188) (lf 918828887084204072) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1098997070630109332) (lf 116561655005256) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114800375) (lf 108863462883376) (lf 17114800375) (lf 17114800375))) (node (node (lf 103914386137229) (lf 102263641817146) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 900814488306352172) (lf 12953575583) (lf 12953575583)) (node (lf 53332690034719) (lf 8486511196778003169364) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195139) (lf 7453340366678639755276) (lf 3195139) (lf 3195139))) (node (node (lf 15235080355) (lf 704523) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 102260621656116) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 16443015204) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 999900283486847014) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1044943977549987910) (lf 1597573)) (node (lf 125355869642884) (lf 15301927012) (lf 125355869642884) (lf 125355869642884)) (node (lf 12101532535098593321028) (lf 1008918473160097844) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 108203214782563847118798918) (lf 792723702625468452) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433745) (lf 3473785) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 7527172387765978988572) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 126456320278586) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 91270202834976) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942551) (lf 136348502523944) (lf 14563942551) (lf 14563942551)) (node (lf 1581241) (lf 1026922976333217832) (lf 1581241) (lf 1581241)) (node (lf 66526963769429) (lf 126457259802696) (lf 66526963769429) (lf 66526963769429)) (node (lf 9187586568371679461560) (lf 13556596804) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14966595743) (lf 12886007872) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389105) (lf 9371810775139363586092) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018385) (lf 1117015860944044118) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293455) (lf 8781623039076013375510) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 8191327255104513048646) (lf 4630683653)) (node (lf 1333122667527872548) (lf 17046757502) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 13893198019) (lf 139646433148980) (lf 13893198019) (lf 13893198019)) (node (lf 1908841) (lf 87970325725196) (lf 1908841) (lf 1908841))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 8265096193911231774748) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 1026926274868330560) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 679987) (lf 104464611000356) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 11543863340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 13690830888) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 1008918473160212556) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941725) (lf 130855843250256) (lf 1941725) (lf 1941725))) (node (node (lf 10625756967207516225552) (lf 1144024265575612488) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 954857685043019820) (lf 5033730115) (lf 5033730115)) (node (lf 123709890896033) (lf 15301640282) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391773) (lf 7969903251635556663322) (lf 3391773) (lf 3391773)))) (node (node (node (lf 614411) (lf 3318163) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 774704901304713244) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301387) (lf 17046683700) (lf 121510062301387) (lf 121510062301387)) (node (lf 136355080093924) (lf 12349243412) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161191059) (lf 954848891969896476) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 123155772080156) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 918844280918343752) (lf 51133264076869) (lf 51133264076869)) (node (lf 958549) (lf 122056931524646) (lf 958549) (lf 958549))) (node (node (lf 10478164982626875817996) (lf 425991) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 35738356244511) (lf 125351037190184) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241755165) (lf 9372062994310682837068) (lf 6241755165) (lf 6241755165)) (node (lf 1153061708850118846) (lf 7010528436916257636364) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 123708011454609) (lf 1026937269984591883) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681079912863791333380) (lf 9371954890327439704108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 9371981942711529554020) (lf 15504023779) (lf 15504023779)) (node (lf 3506477) (lf 7969786163542802956324) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112710479093893) (lf 3424615) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 1026906483658752028) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 112162668904506) (lf 5302214727) (lf 5302214727)) (node (lf 1941613) (lf 111060741341206) (lf 1941613) (lf 1941613))) (node (node (lf 10537312389) (lf 102263909990440) (lf 10537312389) (lf 10537312389)) (node (lf 12416606359) (lf 1008900880973791272) (lf 12416606359) (lf 12416606359)) (node (lf 52232775720983) (lf 1026930672914841672) (lf 52232775720983) (lf 52232775720983)) (node (lf 2089207) (lf 127555160834096) (lf 2089207) (lf 2089207))) (node (node (lf 8117414157133615939732) (lf 1035930177937129530) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325103) (lf 94564040212524) (lf 12819325103) (lf 12819325103)) (node (lf 69825498701903) (lf 125358553464916) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293443) (lf 8781559983183671934988) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 139646433148939) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 105558888153140) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 107598678058756990325784612) (lf 2007224) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211583) (lf 909828291207708714) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 999917876880851032) (lf 1597575)) (node (lf 10847144907794593103878) (lf 1144039658134208519) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668971721) (lf 116554273030196) (lf 128107668971721) (lf 128107668971721)) (node (lf 135805726957799) (lf 1044925281758674980) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695883) (lf 3219847) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 8265042150715703230492) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395921) (lf 900825484362317888) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 104464342564896) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14564139157) (lf 94561490010123) (lf 14564139157) (lf 14564139157)) (node (lf 1531963) (lf 954868679756480552) (lf 1531963) (lf 1531963)) (node (lf 123709622493385) (lf 954875276960628812) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007675) (lf 15570108484) (lf 1007675) (lf 1007675))) (node (node (lf 14966579351) (lf 1144019866924613643) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171377) (lf 900814489514475564) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517712) (lf 1117018059967332438) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227925) (lf 7453232287984164061210) (lf 3227925) (lf 3227925)))) (node (node (node (lf 90169886736517) (lf 3359063) (lf 8191327260602071187536) (lf 90169886736517)) (node (lf 10994520702000933650442) (lf 774704900767809564) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928820162635) (lf 136347495645236) (lf 59928820162635) (lf 59928820162635)) (node (lf 66527500755017) (lf 12349177868) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456909) (lf 116557292929035) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622121) (lf 9371900838335818137628) (lf 35737416622121) (lf 35737416622121)) (node (lf 1008921229187940496) (lf 1144019866924793920) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007251) (lf 114360215797796) (lf 2007251) (lf 2007251))) (node (node (lf 102814874558611) (lf 109955995041803) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844155546) (lf 1008922871206674472) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584816600607743361050) (lf 1144026463994593356) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2089087) (lf 130856782774366) (lf 2089087) (lf 2089087))) (node (node (lf 12953329823) (lf 112155958018059) (lf 12953329823) (lf 12953329823)) (node (lf 15235342531) (lf 1008900880974135340) (lf 15235342531) (lf 15235342531)) (node (lf 141302345375905) (lf 16643981402) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178785) (lf 8191102054232423186464) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1663115) (lf 3440993) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 774704903854850076) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 105565599039546) (lf 130306155323533) (lf 130306155323533)) (node (lf 136355080077512) (lf 114359142055956) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 14161240211) (lf 85767946993675) (lf 14161240211) (lf 14161240211)) (node (lf 1532083) (lf 125354795368476) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632852) (lf 8486421118188385828936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007253) (lf 12349423658) (lf 2007253) (lf 2007253))) (node (node (lf 121506840682651) (lf 136348502523956) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823216705567) (lf 1117015860944044072) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832804045) (lf 14227783764) (lf 14832804045) (lf 14832804045)) (node (lf 17249067233) (lf 8781415867995595816972) (lf 17249067233) (lf 17249067233))) (node (node (lf 2886000675) (lf 1117009264881107028) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 126455380754476) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892579) (lf 139653412798566) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 999900283352629284) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7526974222789667537028) (lf 3285391) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 837755298369716252) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449862223) (lf 8412670162993851039802) (lf 7449862223) (lf 7449862223)) (node (lf 1639370194458083372) (lf 127553416003606) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 954848892909928580) (lf 116553870016523) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416508055) (lf 1144008871808172072) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038939215151174) (lf 1008916274136957000) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1693419988264583272) (lf 13557497930) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214846491) (lf 12482723851) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866527) (lf 1144008871808237612) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658223678075989245982) (lf 9371981933915436531796) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3449251) (lf 8191102047635353419796) (lf 3449251) (lf 3449251))) (node (node (lf 55528357437477) (lf 737291) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 954873077803057204) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307766132901) (lf 16443326538) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375425) (lf 891813893100847152) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597587) (lf 3457357) (lf 1044943972181000260) (lf 1597587)) (node (lf 15503581351) (lf 15435874315) (lf 15503581351) (lf 15503581351)) (node (lf 127557845983430) (lf 1117009263874179124) (lf 127557845983430) (lf 127557845983430)) (node (lf 128108608413863) (lf 134705745166440) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 918820091662532636) (lf 11879702699) (lf 11879702699)) (node (lf 114912858317001) (lf 7822338327135587500096) (lf 114912858317001) (lf 114912858317001)) (node (lf 974947) (lf 114359947362336) (lf 974947) (lf 974947))) (node (node (lf 118759605059732) (lf 94567060422700) (lf 118759605059732) (lf 118759605059732)) (node (lf 11585104751532957909034) (lf 109956934729768) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14564368585) (lf 116561923440716) (lf 14564368585) (lf 14564368585)) (node (lf 1711434936395595868) (lf 122059079008326) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 53328528793629) (lf 109957203165195) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197630113) (lf 7822338316140471222316) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944727638820388896) (lf 1144040757645852758) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277079) (lf 7453250302382673575962) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3211609) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 918820090991149084) (lf 11611234467) (lf 11611234467)) (node (lf 59928551710733) (lf 15033172020) (lf 59928551710733) (lf 59928551710733)) (node (lf 66527500738601) (lf 114358605185036) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14027202705) (lf 85764591550471) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 10469687324) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 123158187999296) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 96768163708966) (lf 2023603) (lf 2023603))) (node (node (lf 837755303000948874) (lf 9060401204) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12685107373) (lf 1144030862041055272) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 9150593979034708475980) (lf 6241869909) (lf 6241869909)) (node (lf 14093884496544902398014) (lf 6272586616372495335436) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12953329821) (lf 13690830855) (lf 12953329821) (lf 12953329821)) (node (lf 46734412128323) (lf 1116987273641639980) (lf 46734412128323) (lf 46734412128323)) (node (lf 9445746397716005126304) (lf 125359358771296) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260711) (lf 999900283084193824) (lf 3260711) (lf 3260711)))) (node (node (node (lf 81000833945388945089052676) (lf 3342691) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 9371720694350722990108) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132620) (lf 8265042167208377647162) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040878251) (lf 84672461881366) (lf 16040878251) (lf 16040878251))) (node (node (lf 29139004465157) (lf 10470088732) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550824083) (lf 139648446742556) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 954873078205808712) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147479) (lf 114360618450986) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230797) (lf 918836583665713163) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405487) (lf 15435874344) (lf 106115691405487) (lf 106115691405487)) (node (lf 1826911) (lf 1026937269984641108) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 909828289194442764) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013838499) (lf 123154362794070) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 864793387331960884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859747) (lf 16442884116) (lf 1859747) (lf 1859747)) (node (lf 3473717) (lf 8560262117887677497380) (lf 3473717) (lf 3473717)))) (node (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (node (lf 6936768500368374268044) (lf 102265050841116) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 1035930175722405946) (lf 16040730831) (lf 16040730831)) (node (lf 15906676941) (lf 93468823470106) (lf 15906676941) (lf 15906676941))) (node (node (lf 1252047977422446598) (lf 6040125451) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12819161239) (lf 6040223784) (lf 12819161239) (lf 12819161239)) (node (lf 1777753) (lf 1144024264971337800) (lf 1777753) (lf 1777753)) (node (lf 141303956299961) (lf 15570763880) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2080595991) (lf 1144016568389681163) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 837764094731173932) (lf 1581121) (lf 1581121)) (node (lf 123160269275294) (lf 125351037190230) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195149) (lf 7674737328758622568468) (lf 3195149) (lf 3195149))) (node (node (lf 55528894275589) (lf 139646433181707) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874311) (lf 1026930672914726964) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099008067021611172) (lf 16443572328) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3522881) (lf 1044936280431722544) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p36001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3281dc053207504ee029813a8273014c09c413f80a604fa1f7c04507dd0fc602283f0a1070ecc841518f8eae1cd28c6c67f0e69462e02580c3028a04ba8c4c5dd00450ace34a82b28f9b1f7c0b6c87b0f9905ae0b6873302d5461e341845887e701141f947f3817a12c23f8c84f0fe51ef6392873307450ea63de88850fe10e861d4872707412ed62b58bb48f4b0f8c1de477d8efa22543d240fb818203ea8c2c287230702dc165518183f6413a8bfc1db04151f1e04680910b0d08de3e38236a2fb0c3c1d2478d890e18b2043c78d010d45ee29285c2a2f302fc23d80a4a2ef02fc23e80a4a21f443c0305175854a0b2a3c3c1bf07551d9604387650f0d1e260438789102b225c40a517380aa0a7c0525171816e45be02182a1014945b604880a3058d45ae2458586a2d30c340868304a2cf024416551658b6612d23c8c791010d458e046809f058d45863c38086a2bf0c6c1ad515d841e08528adc197061921fe44e887f0d6145661a5830ca1f7001404390fb0ecd1f2642787c8a2af028c25a4805910a20128aac1dd0509203e3fa880ea2a70e3c165510fa21e021a8a8c03304de453e0ee8204a29b1e24043514ba2620e228a4c0b70585446e01a911a84670c6c11951478a7a12fc2b08532a28b064c8a1c2a306f944de04f9136a2830134119513fa24e08ac3e2888ea24f1b2c893513d85720e2289dc351070544e645587e7913a1f9a89bc08d059544be05b912ea26b02ec1655133839a170a898c88b0ff51dd63ba8828a25f09cc163512d8dee44ae38f8889113a226a3e2c87b0f891de63bc8832a25312dc2cc51278db61bda892c8ab10872274421488b911a222a3c7c78f010d448e41e885b115d20b644e882ca1a71b4416882e48fcb434c3f2473f8dc615ac39f512185a20b8a88fc631209d229e45488a721bd447623f80a4a237076c10250f3811a024c87951178da20b4488b5119846a1f1e04390fb0f8d1f5e01d80fa820300ec04387d70201445e17190c50641445645487e4a1ef1b4417190dd0ded1f563e387d505791dfe44b877e8fa71f4c15e50538d621c7c829887c8ef71dec39f48618d6243dc4305113912e1f1a888c1c70755443e3c388950ef91dd604387750f211e2e3c5808690132214404510d818e1db23eac8970fa9442e02b910988f20292883c7d7010d1db63b680868f3b22143ce47d78f3a22143c5476d8eda1e323b8c7710fad441601982048f3322543cc510383f62dca3d5c8770f5544060fd8d888f3f201c3db476d8eda1e7c07d50ff82fe03ea87ec30f07551e9e44b87a6900f225440350fb912e1e2240cc7ab10ee206287cc7b7035904f6029813c8f7f1e7c43b87be8f2b225c3ca50f7915221f23e0c7710f8143d615180b7058d083e3e080870ee21e3a103c207001a083a0a0c05301a205023e9c0870fa622543c350f3806201d25e0c6df178143c681f86f4a1df003c0108204a1db1cf43bdc8a70ef6226644c871ea1d7014c0a050418db64102874c0a106f9439e36b855709c5431686287e483cb07940f386c6a15b0d142ad90ac8ef31de444850e58dae1cd2871c06908c54386094814ca1bf1b6c86450b7a16e1f9286ec8890fb722743ed477791161ddc3fd838290470ad41c147658eca208c24d50db8dca0f5427b50d981461612866c71f0b36433444d50d78dd61b4c3ae83110e1943560f08022a1a71dec3fb50d18b2e433e41690cd913a2152865c1a707094326389873e8fbb1f741c287770ff5431e45390c591521f62861c2e5210b1c7c84287dc8df31b2c37c488191021ac2417c88d105d210642088a90f594306373874ea17f211c42d87eaa17b20ac85dc8a9108142e642090b79152221a85ac4f7105620de4548836a1671ec4858c88d0fb942be2ad8069038a05c2856c1c300d205c2855c3450e6942a61548248a14f155c33f8458879b0f340028803112a1d8a852c6f52147165c25bc88b111a215a256c4ad012212da850c6d50bf21cbc271509f8eaa1c2a84ec6cf0a0612ec26a41df83be077419c509b83ba09b4124509986c60cd22dbc3b30b6d425e6a18d4b0c62352284acc8f0c722c42849c33f0671424604680910afd423e3ac908d86861cd21f5c04507d5422e43b879e8c3b185430e86c6a113025c04e8022a10f1b342f988658e3e2194842c88d113d07860ef81e10d8d420e022848107d54206373857ca0ff2f6419f8c90a0fb033c263507b8dd21c3a83cc5650b3541de2a98462a0eb022c04c81d08e231b4c38850738da61b9c38650718b5641be23e84b4a0db0b2c835c09f03a141a605d82c8a0cf02ec1cd82caa0cb1b9c376864ca0c70a9434d45b780ae120421845af8b6e16bc39a45818b52168c39a457d8b0202842be5061831e16ac82fc47d0b05417638f8383113622743fc505b8ab60d1c39a50598ab61cd282bc53120ab1c7c420905391522262828c1e30491413e36586f70bda2224431c89d10c5413638a85410cea412e13090498e3e1f3443d88a0a08f154c39a50458a7a14ca251c4a309560292821c6cb0db61c4c315862d0c5e1a14820c6f70e7a40fe443903d9152229a81dc0d7027533066608d690a0a3632660c5090a1e355a65ac4c3098a008a656c53d0e2a158425f8530993332b4284850b193132b664b85131959327665a8cc10a0e327237ac6cb0de9) (ReplayFast.packedGroup 6 0x26844cc83c9137526861e583c5134144968928532a4e719b433d8430a4e305fc063812ea4df2164441526d80aa0aa4052526b8cf6199a934c0d521d5499e2ec92658de21b1a91bc2c106861a0c0358284a20f120491b40ffa20e03fa931c32f215149861a582310665497e1be832d23690b3605b8078858b0b3404782c4a4bb42c43fd525b86ba496616b8332a4af156c0398174a4ab16f42df85250961494e6268b030c7e3112928d2510755478e1a591e2a4a345dc2e1524f8b8e17b2926c4bb0a02135a922c4bb2489492e2b5873f24931664923c859115d4916280873f09ae20bc45652438eba1cd2920c55109c548fe3d78854a447488c271523d8556426a91dc0b9096548e618a870ca46f0ecc1f652358da221d2919c0b900f148c64198882a45f1594916c53d0b3148ae41688630bd61aac26a444b8a960f2c22552298ae214e2913c351064548962b585090b31488e36085f8a4431fa485890d2a43f090484952118a0a484426b521d8ba2199290dc1c7074948661a58334a42f20b42b5921590aa165a909c5650a694846419920f91221be2906c845241720bc26b52098db61be2903c2a906f948162ea85d3004547a62a491e8a407123c2cb52018a1e135c06c817508c60674247859ea3ff0cfc39a51df8a7e477a8fec6df0df247ee8988384836b07140da80a482a303840a851f98a0a47aa8fbc2410ccd47d638f869d0df147ce44c82d1222a0c928f8d12b0de947be1208332a3db0b4419251eba2561be28f4c04b0092479e0d3814ea3cb451c8f08844a3c706741d251e191161be28efc4bd0a6d477602880b50149476e0058204a15b156c8568345014a01440b851d98e621ccc22c47b983561ee402e51d7806a082a8eac14b00b90d66147838106b1474e36a820aa3a3175c3324897815610f40158896a39f15540ba51cd9ede18347b551cb8d0611822e0c5250b77170439285baa3930a8c16351c780ba1ee40d651c5830a1f5a030c0ad0056110c030519d8cf246728e1c2c7014612c28c4c0bf058d1efe2ef91888c43188431186c6876f156439a43b5876e0ed43634237809a0a5418d8236873f1efc3eb4399873e0e6439a51c1897a14c28dfc0bf059546f61cb8734a37719ec33551b98d261d328dbc5d10bf146d61be8341235546ce15282c6a36316242bf51af8b8e17c28d6c5570e6946ae16b833886c30d840525177854606648bb51a98d36469e2eb866aa34b19f414351a3835a017c3dcc77f0f710c0618082fd0d8d468624383f2a33f121c1f8519d8ba219aa8cdc7970f01466624383eaa32f0b4418f5195835a464e3dd879d01f54646221805ea31711ec1f551798ff20e0a8b0c61907e51dae845876aa2bb09f413d8734a22f03f43cc8792a21f13d407e50f9900243e2839c2b10d35077e0ef8204a0db06642bf5045802a0812820c3ad07b90a0e23d83f284ff0a0c398827e993b1d2c2c24c998cf61cd2454c8650be122963ec90bb0a61228e3c0879d0fad228633e82848fab0a2c3ea489f8e3e1ffc1c2489d8eaa41ca44dc28b049a1f560ea87d504691fbe44188590b2d0c2e88987ee86070c0c35f830a912f01248874895807a45723bdc7130ef508ce0268232911b1c4c8204885817641b2440cc99193903ee0bc80fa90fb01148bc487b8e2e445a43cc035040914e638a85388a6b1c5429a45318e2a14c22f7c6cd0bdd17c636685f0825f012c09740618092018211ac04d046904c6025813087bf00fc1ef43dd807e0f7202ec04900b910a6027842887b700fc1ed43e1807e0f8210bc03d042d085601e821481fb00ec07e40ff807603fa213c04f084d017e024805e85cf1b4417342e58da20b92174c6d105d1136e36784da89b31b3c26c44d78d9e135a171c6d105c51bde36586f68e771c4c39d431f8e2e0c7a29bc7150a6d14ce38a853290e31c5482243258e2e0c92191c71706450c8638b83208df71b2c37d44d58d9e135239ec7130e791d0638987408be71b342f945eb8d9a17aa2f6c6cd0bd921be446888090db2234437483b911a20ea42dc89d10f9207644e881c8f9722743e547af913a1eba3b4c8850ed11e5e4428796900322548b04763912a1d8a3ffc8010ffd1fb640087ec8fc720043f147d190021f423dac8010f69216642d8858908f216c423483d90b620f2419c85b1065208642d88208f67216c3d9486790f621c240fc87b103d204e43d881290bf21ec43348519152217a3fac8a910d919de3fa86768b9b1fd42e6484f8fea2142414c7f510511dce427877290ef213c43c484d90ee21323b3c8970ecd1c7e452871e9107228c38f487d91361c7a43ac8a10e3d21ce44f871e8d63220c358485f90fa1ac233bc8750ced1dce43986768b9b217c2e640058ee600123b7c76f00091dae3b580048ed31da400247678ece00123b1c763000943fe063803b21fd05de0bb918aa2431b4489051478e2a451a39fc7130e7d42a602a90a8a13f1b4c84f507b8da641ea84dc055213541c605e90708863015c218407b80a201ea03cc05100f10886021822084930154124505180aa4142384c6d30e11139636b84e487db01141f6407780a201da03ac05100e917e636a85f88bff1b542ff45fb8daa17ea2fec6d50bf913ae36b84ea89cf1b5c27344e38dae138a274c6d709d11c2e369870a8e1f1b4c387470d8da6)) (q (ReplayFast.packedGroup 6 0x4d163779344a6834a6c30752e18a7e4b328a9c09d011611442584f81a5c2434a7bfc4b10cfe195a777ceef1409396635182e49caf011472b8e5926b63dfa72cc0451cae3e040208e591cb70fd499d4e598b4a16ac08e4e51813a022c2584e4d8086392c04d808b05320a3472891531c99395e72d80411c8a393c77793411c92046472c83fd09e2395c2d589dea683396c020819d023a4d042d2936da6b6395a9a0d3411cb53bbe1fa809d011616247918eef096a395a777c58906564db4777538187f63c42777cf2307ea02740458eef096a3be2777c117013a022c1fa8f23096a3ca2768ceef1da14dfe47281a713254df632b86550b9e17f29bdc09b0116195c34082c6a6f3171c2f5535f8fb60ba2791c04526be3c8c77a537781ce13242954f8b82963e2a9bac6af0d4613da9b9c55709d14dc636d873aa6df09dc1614f2386563c8c9b6c5130a0e27aa791d35f008a3c7c45c80411cda124c24c809d013200e478e81170232395474d80c102f216143b68043008a3b1c14d82991e461d2c782536b8d0601cc231535f87ee027404c935ea6d30d4486f536791124d3e3ed82e2a67f07ec89052e5a5ca1bea723ce2f1c9238a40a38e469c5f4cfc71781491cf14cfe0a581451c59466e0fe86730be53e2e02f919b01cd0cae7c5832b269e1c1c9b3933f07ee3bca9b3c32b0a52269a9b2c82d10aa4d8e2a28598a69f0c4c9a7909f8dce427a9b0c19d02354d7e2bf8f14a5e319cc978535d8976436a9adc0451caa0fdc72953598d02423a97fc6eb06224bfa9abc6810e69497e25d84d48657435c375809b0132010c02083130e1a048418183090eaa41d41be832b24bd4d561658ee6a6a34b5c1714f8b86263e2a99ec04500823cc473a84f11e3d3e2e99e9351202e011480680411f164d4e27889e4a6a3027404c93510eaa16129a8c09d01321c343738584a69f026c04c804300820c0c375830925fe0b5c1be534d8ffe22c2777c2231ddd4d2e00380150cfe1a0c1065257868e495a9a4c2271d554d1e04d808b05954d16021804106e60b5c186533d8a520c4c9a0933ca687173c3155341813a02642bf533f808a3bd299ed0132677027404584b4a673010c020836906054cae04e8017089e10c295fc72d257d0d660bd8358912b0a3444a5191867e0cd23bec0ad0306052429791910efa4caa99bc3ad07f20f6a99ac55909c5205e4028816a66712241f653318bae19b2997c61f25294cb634785d70c4d4cae061814902614ca6377874e903710a43448877103541661a09058818f05fc06380fca64f0eec36353258526085a990c0350bf947ee8fd86faa63f073c25485bea63b0d1c0b891cf019643aa872c6df1b061b7436f8d9b0eae1a8c36c86a10d3a1b2c98e834b06f20dec1b98c81263e4c842af874b0bae4394992866f0e3e22643f690bb063e14c411884230cd94c962eb86a30d4247443338423046214c485f831ea1cb14ec2a0853f1a52355c33d90e4a6431d5c36c9320a64706d498a531f8eae4c7c990c68d0e994c7e3998731069627a44f2855f0af21d2c05285d723a2199c2118231063e1fac42385390a6204a42a08abf1a5201a42548462a63b1b7c36c86dd1b361d5c92dc68d0e9d210619e925a829f21040a7531b867a1cd298cc6ed0e994c4e3389312a11b1d7c8464283883e0a0c21053178d5a0b9a965c6a10d464b2a98ac5550b7d4b16377836925894c4e1e3863d0bd54c4636d86f4899b1aac26685f0a48b1514922523d8ba2467491e8664a61f173c9794821904221a2986c5d10476199a985c875103e1132984c7250e4610ac22f53078a7a15942985305868e1a0c0398284a60719cc0fb82b904c9469e02b8055234d4b4e36892d2a6031ba497fc75d0e154bf643990b105c54bee3ae85210e194be636585130a9247aa97bc6e725eb149c38652f38c8e17e2978c1f70be54bbe1d890faa4df49bc2cc476b8ed603ea976c1cd07554bae0e683a4a5d3015c028867b08c14b9e41984d48e7b1a1439e52e591121f6c86952e385ca4b863f188930df14b7e028800900aa00641058286a5bb014402a828504fe1a0495c52db8a2e138a96cc5ed25af217c3ef52cf868a014402992cea5ab243431f8a12a5a7421489052d1911225263ed9120920725240fa81fd1205252647681f712914b3e2aa81c702e14b3625e84d6a597135c17292c98fc620d2963c00900320812962c7590ea14b0e2af8532a5830d0c028800900aa006484792bfa3a60a1a95ec87510be17aa95dc285012a022416552b98012006410552b78e2e216a950c7e325414ad616890c2a567159429952b1837e0e92957c05100a615540e08170a55b1de426b52ab80a2014c085810f02d54aa604a8089058d482e9058872a54f48c426a52a58e660eaa951c6cb0dea2224431885b0d4a17b2950c8930ded4a7e15381e304414a761509294a5371a7c35584f684bb1b443ed885b04ba0ba294cc1e903d61b1a94bc84310aa16623c7c04d05161e3a94ac1db04414a4e919834700ed4a462c2808d09654a3e05f84b2a51b02ec1cd82c2a51702ac0578e2ea513064c1978138a50f1b8439e528581764a0e0c680a4a50302ec93fc18f014949f624483f0a4f70a7c1635279853e099c93bc1dd049149d631e8d0e937718dc3188d0a914f229c44349a1a4da029402983389333) (q (ReplayFast.packedGroup 6 0x1cd23b8c5890ee116a636f84f7107a483a2d1c0ff01b2010408d44578132022c009800702ba168c03a43e18b5a397215ec0072089093e1ce82c280fb011407f83f50136022c0208df51dea39b406083e100fa3c741278e9b02f203f43ce87bb057a1df478d85ad0b5202a40578e3b1dce397422b839d26dd16a62d68589008a010473681791bea06b42d4814b1cba38ea3bec589008a01047368179018203f43ce87bb0132004c05881ad0286051409d8e84857b01140208e6d01fe3bd41f0824f1d3605e406080fd0f3a1eec1fa933b1e3602c43b881ad0286052c15e8e3a8ee3164c79142bd808a01047368179018203f43d087710116001c03a824b0efa0af476d477d816201140208e6d02f2030407e879d0f761e6c88980431d8e0264009804d0526075c080914109260c5c0d68139028a3a1215ec08b000e01d41258043008a3b1c3be82691d663b9c111828d015e0af2206c14b08191df60458007093b09bc03a4455809a075c3b3440d8152017a127c04500fa046478e407d808a01f42698f0c80fb011402084ff01b20264009807d1c76093c742813b02aa0472127c04501b201f471d84ff0116001c1278077081a13ac4e2440d808a1154766424f808a010473680c102fe03f43cd87950286039c0178f0c80fb01140208e6d018201f4742817f222e127203ec027008a010473680c101360264009813b21d6050c07387930f2e1e643c091c501fa3c1403e8179065e017474d8edb0496093c9468ee687c301142068f1b07c23ae478e449d804e052407343e1808a103478d83e11dea03fc04e80990116005c00980070232127476b85a10aa6155478f813b086201dc7428f0d1e3238ec017877c893b03fc0228ef507c2103408c8f1b1d3602c40208e6d02f2162401c85a71e3e11ac8ca83e10ebe01140208e6d02f2103478d858900863b1c07f809b0116001c0a1814b1c7601dc219935501620a3401c88b909393b5e07f804507c2162474d840d1e3602c42d48df50116001c39a8ed70286052c71d80770d0601d276bc0ff008a103478d80b1008239b40bc83e10b1200e48ca45a9808a0104736817900724654022814b1c76026404580450026001c0a181450b5201d274fc14b234510361f080ff01b2103474f8527008a3c84514864312113a7e74f80410239103607f804107c23a7c06c840d02393b2e01380a91f1510363178045091e3bd427f8707081a204c44786fb14513a7e02280411cda16ac2d98f1f09de3c721f0c3f5013a022c25a83e09ce317e4729c6c109d10f860228f1b1dea010473683e11e3a046474d8e530b26281272ac68d0c59394e7918a0487c313bc283850b0656282207fc3f5013a022c07f84b5008a0f84727cef51c973bcc1fb8ef89c930114722ce991d3e0fdc74d4e3f808a203e4078f0d1e361014790480f9c8a3c5c1fb8f2c87c34e449b6439787ee3b2a0b3ce3f07ee38e20a3cee507ee3baa07fd34b01fe051c72985b3022e39220a3c0ff2696011477a8ef31d2a0fdc2d98ef881ff392c2c4934b072e0fd4022817d01fe37bc7278ef51de611cc1fb83ad1df216b41f081471c6e39740b39394828f1e1404e808b0072004c02480a900561e4414c829309623bc476b843300be050c0a392891d010f860228ef5008239a427a8473013a026c407884f07c215d4300860d0e6e1a6c78040ffa696011407f81171ca939762d884570e6903fe9a5839701fe3bb413d4457813a022c22b84b09ca7045c9b64e4d808239ac1fb8e709c8b0ffc9c0499987ea266213dc3f50082378473583f707f639c473b85ad0b621c1c7bf40ff808209ec07f81171c8909ee1fd81171ca503fe27a847302fa397413d8039022e38a47268049015203fa13dc007002a09ec1024e5d8e620fd49c981171cb9392e9a580431d82045c7254f7f9efe1cd29cac013000e146c07b53938e0e4df27bfc09d01163dfa8dec5cf0bf11dd6020817d030e39821cec39d237912763ba849ca723045c9a5538f8132004c875938d868204ea9c5c7e305d13bbe7778ef4a7131b7c37c535b8dee4374172534b872e0114020934b1e3a3bb4739534b872e0114020934b1cda13bc4f2534b89da2792777c3f91de53bb627a89e49ca34b5c2f949cd87ea39421cbc9cd008a0e5c72bce571e3a3b3678d8eb988063c3272bce571d633ca41fb8f129caf0ff41fc8f1090f3229c89343979dde27349ad80410b5604841fa809d01160e5c25845a99d0a168e19f8138872f3bbc72b89cd26b60e5c0228dfb080337d41fc8df2872f21e42d485a30802326475c80431d9a026c1cb8eb11dd9100643c85ab0b52168c04d804508023acc33d858126963b9c1cbc397237d4d2e02180451d8e3ac6111890888030fd404d808b008601041fc84011d8a39ac74c8eb11e2e074c278817926961cd48a9867f0d06115c7878651058e38e4027846f0c023b940548895844622529a5ceb10e624df40218ec50136022c18a88f90596088c7724879813a026402180410026001c00a934b10f2474c2c0826d068e03dc92086bd0d821b142c386670e960c329c3c6e70e114d6e99e89e4939b3bbc72b89cd0b4a045c77e49cd9cae4d6c4e683f7022e3bca9c2c6790cad4e0e04d808b058d27369c18e5693673c9421e8e3e933326644d983c713994e0e08b8ef8a6b7395c02281171de9) (ReplayFast.packedGroup 6 0x272c28489c48203143c28289de81ff151c224407f8966106a03ec5c70c621bdc444886310fe1c642f54027804e01fc03e80411ce60fe4735405d8ab605d2013c02700fe01f472d8e4c804f09b42d285b3008201fc2d1807d01fe37847308e750eea09dc0b3805d028e009c715405d88e6010404580072526115c735843308a6397c1d68e6f018605142978427103204c2013c04100fe09b403e85a304ee16cc2d28e750eea11cc73085ad0b1203fc1fa80270152052c02e8e770202092c8e3410180fe01040218e6500fa181c2398de10b46026c04582bd1cc604041278e6680bb01040218e650072234c733828d229a1dfc3ca805d1cc6092c15e42778e6209ea136c07d00fe393210ac53f097a13520d7c82d10aa167a0d6c53f097a213a0c3c73b207e1be20c2c0271d3d04060e9889481fb1ddc37d40e78f82085203fc5730b4603fc03e827701ce03f472d8119035a061406085890b4a040401789cd02f210cc229818700fe11cc74f8e42830f061c2068e34830f05e40608043015e3a7c718826d1c8504060bc80431d8a3b9478a828d015e13d42398100830b03041fa808b0086001c6f28e8f1d260a340c2933b0b4a3a8c0c3847309ea04049458453252506168a9809d011612d40b3c5ad02cd03f603e857301ce06b413b85a3023203fc0608043007203f4194846f076206147628e991dca0a340bc80af0ed906160608043007200bc0d78e8f1d263a5c1468185238a1db43cd928b0ece11540e98e9122a23a320d7c02f0182010c01c8179035e3b8c75f91c505321e6c3b6876708aa02a40e98ed51c6a454475541af82f2030404e8099008600e405783e11d860e04147839707a613d40d791b11d9d0f860578179018200e4146876c86530fd402180391d3a3b247748f0702f202bc146838107a606bc2c4933a81fb01f42b980e7035a09dc2d1811901fe030404d8043007200541948e9d1d923c3c7748179075a00bc057828d01fa1e9c3bf876708aa074c76e8eb507c2498c1248e87062e051493843e1849609bc8ea8e3c86b30c9c84d43298b4601f42b980e704ee046407f808b0072001c23783b106520d6422b929308660f843cd80fb21fe39e21f0c81508510d663998731035a046406083f5013a022c0218461095e169428d83591d8a3b9478a828d09ea3a641cbc179015e04021acc7310e6611849c780d91c5e05ac46783c511950ca603e85a30ae6039c0d68277023203fc1fa8329267616b42d8851b06b21cd433d89cc86b31ca436a8df308c22662194c46f01820fd40218e5b0b4a0f846fe8de51bd237b4136c18709ea02bc1468100835b06b40a3804f07ea0274045826d08a637dc1f084b484db051c1fa809d011612bc45a851b07c222dc1e28df2835b051c027804907ea02740458ddd1c7a4cac8a984b502cf16c439a414780960124026809b0132004c00a81471c5a38cc1948249068e04e20a3c04b009e022c00384572526114c74340e780fa039c0a380490096059c22b8e8907ee3a0a0a3c0e700fa0e5c13b8147051a15cc2d181191c9202bc0bc80ff018200e41e980fd035a3c4413683ad005e11520d6c5730b460464724827700fa051c057817908d21dc40d681ae84db00e47888edf075a00bc3b381d31d6e09b415e40fd8f3603f48a640e780fa0e5c13b8147051a15cc2d181191c9202bc71f870702f203fc06083f50072039c0b385a106b20fdc3b881af07a6013476c938522a24df21acc397051a046472480af02f2030404c80130b4e47143d0879d0fe21eec1ac81ab062e050c0a281391d11169e788802f075a046472483971e120c3c0bc80c1007222cc1e981af035616243dc87b71dbe11548a645a184ee01f40a385730b4604647248381035a11d4234847308de3cbc6fc8f091e563c943db85a70b42196c39a41ad84ee01f40a385730b460464724838101ce059c1cb828d015e05e407f8099011600e400980070f260fdc3b88f03100206b40a1814500ea3a0c125813925120c5c76c81d722821f243c748018072464a3c9c1191c920e041cb828d015e38fc383817901820fd401c8f111e120eb401788b907a6453422a8edf0f7206b42c487928f73004c0a1814525123a223c9c0c110021e4c9bb40e780fa0e5c13b8147051a15cc2d181191c9202bc0bc80ff018200e4024802702960f4c0d681ab0b121dc41c08f111e121edc400840d0f260f1407347b7813a026423a84731e5e327479543d38f761edc3ce880101fb0f4c07e42778ae6168c08c807d01fe0fd413b8e491c7e05e4383937b27064d1c9be824b06fe09cc0b38027029602a43dc439780860e5c762427787ea234c72083f50232027404584b1096a4e0c2d685b10d0609da720cdff11bf0fec6f94277813602640458013073a1cd4164834704ee0cfc09c8e2f11bd234e04e809b01161c1c8df937b096a195c16385ad0daa4232427c82d09a91e8e26386c68ae715cc9a9807c8ae703fc06c8041023a01f4758807d01fe0fd404e808b096a030404c808b0026001c2c485ab1e62061c23984f51cba1e8c0e0884f11a615cc09d8e8b029214bc7208f2708a601da451c6bd0d8a0c322d1c07d0b46392a206c027018205e4451840c8b47168c1fa809d0116459407f80d91cdb010408f4e5d830e443a3ccc34b06051e5612b805c8efb061c3eb416382c6)))) (q (q (ReplayFast.packedGroup 6 0x4fa4607854f14d94fa62a3854914c94f9e01a84e8a433437c0929218a7cb0ae482e4d639ac6150469153e38da60b5c9f0c6eb0d8d4f7e18787b6a7bb1b4442d47778eee1bda988d0a326214f6e16b833aa7570ad49d553d9897e35629ebc67310b54b9e973886895cb07f40fd8ae4a1c7156c87153d582be0a1a9aad3550de94f4e29f854b1a614f4629f854b181921de43b880ca79f13fc95353cd837e05d29e1c7e327854f2e33893c987964a9a9e3c50d0792135269bc53f0a9634da9e2c4bd254d4f0e35182e29a5f14fc2a585451a5d36462828d90a7830f2c81f53bf816a01d29dec2d706724dec09d53bb8d661ad431352fd8da24bf29dcc1f516714ede0fd8af6a76b15ac39d53b38dd60c4418253b18fea221a88fc5c70dba447a411c34b104548a69148d64a75f4b5c1744f2390b220f441986e3097615ac79153ad85ae1bc41844f7583de3dd275bc56b1d6d4a9e36792a6a75706741c453a98dce1d329c9c6dd27254e9e019807aa74b07342de532787724c9a9c5d38b0e3d4e8e282850f1b114e8624280a4a73f0cf416b835d06694e76287939b81c243c2557d39b273a2a742a38aaea73b15242a78d1aa737152c2a2854d15454e660198076950b327c2a78a84913f069c44f53978a1e43c696590f0870f1ed43ff81a7067e424c19981250696479c1c38059056a0a12741d22b1d054d1e07092cb268d4e560f782e291a71afc46953938c621bda9c8c7e10fc620cc38f86a709b14e3e1b993878dde1d429c2ce5b09b14e0e36891eaa6cb15ac9b289ba89b748c426d53818ad649ba8d5c13b23551f263e48750a6f70b5c9bbc37106654dbe849936d86664dae0c9813aa6cf21942f653559112210c656535388f212d29a5c6e90c594d1e79786f8a677015c995ccb509c54c962b88530a63b1b8c2b8877aa61b491c2cb44b78b3212dc37a52fb8db64782974c3431db14b6e36586cd188d4afe3aa8e62a56b009c4d75293804e26b2948ca2f140a15ac4f2528da6fa17fa945c6cb0da2255a40dc6df10354a26154928583260df2829c6e520a548564219214a4eb04948f652738a1e480437d52638a1e1bea926c0d905c9490e25380a4a47b1b4c3ad8734a297452c37c52298a12354a90ec6af05c5484e0d880a4a42303640928172a41f04d40b851c586e64712900c55b111222444168859240147ce3ab9318a3ab038486e51c78976360a8e2c6ef0ea543168629196a37b1c5c8d8c6d1256942de1a89127216e465a8cac83310d1437686990dd224d464e376862c9d233a4445651818a0a144467851658a1e457e2888d02a2a714146155141860e445e0c880d10275443e0f785fca1e31be472ec8890fb620b472e50e1817a12d2860d3670df53a2e3898e8aa133222437d4e5990b621cc44490b11cb21bda83cc1a702a541460708adaa08b19148de503fa46213627c5c7071d293dfe1b883069eeb42c41744cdd8a12144c66e4f2fa6be2222792c4bd260d3c8e26a84f707ee165a78ec4bd23be42f426a4f1b8ae2362a78cc56510f13c3692e83889e0f02cc3b24eed8c7e460274bc4bb1d2d3ba685d88529dc742c44224edf801e082a76ec2c105113b6636992429daf47b48629120914f229c37c4ed58ad61662766d3110dea3ae636f8c2e9d6f1cfc92393629d6b0f2484e4eb18c5a18a432483ea9d3f20cc4489310835f140407081a7035e26ea74ec09b00453a5e07086df24213a4e10185fc9d23222c8934e8f95ba03846bc4e8d8d961b3c60f4e8b90b622248934e898c0e0e5a743c30f06053a161a8887a9d0722249884e798a1a143c6864e77853e0b2a739c8890de939be0d3814c9cd703840d38f749ccf104c316864e9cc71b9c3a84e61834e3322679c50d0a1e14046794e5f81661f4a72ec4d71cb71abc1724e4d8e2e47ca725c7130db647aa724d12b0df5390e36f91ea9c83143c2808c2c903714248f5447188e2206a71fc555263908de0c08236830b02a40c24e358e524afa719c47d25210a5614a915e849f19f41274e2f8e6248f2716c63124e938ae15192849bb312fc9144c9d8a7a484a119c29504652236365888c954314f483c4a6f8aa24b6a13dc19504f5296e0ca813a9473156c9b549df8cfa4c324e6c55325d1272e18a92fa93771514926499981724a4a07dc03b01f5234e19e90988f271d643c948cf8cf24872465c19505790d66154835891731d549c348b7832a40ea45ac755218122ce1539050912b14f42a389b8909f19e450889530cfa24b40fe80490cde013449682630fa21b444fb87150e3d2066025804d23d9200624587f1855602923e4c6bf06651f060fe82628f7742ec29b47b98c8a1c2c17886288f6f0b5c18247a18dc61cea3cac3630e9d1e4e1b493288f1f18d40fb8673249d1dfe00e800b04151dd6218919c8bf717442fd4771a4e6199a2d8c6c5061116b61d683de8b4f122c0cc8c9c8b47075c99245a18eae1d422b9c03501ed12be29f854d0a962a8222bc55109c9115637286df0dc63762224c0bf017616ea213c0e12489103668689bb1a110f862a190e087a7176c01143978db643c439d43298c324cca15ec0d721d509ee241858284ef19ec2ee842d0cc909b61368277149e07ec52d427783ea07dc537426d946e29240fe8a38849f09041404147837e0d143ac83a4826319c42f541018202) (ReplayFast.packedGroup 6 0x324aa8fd51f189954862b88e90aa3f2fa46278bf306a222328bac347050e0a040339174aa3b1f643f1903d11261cec37b8ddaaa37304424a8c02aa330f142869022aa2f1b542e8867d0482199c33584852a3210c41dc9516aa330d842e8867d048219ac02b8667068e01cc2ad8e93260a10b414382a504020b2c04580bb004604dc0b84e919d224dc2a8bc241068e0b5ca1c926720e60cca1b0c24110810d7e1af83609ac719f42aa908c9a6f34dc6b155159856142c60155118382544296cc1fd25b1544e2828d82aa2312942e0445188a21cd2a87c4bd0a7e527a728ce5105c5543636d950b8dbe368aa84c6311895541e2b88c2aa84707f4a114d9d8dc23672a82c5b90b8615e40da55038c663752a80c541297945663719158a9ff18f431f8b20a38f12f48e354fd8de218a2a7dcd610a82347aa7cc63f163553b61e594eca9ef2f640fe8c4ca9eb12f429f8555024a14cc8ef855f084616ec0aa845aa93f527c44c54f38dc6537439d51258dc615c425f91250e7548e63ad8527247153c66db853f1af153be1a08377026a0cd2a76c3c919b553ae1e583c919a153a6252917aa7b312f49ec546986ea51a419954e78952128405254e58ab2139240dc6cb1035538e07894e18ab213a29a8d3510bd90f4e2ec83d2a2b320dc81e84bf0ae213e486480f922b1537e2b89218a9bb448c27c54db8d5e14caa6cc4bd243322244438843207a486429954d7a96a451aa6ac12529a7479461548a78db6229aa68c12523c94bee39f92fb11592eb6284850f1759479628491e4a99f108c29850998a1e151436691eb10b64f142f39098a99b02cc24d54cb84620982a64c837110d531e96484d8a98b527c3ec54c387960f2466c54c188fa15faa5fc34b29794fae0fe93eaa97b1b8c25f8571224a4322a5dcdab0a7e35a25a6cb2b0a822d32731c7551cc652ac2bf54b980de01729dbc1fd276d52ce2ac94b2a96f15846d154b5824a05ba924d249219152ce4e586bd29614ede9db8b76976b15945da54b181e2148427254af86261c32a45c545291552b615c8b20a9571d5445a848b1cc552a6241857ea487127c92151e58dbe47923c4c78908511ee62e787b8a94f1bb43a754a58ff244f2725c6cb1c95528e21191dea943108c22c549fa17614ca90bc50d242e4272a4ec3c5092a1434868d0d10429526e422882f04295266286850119e1525e2af949586964afa9cac2cf2729524e189870aa92319fc2fc548f86261c3aa46d2910655522e29e8d60a913007401084c6a8bf0084a2f548781221612a42c85b11561ceaa3fc85b11561d02a3ec3c5213950f6092943c8ec71d8c40183cea3f31b7c8fc4d2f8abe1d4268dcd2f1a35234e29888d30a6d428e85186f89abb12f44384d1b9a36151c29e8d189a37346c2a08d5ca4cb1a8495351f58daa173c9324ce1999a151c67051eba3ea1f8c17186a90d4647aa959c4bd256535ae2ad867f27fd33ce15c83828023014c008947299bb35ac6798cdd28f93c7629f8f1ca8bf0074263945ea2bf0b7c1994d6b9ad6457ca3f4d6b9aa235ac2858ce0a9071d84a225481817a438a90ac53d242951fe68285031b1d51f66ac850719d151ee2b585651b0551e6365885aa42b451c2b09214a8ef120c24293a891a704944694c2fa8ee30e42b08c2ea8ef15ac2b28c22a8eb2c0c31c8c4a9c931b2c7245473866a0cdc02a82de91a7157c469547180a6015419b49a7804e269a16fc2dd05be008aa37c05300a205ca861c6d12185234e4699460a8db0d8c1d251f5912647d2a35c0b9096951a6155874ea8cf1c8c3a754658666518e32f86c6a8c31d641b18750a8bf1b5416e85d50d8d1c4629083150e21505e2ac9416a8bb158490a8caca21b00ec886545b892a33ea72dce5b0a655166322870ea8af156407894558a3e13aa9e6c0f12799514e27f84eaa49b12e4357924ca8a30b3c17153df86ba4f7aa27c1f505c51e862b887a0a89b15c49b8544b8c5618a4a24c48907d5511e33f930ea88b1b5433f9058a49b4934274544383c20812a20d34f115550fe0928536a64b12fc99254178a42505aa1ac6d1286950f60ce816ea8770b5c1b98334a8730b5c1b98332a86f14a483d53c58e2a4f12a1ac85b28671fe41c45431834e50540a9542f8ad6165a9b2c50126c950b633f85fca85707f4843542984ae0ba29d4c7552751509e092939ea84b1b7c9c15423a24e508682788890d5a4d3a9a8c6a326a1507e0188074a83b211ca0dc6711105506679786faa82f03c427554158da21ec43da90b10e3e1aa41725413a5ae493a737c5491cdd504625f8530a81f151c29e8d30a81b07f40fd8aee9a6b34d42a0853d1a7d34d66d685471a69502e8589316a8131bc42ed86c6a80f07f40fd8af4a80b00c405b807495a315c42b28d8e95932b246d6854315a12b2629e854915914fd636086bd27e9500e16b93bda77a032c19c54018aae4ffe0378462a7fb1b2c8f553fb892a165a9fccd390a82369a6c3c6db0dbe361a9fbc6dd0dbe367a9fac21d0c5947c636591f0a7e71dfc8d553f18d860cca9f7d1290df14fb637c81ef1e5d2d4e0fa8b52a7d707dc58052d9a5b20ba29f4c2d706de0cca651d3e90a8e15245524a89a7d6328c2a78a88a7d7151c2a48a82948f153c52353e99a72153c5664ad3a7d235042a78ad2a7d3151c2a48aaa94db)) (q (ReplayFast.packedGroup 6 0x26ec92f90df26e213dc2cb859901c20eb40bd8475016206ac3cf83dcab4b010c0208e86ab4704a48a34f37808a3c7c3068f36ab431bbc948559f8192030426b407f804e266c35e809d0116011427f810121ce01fa806c2d106413f9628f88e7940a01044ec89bb01b2038408d81bf11cd3a2625d84f692971bbc502893f013a02642c289590ad6252c022830f2019252e502893f12b215ac04e80990b0a565c284894b008601047c4893f061e3f924a5ce890de2252aacec685030d3a263068e88935b151402280431fda40bcacd88af10b23c8c2cb89ad091e106aacdc6d90e7618343788a20ab33009caca55978dd628a2acac99b0ad626baac9c55921554fbe519856b13d53f9e4328130923f151428793ee802f027400b8967123e09043b84fe5808a010c7f284f51fcd564602180410d861aec18448518e2e0b44428558f8fb61c5c168885110b614ec926558d9d82183477a52ada55a1bd2ac5c8892b1320b492f54b1808a010c02086f12ada1b0c18651ef867e47baa36c6811ca617f2a19d1f704824fc28fbc67d23ed282608089d70a02282214ac6252a3906060c08294a8531d64a36461780e6185a97ac55929611c463ae8710a5b71a0c749424f867e093a643c713190d1ee636892da8edb1bac3ad831325e901f6366807c807700ec3b6445d8dd21ee222dc45d0e5e116a12ec25d28513c3678690d284bb1c6412d825d286550a642d88730ff242c4a148388a7af1b349eb52478b2e491c86444db8d9e136aac3c2c1057e0292ac2c54110e5560e37686990e9d42e637b90b90a6551f607090d2a5ef152ca3e52718eae4bda3d3c7a724e156061f090b3a166434a22bc51b08ad55fe1d19281854a4a02abec36d06d602929d2c51b274951b619e946caaf7069c2a48598aaf321041ae8267074d3b760338edcaaef199c459862caaeb5534163557380a2015c23052178a8a485a8dac103061100461a0805300aa024c04a91b5002155c62e985f8a78b14fc9e24e9d812a3a72ab7c6c30d760c1a6cec6db1b3933861a281c7239d334e67085450a96334aab6c6f10c5555ae2a3881aaad31314875418da40e06340c98170aacf008c09b9472aa4b014c87580990045115622a9524a93715ac3f74f25a9363c929e8d3d1182e1504604556585a2554aab1c51b206107e60fc9120aa7307d4a9c545d8a7a5172ab0c71717d5321e38a8717190d557e35190c8849b09348cb555d80a6015419c555b8e4e05d2aacc35119e5555e07780368b07160c13d8199066955561189226aaa70d4419055518a8a167aaa7c089012a0b0aaa6c29f054a199aaa5c19321d5476e00e91daaa930ee42184dad8a3613aa07fc5d101fd36165688d850ad636b2aa3c34b0fbb1f741714e8d8da23a326cec4551b395516182954382220c32aa0c2ad044154fe24383ecaa7b0d441c2553ba18e4482a9cccf324ba4482a9bc6f12a3e1b1a943d2871d5954d615c825eaa6707d4115553183ea4482a97c30901a61b1aa96c08f011a0df2a93c3ff1de9547e16c951eaa47010c04d9528a50f4a1c77040ff81fe199aa8fc2db004554761578220830f1b6c0c355198a8e12542cf432386a2432489c8322a50f088c760523d897e15c486d521382ea05cc0d890eaa2eb1b141824e4d8da239322ddc1c10b75400e1a8831e9dc7065c181474186a20c7c89c874098e731cc2b88c74997f155491e40cf819a033c3634c218ab6118a603c1bd24251c0e0c6837c8c2f156c8e542ef86260c1211bd12106a243120ebca33122618e4512419ba5a2449a07fc67d0ba217e433e91750c5e549c2e8867d0cd612141a386d501fe4114348930f0c2e1d8439a853b0ab2156ca8f857d0daa19f41a387610e6a156c2e8866b08620ee4363855903360bac0eb419baa2e1b5433e83470ec21cd42ad85d10cd610c400f83b90d8e005c02b8423059e156429d81ef033609cc165808d017643ac0b580d905ce1f643f18cdd2176224c37d8ddb1b6e4f645688530833715641a3867d050a019c0af8165014a066c17781d78a56337477d40ff8ba219f433584850d36549c2e8867d0cd61214342808f013e0a9415782b10cfa4c1425985d10cd6545c2188583003e0ee487585d10cfa19ac98285b7068e0a1402c81ef0c5e108ca8b86d52a3a1bac32586c7059e301c0eb853b0ab208dc38180ff1a66347c6378f25103f3b8c89040ff98420b8c3ef87d9103e40f485d8cbf092a03fc1e28c791aea0d449434cbf99ce3c9467d4c21993632ac6108cb88e070c4c65f42379b9234546bd8d4d2a320f1424a87072015075e39a87010e06138ca8c8cbf28f6401c80690131fce3e9c7f98ffd007e11a405981d7046d32fe6818cbf1a7a35a464483c506a2400aa8ccdc91a2a35ec6a684952a31301e603853b0ab2547e627951f1869301e39a870109c630d46038d1b2a3f30fc6018c1d18223086a3d949c980f346c6218c07182a3084617949caa3b07bca8f95231bb6371c6db8c911baa159489086e12a39549e2e8867d0bf219f48ba951703de1a143179526aa53010404c837d0605549e33e83470aaa48f4a9495231b6e376c6488da122421b8ca934e3f836a02940338e3eaa571b7c5a555298cfa0d1c2aa923d2a3d549e2b8951ca7ef1bdc89393f6aa4b1b746cf5523aa1a1bdc44487db22423214a90cc812a42) (q (ReplayFast.packedGroup 6 0x1b8c39f856b0a02537287fc72f0e660a12863c559265542d61d78429102e0f3a83ac033246540be92f84bb21693fb641b84f694b7090419b833301aa296a7f4c67f0bfd3f8e35e91748f2305ec058879087e311ec1f84fc79f8e3f647ff82231fd13f1e7e38229044a3f8a7e3cfcb044e3f1a7f5c7592afa1d427f2c55709d53f062dc80bd0b793e26367854d10b52c167db8f8916c12bd65ad8b0503fa2bd2623c1f503ee311a7dbcfb716b218c45af4fb78c7218fc6e64f899ba218d46ea4f878c8237427bbc1e123ad3cde34882430ccd3c2e1a281709d474a641244e9fa53242a273ac6f30cad370e23c84b09a5f0ec423783dc9467023405084b0944b146c18781229443154428d85c2943301340258f3e93fb12041d983f293f70a948b390628d1321dc34449d988ee11b42cb48118cf220424ebcd730a36370a4e8c9d10d3e4d424e8d4210ded26be070854d21e126b62b0922c93471de49c449958a9249ba4c9c50925f525f625d85051d3e135a4b7c6cd25461a7c34e936692cf108c34282310cd1256633d8ed89287155c2314931836e0d9c1d0491f861e06fc1d045bb8a4a16ea489c6cb0a9e3a2a487c453247523962af94950709230e282958b241105960c58053017a44220b1c16502c522f60ac813a917711cc99b48ad849207ac33248118ba2199a3cfc30f26711e6e3cf87f88f33148444e46098a522272301c82d1021167686981d7a59226ea0d5c34b1a5d068636f8f808073254400b86030c1227943cc84ff140a4e2444987ff11121f6c01386df0086010401c81ab135e244c512830f0a3e26544ec81d705ae0c3494889fd0696167448f838303420adc49841d7804e26bc04d809906fa25f4a5891210c8e07ec50c41ab89fe4e24443903d004e0114021856b0e7e061c1a5868503560d44aa186c305ae18b44b740fb8d024c3a01cc0170c0618244f284ff013a02642c28a05007215acace88ac80731e6430084ff140a009c3798039117a26bc48981d7061e147c4ca89d925224e24444882d1376038c06e84bb0a8a224442c8887106e223c3e286df0b3a247c2cb84f909ee068423480fb07ae00ec3cd8213056e1d9c0f8822a915b010c2b58f371d9d06ae2b586df09fe011402181ab117622b44d148bb808a010c28f89d1115b175c316479989fe22b45029389111220b401387991fca26ba3ccd389110e40f402180410f3122b604d80430082250ca94476b8bae47da304c609291a27aa304c603002e281402180410ed6036408b8609065628cc4ab830306120d2c16b873f248a25ec45589d70fce03c480688e5025227ea304c603140a18249f7476b8c06027404c8585002e28143b58027115a0cac2949594915b046451993ef1d46230c1878179132606a44c992930a3e275c25d85450dc622ec27f890f12b21cfc92388ab115a22c4416883b0ffe0e0c15b959f09ee11a401d49599326010c1a583512a860b5c4bd48c3808239d23b5c60309fe2814020811b033a52349f788c30ed6275a4a1c2d70611230e5198043008215142cc8853207a1e663cc873e8c1314a4acc4603945e027404c8585140a27942b5933c80ff15149cb40178dd6281400b86030a1201fa301c0170c061af450288c30c124dfa47ed0c721a5230e3018017118641d437789eb140a027404c804500824fbc2c28f8709e23f02461c0170d7a182630489ea8e774d34a9e460989fe4cd450440178dde250c3018017118623f419588bb2516281436c803914661c4c4ac860912ce275c295854509760fd427b8839107a20ec416885b115e215c92f90c90e7616642cb844106a60d54236898183521d923b5c51f25251826301801711fa250c4ac832b2526147c4a188fd0656005c30188c3013a02642c286090de228841ec804300823e244ac8a3312ae22ec50289d70ed60d2c1a983550606046408b8fb71eee06a406e803a8ed73adc9228feb033a036417a811a8c13250c47e832b002e28cc4ab928b140a259c4eb84bb0a8a1c4c45d86d900721bc451083d70c1a182439d94f3115622bc416887f10b226ecacf82d30b32038c3b549678c06005c47e832b12864a4c28f8959813a02642c2832b1466281446186bd008a010c4d6902f1fda275cacd88af10b255ec99a88e49287005c47e832b13d523f63758017140a1bbc9f748c3940a264c19586e7132a15ac4c04017ab42005a3d3c54710b5005e5028603013a02644f286ef0b0a263c00b87a71dfa0bd478547a78dde1b6437c889110b255ec2ce8887106e27f425f91e509f205fc87f89310f360d343d340178db21be437788c30b3a1aec453818706aa0d441a986851262026c0458007002a23f44b3801723ee0ae40fa82c3040a3f42498c6f91122216444388371112210c29e84bf23ca32b42cb84f90096119c88648c38db21be444888592af61afc4ac88c3114e0d441a5893106820cd4a6889429e63067408e459d91261ffc4488859035216744f6c0b30711252e333823123d9239e1a083348d63108c3324603ab4e1bbcad0894b2b2e3cc436c86f1061e56941a5835d190e229c36589ed13b228944be84bb11ce0b4441588330d6220dc448929b0c061bd2798c09d0132161495a851f1e614ad695a88a706965692ad3d597140a14244f2479f8fce40320d5c4bb0a8a22244438891105a40f441b88591e46) (ReplayFast.packedGroup 6 0x17442fe45a3817e3aaa107c04d041e168a3a4c74928c53abe236829d0f153aa614f8ea89d570a9488e4ea984ce4622426c5d70cc218a22bac4ed117615d4426880a9d4f099c16343af88ce0ebc2144e7d820a0c1a73dccc116c13996910900c9c770c9c1a390a89c630d1c03381749b8333cc92e944e9953164c7dc4bab8ce619c45d54c1999520d4463b498b867e262a5abc3811be12c762ad8458913702bc44d4b198daa45fa513c0c10075285617084d18da61b5c2688a150a02142460f4a1589a21b4c50a8c1889a31b5436984d1183214146e081fb16ad134636a86d30dae140428484d094472ce45ad85051685286e24483f2942b14146204a0da53e4a7414342259d820894756498d8a4e1c224c5d09303260cca0dcc1b90b7925b625e920d0a61253675d896d129a25b4755497195f22b9458c496d9d7608a41128ebe929b089c75349358cea098a493c6711721249637594928f1f1e3c58e491586260c0a0bfc17f185a4b52488c4bb0a0a135a482c67f0aae55ca481c555231d23be2a8851709d505fe516817f012e006c47783f291e7014402a87230e4e0a1a477c097003605fc1f5862f0a52212c3748097012a015c02a88b90e121c8c8d448ed867a5572474c67d234d227e341905a9097015c02a93308c0b152444f4577a35219a21edc2cb25b90c2e23792ee858712fc299425385ae5572119c05500a60b5c849417f985a05fa106c62f0626427a0c0c05500a606020bfc05500a608340bf818186e64f6a0bfc20d126a38ec16192a30c0a181c39b809500a2002402a801900a618bc84f822104163a9c75e8e7d1c623b4c0ea825302fe3b0c0c0830b046505fe39b82f30e9639940bf8ece8587025400480550032014c3178a0d144625c497f898d04422414105894d03f6448473d8ea91d4e1f6c18d822722f1083649a8095012618bc10682c31446289c4b892ff06fa26341a8809500120064110890504163b0c1128eae8587083449a8e3b0c5e181c161863512220254049801925fe0df4110891511de23cc76142c3812a024c00c8a15143625b497f837d13160d441108ec2841b24d471d80950012015400c805305ae424c10682c30c0e0f6c492890304423a9a1edce3b0c0e002400c820d126a18d404a8019044223b447481fd1d4d0b0e004801900aa014c16b9093041a210404a8089141a253449381fd0442241416193491d4d05fe0298e7d02fe015c76483b108de13d42978577109620241ed83fb1d8924d651686e90c5e0c4c3858723234d23ce0048019041601540298351131624d447981fb1cf60c6c754534f80aa014c95ac33d066d3ace37685d7256938ee5168051012a02240048055003218bc97f820b1d6638ec76dc2cb04fd38ee0288e3b00aa3b6c129954f11d208a477352a3942a18d448851018a3a13aa749c63f03f63cbc8934e538aae394ca164e558e3a363e31f92a29b1315242a28ab09a5706fc078925694f7151c2a78a7a9a4b174400f824123ee467461dc485086130b602a805723392f2e3408e9296e3090419f824f16a70a1c05b807696971754100942c968b0d443cd953c964f12148394a939526307a58fc42b0cc92b06a848c449573043c1834a938796304a521c86310434d3c35685ee85c3550c17086d31b410b86170850f29291b26300864e83b319c44e841d383a6076417144d19ae207ec59e444d960230ec0fb8b7085c30b8461542f7a81a2d4c5e542e1aa860384a46872b0e420b845218ac1185a144428781fb15262ae4a748d8e85c3550c36982e10a1e3682170c0d90e5613fcaa184d109a6523436a8721089a208469285c31b2a036427f8123023a0bdcaa184d10996134ca4686b50d661b4c36481fb16922c9c2888671163e0b847459529168a39545a54d25a2022d02410c6d524ae2084a068d8890431cac36a87210da62082226c72d0e5605d402c86d50e421b4c692844d104353a432b8e20889b1b546ca84ff0e561c842e1848f0da611346c78d2a889b19c422688210be5363e4e886711a51349636a86d31b12363c4e886730ce22edc92b8d24aaff1ab417155438dae355a915c6d50da6195a60cc6d50dae359459b81fb1831370e22980b91b8544ae895939290c319cc915480d838e16f2170c5c70dba1bdc03e888905c2218c2f7428d90c217aa073c80d03a60a34073480780d60a22401c807100554a62098e20a957171c95e4d5981760a22560c6d3158130b636a94ab184d2a6e0708a9a958330b436986d71ab203845604e799ae239e46e054dd8a225372680cd011cf2338aa6ec5131ac95346338930aa957038455d54959b1a30ac0e080e1157d52365a386d31b421b5431f8d94a85302dc0ba54238e561c842558d518396170a55cc6d7157230940708d50a8431bc418653ef8cfa175c333539783f6066a9bfc55712b14d361b194ab257e22d419e875926994d4619888b728c94d36abf9428a67b175c99cc68d0ccd4cde36b8347076d48ae0fe89d09ce748ac739532b8d8e0bec31652fb847a424a95ac68d0c4d21ee094887aa54707ec4e852938d1a1e4a940c48b25014a4634693a89d070f142a586710c7a3a0a768c6ed0d1a18a275dced11d754a2e397873102e148ee0ed91d6a45b1b6c3399422a2ef4ea48bb88b4a2eb15949b850a58dbe1584852510d8dc6537486451098976))))) (q (q (q (ReplayFast.packedGroup 6 0x585634891d0a98b04a4a6290d2864304a42a18320ac272fac54080e118f5584607b811eaabf103480c4e5b8a8605343d887ad216242ec72d5139a6d244e4ab25553aabe554ab07cc6d0a9229cab06c5470a9e2b3ab05c1a72a7948fe361923ea363153407091b0ab1f35045558cff1a45306660c8d72a16742ccac7560998f2581e53f80e117d1581633186c69cc3371c7308adc91fb23f49b44e8583de3a12b01c1452a794e6e56b8c451ade4e6c6e84b45834e2d1235fc6c30d7e18a417d874eac0312fc2b884f6a9931b7c25f85610dea532427b55ff8dbe33c26ddcd851b7557f607580f30045575e2eb95d6abbf02f4aef4f238a063c8aaadc2db2ab54f1e2a293c6a76b1b8c9da496d8a7e25b252dc33f14b54e5e31f9396944b073451254cd88da533276ec3451db9308633f8c2082a315340a851e78a92479a1d7c435075d540e35a9502abb702fcaed53a58ebe4e92406c75f1019542625595089d4f154c753554f8626553aa6dc5891b0d44062ab9100a2e301448b84ed18bae3b4279bc5db1e6d508e2929422921f11e448748bb89da22ea498c30f1261367639b8d9c8023006c00844558de6115267bc55319ed28663ab94da8323012450c414183220502abcc5511b59399e7338656a3f31b3c8fc45838906160aab3c3412acd54be16d952ea3d71b448f550998e2a42629c8c6cf27214d1e2a693469d631ba475841af8a9a06ba03ec6dd00f953a61a195788f8319cc3e0549d8a8a527299dc55926750046004801088ab1b6c22a54098aa653a2959c53f25654c7e16c940899ff15349ce4cf78ebe4c7a675cceb19fe15ac67b47f18cca19ac24487f0986f1b2c3688c36a1ab00d486a55fb836e0e821cac19324d90e2e1c583950e6916c635e85b0aa071aec3619502a32b154c33f84a508b118c62e386310a0a4652739c5470796143c73955a991064f1442395a90a614c4e43186cb0a8e4c4c33886a510b557e62cb8531091e108c58e52478ad6491aa57c521295d1d8e2e385cb0ec557de2f0864ea5371d6494d4329882a0ca2afac6310ce647c2894d129271146568ca925eabe7192498055f1862650da791c5451e4556c61a295b0abdf1a1474855eda53e0cca928c21d03d9486e3af8555068a494490d55eb8a364cd2af4c553231d579e2a18129293d57963419336a59b12f49668533296b0364a5a55e38b9e50b2745c6cb1d1520362aa880cabc3070498a53578daa4d5aaefc47f1f7146568ca85eaa74b15449d24e838a223a0aa1bc649286d577632292feab1f03842a6814ca7274e4c444958f110d576e23f84b4a093016c2a7904904c957660fa81f71889575e34691d10cda19f44594ce38d9a1b3c67155d58cd61994ae9c2ab0d3544660269118aba3476c2b955cf848e07b29d7d3af249d48fe1838309055a07921f0c3e1247e26b2ae6c6e7139542f625f8437088214c485e925ea4171b3c905529ba5361d42ae5c67b20b144b6365912ca8c30d8c94d94609d5719e4755552983f655fa2c6c34b2a51162e43c858b0b1a47ea75bc5011d6d55fe36888750e3e217c3f1957eab9319cc0fe88630fb655feabf85ec8e7b171434f873d0ccd229e1a88e4b2412229c449858d0ffe54f2ae3d2d12411571645890c8ab87410431455c18a124e22adfc50122fd56f61a8873ea987530c67383c71a3d4fee2a393faab77105c256516b83321d2c8b54e5185a23942adcc513092615bc98854db8dda15e434b874ca68318c436e90f68feb1b9441b87f526814a6e3ac83a507464a043a746138dca4a6c3094321a1be22ac3f3884329b60c82787cf1108723c3aadbc3b507d556d65ff8bf507962fdaad9c75f263556c618792b0ab5f1bb43a855ad8b6e106cad5c479086156a621a843b0fdd569e0b8803102dd569601a803302e50c2e027830aa6df21cc35285ea9a4b0cfc1208d252a2e4dbaad0c67d25d15676065813aaa070ed41f743978c5a18ac342862f072d516e2cc8ee90a614a5e29e8565252e14ca31ed45b1a6518de6c28dca881b1034a81863d0c6e3732a81d5031ba13a9e3598ea6a5af07ec96b82e8ab37143c8f85599865e232aacbc01d00160822acac67d04820cfc143531790c61f6c98b85ecab1707ec16890f6aab74e7c420835d01a24a7c186554f8a521bac3874f7f820a0b5c7bf5543879604c2827c6a5209d54a6118831ea92b0d1c0b752d7a5ae17ba6c3d4951b0d543e2a885c2aa13072c2e0538da71a0ccaa6fc54d152952568728daaa743015c02182af274149fe02b848324fd524e3918731074552362529076a8c734cc3388dae9b5336042b58da8a81b36aca3d8db8a6930cf41d25331832a52a2977c6bd0d8a0c1a96ad51d0ccd486e3af8345243512c634184b0a54702fc83747cd84be1f3417152838d0217f2238c3b108e149ee25f94dea41b13fc99a51b78cf246da8d4c1bf0ec14626282917f89760f2c2a584d4a2f306642c2511d8cfa09043355093817201d21dbc3410dae0eda82dc7150d9e543a820c6c30d760c127dcc2b1250522f606588bc9d7b02bc75e4ed3868a0e9a716c7252ab510362068e2d1a253b3e34d84850cd538a67648e289d8b01441a08ec49d9302dc134927a9d8b01bcab34ec388563afe33d91d09d4f1a0c84641e583ca088214fc29f1d4d3af6148878a9d7711a41fb90409d57) (ReplayFast.packedGroup 6 0x92445681e90e961a343a486d31411279611f8a050da61d544f24a05940a1ad4332874b0d1a2826206864d1c46382c7138e210a5e33e4a758cde940b08fc1a5823113ca1d5c68d8cd919c625d460189eb113244548cb8c6118b2317462f909918cd27ae3388d0a93cb1cd471d8a98938b09049f8911c80f701ec0198eaa934f55348a449a399d253b4686499d8d8e1efe00387be93372a6c674498f8d1a1daa4bdc3750d2a1d3a4bac71519f525863469318828f0da40a349578cfa1cd24a8c5d70d1a199c3919318927f150ca4f493b8ca222e2495c71520ad242605d8e7691f30874a7e479f817e45ba2c9c5d70cfa19b4459934a89df3c3c71c44978976482a195c75f25d5027633887fa81371d7c1a29110800f001c4d3408b844637a2022ce951dfa164c77c4043892e43ea020c5450aca4b3201cc67d0ccd001e02080070f3e00e2020c007061e0caa00bc7152259005636b8551231d004e3409336800f242400a80070026005c10588f90626026c04580430596193c4a6401791f2269c4c7809d0136022c0228007002a24ec37780170a4a0b2c34d893f1212254450e8a2f13ca18e4b11888f0f8a01044088231216e25d484e8205125607d415c95330c1a3f32020c04500823a447c784ed09de3e3249fc013062628a249dc013062628a447c8a1d131e24244d380430082588c44488930fb61ffc4a88eab03de0b8c89082e9059e25d406c830d268a0d2c01c83850a4a3cc247cc01311f21bc41898045008628a4a5785d7208628ba47cc909134e0d2ca58864700860104a1082d700260c4c5078a2912a225d49cb94af145d1fee38a95848fbb14248944779868e01cc3418288844b0d1c3408cbe82431d5ca5341018ce239ca04cc5051346153481940278ce2171c7f34013804e263c4ce80130132271436f81010082048408d80d9127600e47c0934512c104860ce893b0202005c1124099934e026404580410a3e39b409080f103a10cae02180410a4a1de419540138082269c29281210382004c02180410ef316c49204027804e1f744ab8779140a1324195c9a70a4a0caa3bcc7dd0082151428787fb033a046c49f80d90ef11fee020804306060d2c28787dd131e47f449f47dd934e263c020897b01b2266c00b811f023613fc0ce899d044b010c020830306120d2c16783850fba47ec3fd81ef044a222c9c488f8933b009c514499b81b21494736497b8992269c013897b133601fc502832b80820caa4cdc027134e25ec264804113d6048400981c114123bea195c32b024125ee27f897b21e215142928a0492f727ac2928a05007216749a2897a8ef34e243bc8910865707040094027808601042d8959127c6548c44e8529004e1db4502832b133615844ce54af808a010ca30c5d727231a348c947638b921d8a7c7c04500823e3a819c50524bd3e3e81984f51f1d488e1238338a1430b5c90f43318d8e0cc4751503f867a0d8ca3894609ff755f494d4f878cca19ac1558ea29eb3319424a8c6e9ce319fc2ab8e708e134e4417286a90d5e40fa28ec64b0a3a1c243918725244530c637594ae985f1564275444d8d761af428e90a085ef0bdc2264c2582523932056cc2f184a30c2055c0ab1ec202cc7ac40ab815602b47fd46439f0e53fc685864316b13e1e6898f8716c159e684191d0acef12fcaf34803888600ac1fb83ad1d76200c1e74f458092013c7a256758d8e59ce2419548ace34e34875566f825252f2b36cbdb0572332ab35c2b917b15966b2c8ab2acd31bcca7c56678aa213aab32ccb509d153462a583cb29a1598eafe84e6acb7596c2bf56618eae560ab2fc1c10aaa5252b2ec6832919596e2c387570e9d59662578aa98a9e347a54fca9d15522a7c25791f8acaf14142878b40a9f33314a7c8cc8acab46fc0519412aca7192c8db418f8b86063c2dc56518ba25854aea55df8eae16842de95df0b71593e88e848523ed5936019820a948f151c523564ba8fa35ba64ac7130e2e3252660ccc11b8e36842808d78ac9336fc6ca856b1ba5591e3388e4cac8b326c54c81a71a05590e33e85df047e199ab20c33f04822282b1fc6d10a9a03849c5538da71a0ceab06d60d154e152469e480180aa200224dc3f509353ee604780a324a9310e04680a109691ef639987bd075607247dc4c25988615c46124cf58aca158467a53b78bba177cafe52d1a5a21bd28d6c6d723592dde19e8332960f4edc58381f703f62dda548c54f0a962a42b1ec6532abd3c1e2368f06a5031d3c9408750ac7705040b55639809a0a2c3c55413817e12d27a8c04d00923d4284ec24110212e9e3398671174d2c8e6028c671a222c8c0fd933f0c6a504a301c503213a180c20547f58fea214c2cb563783de4482b1ac34715b958ceadb862c8f3704943cd56318a3e3f92b17c23f0bbe07b2b16c1d522314b2696492e097cf1c5438b8be6a17f42fc64e562baa9a46fa72cc6cb1cb158a63a888590abe55eab13c4231dd31a348e8458d8fce16326aecd5d1dd255eab12c3510641183e356860eac471b7431c86f6ac430d44898458d8e4e1a34994858d27dd587e1a38a988f371e6c1c2561d8b8a4a0aaa9c849108e1fb44579552ac370ac41be5131870a44c48935619803e003c07b561398de19c46455611ac260ba2009c00700265842b0bcd8726b542ce09480e12165)) (q (ReplayFast.packedGroup 6 0x45ca5fac00724d9268600389a09727001c7154b23800e47720dac0070369279600390ac814b001c05244a3800e128a011c007004525660038cb4841b339c0d68ce312b208344f28d0b1532340c6018b23141e2a4619f8a90964703844ba8883106626ec678420d8eda08324acc20d0eaa1b4c0d68ce312ea2c8cae58cd31a1628244ac8cd8972354a45904b23835a0d041068cbf15370dcca1c865d1169249e3df91f6841b083429d8927133633746898cf11a065914519ccfb140b1584894499b99e208342a9853b124e28cc5048ce312ea12ec502899a9467338c6868cef19aa33e44f58a330ff5249e106855b0aaa249a106c20d1536344c54c8d0319fe300a54dccf1035a0834685834116462a6c5488a0e964715146814a9b841a337468986df12ea2a5e9c18c0295230904a1c49279a163374504892719e128263388cd8924f334c504420d924e0832519c6df0a0a4782507c673173508361068cf11a26300c74b8a98940b141450789751c85266e44189a3180a20cc4cd84d8924f1d5c0d68341124e572c39486b90d665574a779469140928be00387572a09281600394e70eae57842bc90e30149249e67881ad068228bc68581ad140a1a343b589270a0a344a493c927141312ec4ba8a0919b650945fa4a0992ea4f22502cd0b19c625d4206864d298638848c7866f0cfa28144419087106607f45044a2f8a7e152c6684a2981c2167250ed0830c59249e3398926941f15342a58a8e94132e745c89189172927962a68545152d25666818873105e56fc678493b800e0284519932292631a0c8474877800e01cc92b8a390c2e05940b94865870608c4350c2b5260904c62a583cb02021a7c35092e702611d161a380730c2e05cc211943e8d17175cabb420d8a7e537a0d6c20d035a1d14345478f868a156c4ac4745800e26ac3738343062a0da494d468b8dce48e41b48e630c63027c04683e1858e24c2146c67b2671083667381ad041a06b41468c6507c233ec29f8d0b1736300c33981fd12ea55fa1f0ccfb0eaa1b4c44f8c03153203843b683131a06591444e8cf109fe0f820d6c1ad19cd182e3418073050d164e2af95e6835b33ec1468d0b18ca164c3218d130ce62e6c33d860b1a1e3ba434693ef085608ec60182d10c62459437d90c1111217a40d64631800e26ac87291f326b615ec0708e3f1531182e25e8c0300fb1b7416890f70bd201f22c9c6430a7e12f4671828d1a16319433d89750dde1c7c3f685930c6234442eb8ee90d1a199c21182311256157c3a9834b0c160c7a318c53f097a338c4ba86310d164594724468b800e1bbc33d87570aa62734994874d06f20dec2af94e7294224aa318c68d1a1d164e30085931645182e1688c048b2714fc4ba912a863301640b5428d99b2339c67d8d0b079627ac14683190c621b9c36992910bae232c0ca92690d8d0a3614686b70d7a1b0436283190eaa0eec30592910d1a3ba4aeb8593076a121c758460b99b2339c685831919c6182c67d43198632195c336ceb31da216dcaeb431999b210344f5831919be33a467286dd0a8221921ddc6bd2a9259cc8dc43198a9610344f58ce31a160f2c4ba94ab1a1d0a36146872f06320eec2eb8ee90b6e1a2a1ddccd919ce27ac18c8d0b079618c467d4319851a1cac392872f06321bb42eb868d1dd21d3c2db932a86333364206828d13d60c646728ce90dba14ec43243198c9a103468583cb1f5633ec6328d131a1e04a436e8a9902021554681428d851a16dc18c947708620eec345866d19b11a2e36986e70d8e1a349a582fb116919b66738cfb13d6342c1e586319a1e24ec27f82151062217c9bc863516410c6666c828d0b6e0c6432b8eb2863b0d0c1d5431999f6150420689eb12ea21dc2a089eb1a26343c68594c30c6233c2146c319051a336418d8755063a33ec4f5831b19c61504685860b172633944ba887510be1e3a305c54113d60f2c4ba893b09fe48c410a44258d264ea218ec6d30cfa19ac39a85c5068e336467d8a9113d6338c6738975097a31946878c0319e20b44829428d8632336418d828d19f50c6e2eb868d0cd90a362a089eb19c625d4206864d1a1621dc2a0873712ea12f41e58ff5141e3eac81084250e8a0c6c18e901d0e9619b481585c50bba0a5c146953f203e182c3458d2e8e8b0f2c6338c630c62316a18cc23113ca0c6436987550dce22d495f92990d2a19742af82490e6a0d1c66c8cfb152227ac6718a99145225d425e95e718c90c664f28a0912ea1d1418c8cd119b633345c88cd519ae1b7429f95f50a0a333a18cc9e519f60c64504c6ed0d1a519c77443198a8227ac6718975081a1934685831910ef33a467286dd22590c6625e83cb203a0c647d5468b90ee1a2a18cc97518ca344c68783190dba171c146474599b21d1467d867d1dd208c4504474599b233ec33e8ee92c3e27ac326840d19c6342c2a0867d1dd225d43a28ce919ca1b74432c97522591d162a0867d0796388450787350e8a19942e288652a85279611889e519b233ec4f58a1c945331646128bf6943b153c6328c25180528264f5854f19c628145048c2518b128264f5854f12ea12f407093c1081a343468486dd1411279615489e50e5219f43778ea2941f409c810852f1f5528266778d0d0a0a4ab2502cc0517ee3004ada8bff0c622fe24f2c2a913ca) (q (ReplayFast.packedGroup 6 0x374c6d7857116b233145e882c5040e576415c86751fa239b46a185872c6212948799076927f150c38986cb113224ac49f903d084604949b883350d0a1cc48e8502b8ae2150ca5e90df115622c43ed87ff07060e14114814505d1409e56b86f31ade14142a6939aa04327ac3998a098a4a1d5c0dc84a31411407e1ae9348a0130d9410f9009074140762a1966e9d2f153474b50118a9a14fc56147c78f8e5422804c6f105460a94ae14ffb85b646d268dd12124ba44ea47ec6f311fa2c12517c7571a3523f60bf8d8911fa33f43798a2f0c8523f66ca8d890de6190c4068b590de6190c6e98cc51b1215540e08c451b5e15c447e8c8b05ae0d047db94571add3ede2b884bf0a0a14fc90c938891fb0d4447e91392a720364092949517a120361878525101928be3ab85550a4a28bc0dc84a29b1336246df4f81843a55b26c4cc4516b23edc6c4817f0c5e365436f85091ff65704645888905a23e043ed82e301b2513c0f78bd1201233141a381bf13d6374c4c9818706961a14ad8891f27de3b247165009ab82224c3ff8887207a322cade8bfd0cda374a7fdc2d706821a64a1d88e71ba60d2c4c94699824a47946d746978d321a5c05249eb86d227aa7fac0ed000d3fae2a385451a3936266df8ad71b120c3c2a48cc5034e365428491290ac236ba7f3c35d22824e7a6c4cd890de6190c28f8d950a123bea7e6c71321d93eae1b380a4830f15ac28481869f1f31743634d899b122b5c6b7939d188933466b78f8f19a236fa7c7cd890a9a2b32668c6f30a1e4e6a54ac33f28651cf61a5873c951f33445478a949ddb3bb45904f8d81b253827b0c35f18cd21de2ad88769ebb08441154f318a7e12f4a6390d29e1f154c2e14ced99d615942b88cec9da70d1c762c0730ab605c2751c75f038e3b4a73bc2310e7933963af92ec901b071c9678ce510191d162ad8744941f283c6854e738d1e1a440524e6d8d1e4cb424091d0943b28748e84a05850a0784b26499586c60cf437792c50f264d4442048b98dae564a0dcc57b037112c62848a04835b171c36e86cb2725053e0a7853680fb06b403e95cd096222e44ca4d5186d21e4c18785a30741265603e8d131a16265436689750f261a348958d0e94670364a2949eb8dde0c3c671499580fa283c1a1807d0eb206b433791ad13d501f6258807d11732a642a18cfa80fb265451988b90c5e06b43aa807d12ea342c6018b211d4654a2519cc031a26342c03e864310c22a445cd4a099aa2029203ec1ad1a0a344c4ca84b100fa2a64b228d0319e215242848a328b1b0b449ad407d896206b436b89750aa226ac6328d0b1a26439454c8cf119f612fc736866f1412463c6018e7305a2283c37b807d111216346874d1b9a361d32739c62f081a28647314e6d8a861b2caf3912d0abe10348f986ed1a3533462a1854f19a1265664d81ad1cda342c73b87551d46146425886cd09fe25d47399645132a340a751c66f141e282419f91ac9cef13fc25881ad1ce6146c689964519e2340c2a48a32951f15045474e7389622a62736c1ad0a4213fc3218d0b18ca344c37d88890fb6300c99f8b209cc71a3413b83eb1d65397e047906a99ab1bb4346875293d727ac5048cd49c7b04d46314cf98ab213942629212936747241d243938eb20e4c67c44399cbe26cc21c84351eb926ce80484431ebd13be27789b3086a110c71e4e5f9ec2404421e900a952f43ac785499b85ae0dcca778e62896306b468281ad12ea12c4106899b0cf6342c6898b9b19e2340c67d86cd141e142436f853d097e1584afa892b2c4e343a4cdc1ad096208344ba8d031a16344c6788cd9141e55aa258c1ad01e2266c1a084b11a06344c6788509152e495c67d819d0a7a281254bcd13035a33c436f83410962340c2848d0b12ea33645048547152d12c607885590dae1d5c0e0918f0a3616f42e18e310af212c2721c1ef1c5703645fe499b835a266c682c755186133f61bc9660980b13fc6174bfb8a7a42924cdc64313350d3e1a7834d08d6397a4cdc99b035a2e660788c2e933738ac0d6855912ea13fc0788d0b1c8639b42628e3f141e2e646028d05133633f429e957e973325d437d8e4911122fecae48b990a7a2e5a736d4e30359390e27f8d13141225d47248d030a8e33625fed25727561de25fdcbfd0a7a2fea71fc34700e6484a71dc23f0cd5266e4cd8c048c170d1c3054e39a30a0a02715c20d03592e7636086c52c65266e0fe8b9c841b03c428d8c2e835b06b4106836313364d3c18a8ce89337266c6734e278dde4e7c962955b0af604ea4cdc99b19ba266c29581ad041a0d8c9a7833d1c4e338c37690652abd389e187820c945f15545174e238dbe44b24cac995292e1812003c0072cc9200600388009c43001c7fd4e0b800e40fa68dc0072bbd344600396628f7b001c3de4d0d800e4eda684c00721a933e6003928099df001cafe47f1800e1fc2674c00726990e56003839499cb001c90d4ce3800e4a6a66fc00724fd0f4e00383d299b7001c7624cd7800e442a2d1c0070b45334e0039536999f001c9024ccd800e3faa65fc00722ed32d600390c698cf001c8af4c63800e561a0b2c00702c931860039566980f001c603435f800e0d7a62fc00729cd3176003951e98b7001c71f4c59800e490a16fc00705bd3006003947297ff001c99d4bf9800e) (ReplayFast.packedGroup 6 0x2fee2848bfaa1331d7c84c49c5867e2712226c64b089915ee3ab857a8ba7174ca484f4580963d129a7c4c326e54d3629e95f8a4e71514939512b8da244aa12ec6d104b948062a29200a6971b349b743878a920e1a85ec54121790c2e01f830aa69318fcac553458a7a516a827c5452b3526363ad898c9e0f0a4478347718e32413a2bac3b90ee111ce239857496e319f45b852d38e2e4b4a07fc67d01fd319ea388c66a677150c6064b9d8d7a2e7299cd08308b14cb6a0793f8a64706d40b7403780de00da98cc4b508b54bb6034805c934314f42a48ac286ef0ddc1ba89a09feb0c84724459382fe18bc2ac95710b263fd401152eb838e155467080cb1e15490e0788559292905de970922f02ee4aca8afc7230e4e0a02891c53f22bd0b368918b6284e709cc1665129a2522bca899c525226534c6921854f1a614b566cd8639168d44ce3af9132a59f1d7c0e69408a59b497c55f4aa981b258c238dc4af15521c6a843c54316512a7e54f8a670a96299254fc54d0a9e302238dc71b095e421c54f52ad81c22442524ca490a9e2cb294dca4b0c722b6a94cc54f15ad4a065aa8509168d48a62848c2aa28335bc2828d94a1ab30fc2878c1c9fd700d42754d9192b244426adcd5b0a1e364278dd3d31a3a15046af4aa5954a43526d4d3a3245135966d485651e3534e67f58d651a71435686a8ab096fb14245be4d239a8e152c6b94ab79a462adc2a58aaa9a4715342a78d22950b2a142a6854b1505291e5238b2b0a9228fa552c54d0a962a927b0c33d1ec144e68a0854d227143ce8798280a4ff1a0c8d6526da4da2a9c2a08ac6a4db153c2a18d32a4bb549c77c524981724e62921cac30a822a92698c5431a61490636a867f2bd148e610a8c34a4631a9c26a4115822a045c1d2521b868e4d5a614c6df0dba30a28d0ca1b23421d3273ec37b1cf94866408919d24171a4c2185049a53e4122902d60905d147f659d86391ae947ce44491e1a71230aa8dcc6ef2371073e63181cf06860e9a8eec4af2cb147260698306a3730c3c18251b5806600d40ba5189980e05d28c2c34313d545de5048579145d45ce06c8006a2df329c33a8b8aa15715543af90aa87ff0ffc81751658d0242328afc54b1a6526be4d78a4aa2932cec2828b46a2832c942a78a40a273152c51f51298c722f5a891c6391bad444628f84e2a093088415082809b17023c05184b29aab595c8244321864218bc8db45ff99de115a2c9c00b0bfe18bcab886d502fe17e436086bb0b252d0694f92d4966b2d0459a85091aa92d0628785051b1618e45a04d6d844241026b3c7272bd935566b38639166d2cd66aa86391669356e6b685091ab544360d39518a217064cb0d50f3a7320a122ffc62f0bfd074604880a103a115ee377837b0af61d42126d20911261ffc44487e706a2571c126913aa1e30d4498e50ed897615ac2a2910d248a492406c80f926c11e9e33887a6841300840078208a1ab153c68e50c7801601e25a7d531169d42b61a293cc83cb4bbc0f24d658a963592083c10706054296ad380791e1542760d983a4915b22b433450998a360734a8750878a822ab2835c08d290d419636b895919a5415eac488aaa0a704640878308a0932cd42848b36a07f563c60a503386f202921b8c36f06e20292815c55709c6155c810c4c319de13aa2ecc5db0d82176467784e494ef29dc2b88a78a0130a04b2682848bcb1b6c29e85652145164e68484e88833066405243218de62c1419084190c7e1bcc3218b470bca1d7c31f830f039a203480f940914962c445978b510e2e19c42a784bf0b262cec28293ca8b2707343af830f203e2c4438b880d14961b2c2c993a48bcb1bcc19094f90c8610642f29252927f15c4b1245e58c7e2d1c365817f0bca292c74b8b3b0aa22d4425f854320122d8c3e385712c4a2c4416b9021127e19cc8f78af2a0431bc40bf862f06960dbc1b8931d014a19bc7365009943233f450445e58c7e408431f85050bca3f9e29f8b509fa315c49b448f9a1ca54322f2d389111220b42f244198de6106458247bda58a122c3c944b18a7a12c220cc6f30c864024190863f168e0c8431f8b5520562cec28481430de21b2c8199669061e4a4c5b187130ad6106481f8b110c430b5c7f34419861e1b5c378817f0c5e03cc07583d308320b6410e88f91fa20e5c25c8620883305fc07980eb07a6147c31789590046439c1f2862709c610641de84850e4a4a3c3de503fac622cbc5a886712ced40ce2a481a709622d42815c6f319fe494a804c3210c7e2d545259009168d409e38b93d6a0130c84379900924a5051e1878146a013142436f86f9111220b431f90092043515c59d50098a1215142f2d25f0bca179c8f54fd18db61bc4ab6862907a21a1427b912326e1362614787d2931f12fc33643218de60c8458248fd8cea4122336c54329890c866c486f302fe18bc336830f039a40241908a192042190a190c66d1b121d7c18781cd203e322c6ca88fd15ae1bcc6e98643039a1d7ca048d431b5e12fc2b887130d96579c190867506962f441a183a48cdb1bcc3218d891fa233f450c8d9502fe18bc504853b0aa2154c6d78d6f1a861c548fc867517a2263c3364fd18de6190c62288fd15ae374c6628d891b2a2d648138daf0ae2589464582d7097e1bc4317902b069624fc8f7866f1b2a)))) (q (q (ReplayFast.packedGroup 6 0x344628f8d109847470c84c4a69984604a45345603983a4b8461a5601836e0724ac855fd9aea355c1ea8ce6a46348c442d55f98846579aafad29f043238e2af6c6190b6e233aaf3c685119d577e39a817503821d82ae1c54f147956fe2888214974f2dec2a78a5095e32e9c57855b58db61c4c893912d11122bc49eb867115cd2bc65788675165929ee53d960eaaeb55d45c1480f901e107403e5589ab122d82ad3c71718f1566e62c8462ab0f175c14695869db7175c1468eda975b36147758bad0a1e35ba7e0c7330e4e146c7e043db811202541ed41ed83da1b1aac3c5d706361b1a76dc31b2b0d254602a80510112025476d41ed83da256218dc9512ce60c6aac9c68d102156466168b4cab1f0dec81945a18b4a317c1bc85a0ab17362c8df4a1d8bae2872ac4d66b1991561e2eb868d1da218748c942b386ea0914159558588560292abec9fd2af9560e4c5813aaafb286c3344b4d8d2a1a4c0524273806609ca1f3c6ed0d1a25843a783e720d92ca65948b4caaef347c33a8bb2aaeb19d4637553faa7e2d621b5c75906d6560a6a4cd490ce23732ab6c32523be55ae1188483884646721b6c7590dda19f43468ee912c21d3c241836d0afd0f9e34685d707cd525ea4b8656a6334c6472455678c8e525a1f3c3e70906575c8c9555f8946170aaaec6711a3d009e1e58026aab719c46375543834e12c2a9fc671165d54de5798675165d2ca629e85471651549eabd8b1aaa471c5438b8b7e959b54245ec49a193422b32a6ec6ed0cfa175c4b096751dd13baea6e8dbe9dcb3b9477553bd84824ef273ec6ef1cf934869938460934734844d148a98d9a22a278bcf171a9545de2929176aa3f19ac332869524ed546635d87430cc9543e33386690bba10c2a86c13d032606543a855098cea352a905c67d16a619ac333800f241553b66df86711a792eae5d594eca79346049e44d938dbe1b746c955058d3e4d9a9d8d09308b12ebe9d8854d0a7e2b1a52aca550a9a150c5d744f389e61162a7fc531282212f46a954fd825214da5d6d4dd0ce62eb2a7dcc8b0ce62e0aa5dcc6f0a9631e252aca550a7e295aa45d48b297553b66a3867517a900c601894c6a797152c9e554eb8bae49ac45986289e53154c33d8f28a9cf01c40114d859b0a2f62a6fc557193153763398bcc8cb3177c32c5485aa9a0b22a39c5d72c2a49dc335535383a24382953c67314b93cce9a984608cb31efc32c805519d93516362947289b735146e844cd90ea136c953885f099939e604780910d3519663df865f0cb202547994d019a02537473c4dc58e2652126b2cd651b89347668e86710ce62e7a6b8c3b307c657526a2c6711a952d4e5a982809a4334846a28d709a3b2ec433a8d1ca99319ec8dd82ab0cc935161e283c91a8934861e383c91a41139629084e50e4a1c32a63c4a50cf641daa62c75b0e194d9e3669366a987186c33353198e2a1c5c64250899a7a143c68f424984925282083c10707413cce2ee8ced21121a6a796c42d23753c5e1e58d789b6b1c5c6464d9f974e2f4433a8d429acb35946da85611b3d37166b28dc49b773e2c80d4d858ce6374231bcd850c6e36ec2b08da49e2319eca504f09885a4672782c05100ae022404b9318881345b4a0944079e2e3c2420384091e213c0e7828f029e2f3c2478b84031e593ca622c9107101d3c4e5aa8495165d3c267898f29080a3cca782cf0507ee3c22a5bc571125552c633d94aaa95f420c93e88cea957155c23054a78aa24232831c57d20c53bbe7778efaa9433b3c3335497a10618644675487885e1992831cceb202d341e05d957485570aac1244cf599da418c76785dd211133b6333866900ae1efa675cced19d633d4683547b85fa046a772cee507ee3b9a8e1c0bf2385497692e8efea78319fc8d64f8b9f164f02a39c6c3077951c68cf927d275151b63229300a81b12546a553c19b1a37242b8940c9f1751eca5b940c896702f425946ab8d9e21d442f83c90bd61aac9534603878a180a750cf8b1d414ec66b085431565448e89194faa6774ec437b501194aa153c5cf4ca1a782153c99d4c17982e153c2a08a56982f294c2a18ba2950f2a1c2a7854114f12a1e635854314e529ae5438ca10a862a0a533cc1714d614fc5334c178a9a150c60b4d5fa022357c2a18ab0a8d32b5c0948dae87a7499c1e98cd299631b7436f8cb0a3e31b7c28491f0a8cf5594b0190d2a8b719c47455453920a394ca1680eb01e6333aa10d42128d950fe37b934b9112222c431934aa577015402892ba80870f0402154338d561362a12ce53169650861018006a81f4b849fcc0d90e894fc602a8051050d201e40380a4950f153c2a08a86a7a7151c89653cd9ae614146cc471b8e3a1c6a566cda70a862b329e4cd570a16339a8cac525288e465425284f2a1f302bc87c53c194ca150453553b794e2150c61a537d81e20cfcaae937d19dd13ce4fe841a8817224442c888f1026165c279840aa6fb0b7411e8339131656727f4c67f26fa3fa29d5c34700e649ca9d1c1ef01b2394a9cec2b917794e6692b93938ef22424305537981ea03b4667536f9ca650b407a80ed120a333a5b2c5491c912b96572897103ee2d9249dc09f127506e63ab81b890a31b4442841318a1e04c254dc73115354d863719600a6a31424a6447718d3a1dc22bac4830ae9) (ReplayFast.packedGroup 6 0x4d046a44b2b868619f4b12805500122d4a587c0ad0be60d0c7558a1313d52c061a1823313d5296e38b8b10938b1b2c5368889138a04c45368c0f07964d2a4e2d2b717c120363388c108f93090452d87c88be73aac40685f31b3e27146c78aff90c22bca4e2ca6d1606367c57345f3815a20347558d9f0be6271457f8861182e2baca918e2295ff20344e28eab1b3e363a4e2ceab1b3e32845278aef15fa1b7c4e24aef83ee2dca573cb73149307dc52749c59942005c57f480d815a3aac406896716b23aac6cf8ca3188a322c96981f517a1259e19e825313d520367558d9f101a259c5878a490e2e44b436f8b4292cf203475580ad188a1bcc3ac83690dde0484a86864f19162f44a3481f51f29203605685f386c6389c090c68d024102b619080ac820354ac89640ad8be60404056862d1b1e2d8a34ccd8f166518b63388d4c8be704047558dd2820318b40568eab02022ce42f995ed15de2cba2f9c0ad0c5a04044068c89272e2d52080c9c50be6259c0808eab037e490c34c8d94938b20347558dbe92cf18b440686db0e2602b47558ae716722c044e2904f12cd2c067558b390db61c4c9e98713224e2224479945b1caa2cda573c80d1d5634e46df8d430db635bc2878e8b2c9236548518441118518b62f981010cfa093caca8edd00a201b4316835f2c9e1b0c3df8137243d2036080880d0be5259e6369397165523ce2a588f28be702b475585f31602259c5738b398ce22bbca9f4967a24e221c81e888910861f9c6518e8b29da19bcb09946328d245d48f6896719392cb61208b710016003c57b86c32b06487a580c36102012bde88e964f08612b9e745967f148d2a96557867121122a9c72e8d1e91e719c49ee45f38ebe02b408083431d56073457385f3274a157c43c834b22f917ce55288f30be62bbe9cb8c6e954b449c44487db154a3a2cb09964b15ad17cea9f85f295cf1d7c0e6838a938b31a49cb8b2491e719c42f9cd8f22723a2a056c0ad189d0e2e187901e857f3ae489640ad9d561bcc9298c1102022bdc2f98ae71d562bbc05682bf0d0a30fc0c38c2a857f1b5c2ac867d07160e7415f9643215a09a433393ef1ad918b612089c5256a2a542428e3c815b19f499b88f30ce23b741a18281051208ec11f806d0c5a1a140568e908c5b57b44ac86d70de62c0459686010bae419437891d10c5a1b1c21782ed05f602940d983a0965b4a7c327830f1f8d18b661e86f10bae18b431491d1210610545ff4af7820217cc573880d9d561bcc4068d6295cf2b9c6088a6d28b52bbe61f813118392b9e5738a258dae2892573ca9f28b63042406c30f101a2b8e32b8e1e944b19f4a5345f39d563112080ceab144a04042f98bab064221846c78af6949f1dc4a82912c8be7313c080ca2506423aac0808ae3245a2cb42f98ae7174a4e5c5bd939f024a2ce22f9ceab165a0c8491685f32d022bba2f9ceab16ce0d146cf8321245a449c44488631caa4e5c0fd93170be603641e394e10d8a293c5ca8b7924f62e5a5b3cb2d06425a0c6cf967e96732e8c8f28ba0965b0c84916912711122cb46cf8b3915ce4e5c0fd8b7b262e0d7442080d91d463b246704b39868a0c849168af3245a449c44488631caa4e5c0fd93170be603641e388ef08ae2e5c5ca8b790d8a49ea596d22d165a2b9c6cf967c965b48b43388b2d122628da596c671245a59f2571c321224e222c365961a949f147cb3441018642449c4448713144a3aac080922d149e2bc459c4a4f864248b46cf9686820304041908b2d224e2224431968a8203293c19091271112218c36d8b6916d62b8c3388b67101a0402527c3212d1a293c916967d1a3b19c468e8e9301c2294a527d6850642449c444871327ae2da45b58a4f0ce23e22512ceab1ba60c8436d87131d565a3cb488d9f144a4cb489656919d560c8436d87131b3e34c4896568f86423aac6cf95b59e363a2a080c10107960bdc2f94b2d95e21c4c8938889165a2ce49168b0296732b9c5718ae90a964f72596cb2d1672152cada568da27256d2b45d2f1183a0f2c608568987963072741c3cb0be52d9e1e58e830be607ec5b356879b1e3a2c5b5854b16d15a1672a8a9ead07291cada56818a8e56d2b3fce8b1b1e29b29fdc51327f559f66c78e8b149e153c5b44a2581e228928f1d1e3245d59ee15883a6acef3c4c59052318a9614441e29230abeb0d04a1c5557a1222002824c06d2aad34eeafa90488d631a143584d279a4e142469d56758cea34ca932cc6f1822519c5534bc98e2a2f22771c58522f23b8a918c6cb2462222437a869d24c948c64169230ace712ec42847538cca59cc3a950e9814643a2b37c21d06194de6360937929c148fe360923eacc721049cf929f2cc559ae3de92c522c615fab34c30f01e206fc09156658ab2002c07a9212a15b156485650c7a18e2a5a852c1c70aaa0d148525663a22e0c0ab30c3eb0c5959661b49656a4a30b649284787868a0c3c3c352eb8d024a3254bc1c70aaa4bac54b4ce5861e3392b2bc1cd061e0e82b22d6010f2558ce10c94a0ac4f19d45ed56258ebe0da43c987bd0af6073c5a64ce386d21bbc67148b98eb222e2af6c5471d154e462e895ed2721587e33a8e8aac37583c61a87fb182148e691c8c1cac2b3924b07cb730cea304272ec0e12596397437a45c1839a17025f1d2b717c5)) (q (ReplayFast.packedGroup 6 0x363c2c5867d03fe1c5c0d68a471c921a6471384ff0e4a03642738d2707763ba22c6cc711a822b4c38b881b1a59162e4308767174a2dec2a4871710362e8228acbe114da303c38b881b181512be8938e8b1112224c5368a8914f61f6c3f387ff06a2519c2c58aa2846b005c0808aa7002e02b47558ca729da518caa18d28820308d404280170642040428a8b2d095d145600b8085046a04042a883210a2a16346c78a3f0c7e07fc38b90870d3339245198e2683ff2a1c0ff871518d518fe00b8085046a040434c858d86422f8438b8c0b1942388a28ac321095f304443083c197421b7c5d141019d560a2c7558ea306420f0437b8889110e1f6cb09810121a50f068728d4c846b08d41e08b2d064235b21e0c321046a3a2c00b80ad14d6449c44987ff11121f9c3ed9264846b3aac11a828b965a367a11ac017010a0c8489388930ffe22243f387db015a499489388890fb6221c36d8bed18a64374080d12101b2178c42884b908ad021611a8aaf002e0c847558085207e040416b837323de18fa080c235155e005c19081010d3e14541e08c09181e27149314101846a0c847558aa51d45021611a8aaf002e0c840568eab0db6449c74588930ce61ffc145912711261ffc44487e70fb6021408084af28ce31a467f8c6c895f303cb058be08783363c71380e1164908d600b82350782150c2a68d18878312bc54e4235802e0c84755823507820b5c2c6863f9b3e1d9c31f88611c4e03845cf463f8c7e2bea3b3cbe314c916365b8921f23de002c9b543c186420f0434f85150b1a389c0708c690e2e44b436f8d168b1b30245f0871723f2302a28aca7314ca2a7438b8e2709a639221e0c321154e3a8c68f8c6f1a9a4394070858c846b005c19080ad1d561b6c74591270ce6224c3ff823505170b5c14583c107ce2bc468e8b6887cf47bc411824e878f038417485e927090f0664f8bed01c23a4c58a428b815a2a0c52991ef049e0d2c15a8776846b0c8489388930ffe22243f387db1d1619cc00b80ad010a4994080cc9f17da47546294085a24e224c3ff88890fb62a0c5398a65227654f485b9397224202bc3ea4017a4da040433883210d3e08d475583c700fa0a2c71380d911de21846c78085165a29741e08017034e2f1c2588aea802f2edc5e186df002d0f060568b8a857f1b7c615428b8ce20c845278085165a30d438a912d15de2a12080c10105160c8433888611b1e021411a837305ae1a7c1e591ef15d10a2e54f867106425a2434f4235846a15042a78ac6846b02141908235064219c459688611d162f2452842358ce23a2c15f8715187104062a785410a962ab2042c671146e363c042854f0a822912042c1010ce228dc6c7891306423aac34f8e2707960f1c1e080d900fa021447782350e2e06b48968e490dbe13fc27584e70e4a1ccc36083e724162af46c08231184908d61908d8f03fe1c5458641ff8dae389c06c912d1c9244ac36f84ff09d6139c39286c529ba31fa042c3211c4e27440f981ff04961b2c5858717225a1c7c72487ed1032290406d80850642296a042c6df0b1214546c3883f0252444c3b38e4d010a08d2080ca37064219c453189d103e6363c489824b0202153c2a0854b051623340d68acb158a42dc1a88231111a1a149f74a618bae334a468d0b706a239da466c54f14750a2e55b8a75119a234436d90b706a258843bb828b046a21e444680af222611dc0be914c820319c46c783211d16321c0804a3799420c844898a370cfa19c43658a610e2e44b438f86a30dbe1fb4614933d046229a41924a6197ce0c8489686df17c928de3388a6119421c5c74582be922719c419089131b1e32843388d8f15cd244e1908eab160621844898a3715f21c5c60b86710d3e389c72483c701b213fc03e88ef09d61c941f38bba95f30c8443086711d562e9c34f8e27078e036403e88ef26322df45c04a37864221843388e3d0d3e0f2c5744913864219c443089130e2e29442a78a3694a321847458bc12259244e5288913170d2a1636f8afc94c329844898bea94c702b454286710642363c5318bdf0a9e1c5c89686df17dd2a1654280ad16121c5c19095c30ce23a2c34f8e49225a0f1c27f86df15f2389c06c84eb196232dc64b87250aa20f9a542c0ad150a19c4190869f07962c5a72cc67114930f2c34f463f8c7e2da472c8a4892f725ec8bb4edd8462400a34fc6cb287e1a7c34e92bc9747218460b801717453ae61e38e5092df07f44b74be390c2294a4e2caaf0d9622244e28be29d4720346224bbb90c2548c895912d0dbe2eea72cc6730ce22da271fc0e11c4d38f6808854b0a9a294a713ce590d3a1aa49ad4d6da24e3a2c4448c172b9232826a4c6ed2b0d34e62ef95ce90ef0d1c43b4b018cf22c0261ec5db24a10a362eb828c97ff1c8ca8c4bab8dae537a2bac6c10ae92e5e2ee8f2c8a3b130c873444d889a14725cac6e321d92de629f94d896d7155499141cf8112073a5b3d20d19b92d4ea3791889673156c71f414f8a86053a595c6cf29a12c3e1b491b8932b26549cf4b01814659422f9c6e3248d02b6056875906d20c84ad885f294b7355472445f3815a3aac2f98b0f2a7e2cac5238b0114b644b459bc6df168d2cae0568b2b0be52c3e05687930be63aac5878b01166e363c05685f3068625544f54b37901a584c34681fb05a2) (q (ReplayFast.packedGroup 6 0x331456b81a71b7d2ec65d893b9183514be77b8efd0a5e3a02527c321149d3a6674c83fb1d35433e2849354955f080433f8557155e33bca1250c7a33a2c0493b449d9d561744a23867f2baa46744678091093e29a422d80330939429684183f108b142760fe91aea1131b5480850758da24e2a4ccc5171fc909f6019899920ea09f42c0508784ce081a834c889110e210c81e86b0a0af186493e4b41a53e58cc5a0504f865a49a2228c44f08a141265d982b91955411e1da91a0a07f2d1c819d39d196528763468a1ca05f028c8b35023a64e10c280fc95909cd404633f90469fa71baca624fc7807e3bd265fd5db197d3f0607a80368d3711fc34d4f95a5420ba2799c72525493cb626f841a8f1b122c3c64edf8642223275fc6450e153a4e5ac82b917a139de2a6902e9c9b069caa84a6f8baa35045374e4198be38f603590769c4708f461e4a1b8c8e27f45328a1b119d36d62ea855901e25082667c6810bfa41246674909850e24241444db1803e2ce26cec0d91c61360694f9541066535c619086369adb33c468191091a29354e1018eaa8bab1a042ea82010bf935063608bcb12b1349e91790cf25c134663698d189a3b47243634d198eaa227a68bc5510a3625642714cf994ba2ef45b98cf58a9a4ab2671c0f11b59334e99c8ee4996f40ecace845699631d5c33f8101193f12a48714c9793fa0fc458e45bb8abe16ea643c679215531fe0f78eaa98db1744a5045d38ba61754a484c698a0e19d424a8b708ba7174c6778e7098c30d146714bf78d9e1b445fb4c53aa0617e2620c4810fe130e60ed8b409853175c45994c2984b156c8c64c1fa1ae1d7460f83a4981f2b646078c48983f043c48a4c0f81c235ca604c6cf0da2306a600d54d19e92fbe582864f1fa52fb62bd8ce3039a1ccc6a8913297d704945f2c33f28752f8e16286430cae3f4a3d3c6cd0f4d252e12091ef070e0d2c489c8b10e7d21be1a88565122604a4aa945c585a21b8c2a48713025212fc89295a30d0a2114424886f0fda17144a54be1acc61bc43104a6b8ce629aa5efc68d0d152f261a18ce2899b1b342664bc385722dca5e0cbc122062bca5e0c1f703fa2c0a5ddcf3309592ede3398af283cb1bac36981e506052e9e391873107552e966ce90c897471ef42bf92c4974303d4a7047a5885e1e92250c67b0856128422c45198a32435a5cfc34506ce42725c3cadd0a8636da013c6cd0a96009a5c0c42d0c2d2cb63398b2c95730b5c1ae8ab9203d2df61a281bf14a52dee6788c031a2a109c54c4b718e26526a4d1c4ad0a56268a5b4d057276921a616b91ee8bd721a42f54b2d83fa4d9a573c033212517c68418460899b133435286a725ce17c2434c6a715ce21a258fc495242d2c5e6208e41183d268e4d18cdd161a408a58ac52121ad2c366e3940d1a252c2e2ab93b1295529ae3898a6a961305148a34a6b83fa29aa57ccc3f17d22be46154afb885622b2535c6cd14d52be638b91f095e319cca15496f8ce625ba572c5e115c92bbe739926a85930b24834942884eb1a0c13a801695d30154028828495cf20cc9e345a18af61bbc2d04ad380da5992565c0712cb92b16029805500a24a2c1434abda7de19ac3479548956f028c1589660955f155c5cb842d04de1182556c35d0f6d2a962aa81c122f52a8e0788cf8953f0d0433d940110362a7633d842d16392a263ed87e714812a1e2ad93fe805300a4054c0a923452a162168c00950710b40114a7580e619ec2ad860b0ef208ec8df846294e7046408b925694db129c8714a6b90e6502c9b34a698cf610ac23f8b1c94cb0f946b84a6381ea52e24cec9591339296e5228d0894af09dc93582470045294e07794b894a310ac1af4a478cf649ac33282452b0929160108ede9483434ca5a900c9037206c6304a3fa14a431c8754a37882e138a519c2070159271633d8b4d163d244e09492b286ef19ec19f82412b2a01c40358b9700a20b7c633937706ee2d342158668919b08c499e483f83de0f9a411d59507ce01c416f481b848e319a3eac67316e51d9e3428ebe8d6345d435893068e7b1cf429e8543159d1cf66d58549158d1a7e34f853d0a86296234fcbc30a92295a34cc2410e7916361e495be8a2b3a8c52740179d56005c6a1828b9d56005c2c6828b19460c8434c85148c7f14246df458d9d56005c94c8eab002e0c84145858d0c7e1a6636f912d0e2a36ba31fc321184e389c06c80e12af2354a2c6c32115761b7c896871515850f0616e8d3885173aac1458eab002e0f041908ad70a2a1b7c37b88891086322ca7695a328c5145600b8eab1b290f06755828b1d56005c1e08c8b06421c7433780171d56145456b858d0eae005447c8a131b2a1bdc08094691b5e222425f88430a66157c7e0458d9892366416886df26b61bdc06c888908ae1f9c4218db109721b040948537064a108c118866a87831b6c19086f70782005c755858d0c7e162c751463f9d56005c645458d910e40f455d8a7d1fa22b0a2c5c88911261f6c3f387ff28cd145675580170e3a12be379914127350f060568eab002e33121ddc7131b6908d616b83e683ff1d5c08041ad8eae1bbc8bb808f020315ec3778b4d0e9a4ca42bc9032810b0f2c26c40178642005c0808861046a021459683c08203005c6084085815a005c0808085046a0c8425785150b1a) (ReplayFast.packedGroup 6 0x108c29c497581c625d42c480411a26449c44987ff13522694446887922620e0c148847702fa43e24cac6851dbd25d60208d13224e224c3ff8d031112252c6018b210daa01041bf87370ec2221c81e87db01c62a64689897517361a041a38cfb0aca4da463282d7076e2de4673497580820dfc39b87611a26038c54c86cb03ea0ae46799559289e0d2c63282cf0682572c1998cd919f608c4826494b8082344c07186991531038e0718c02919b08041018d1681c71d8c0208d130286038c00b81ef151e1b2c4ba88cd11e71c7c9e1912c919b0104689814301c6005c0f7876311e61b5c66c89ab0cde19c433a8d0b1736080410185d11a82252c54886ef18ca1b1c67d8c5d025255c476b88cd0ca9252e66c8675173619c468580411a2634540cd8c650eef0b5c69240e38082344c07187768ec701041908d1281c70104689832101c6342c2ab80411a263aac0f7876309fe13ac67880d90dbe3e523b1c0411a26038c685876306963aac0f78cfb236e19fc37d9419111203643ed8fe526e60b8c35e86c519e2146caa286a30caa340c30d91d10846433a479c0411a261dde19080411a26339c2a68776916343148694777a79239723b1c7631a2a038c68585d1028650b4a4881ef0c5e33ec3bb887b18c91dde36a80411a262a445cd899519e2326c36f94ad0eed1d8e0718d0b0ba2010468994910c5e33ec3b188788f330c840cd81ef285903e62e892db0daa0cfc12091f7223a3c2463382df164e487c4c5903b14c1038e0208d130bc201f41908d15224e221c81e80e31a0603e486f8cfb0ec715c467840f992ea01042f0807d1a263454190912711123bdc673886117360d2c51288690ec5038e02085e100fa344c68a8321224e221c81e88611736266c1a5886911e50106601876d1a0603e40208d0b01c6345459081fb0f3226046788c652a761cfa3ccc0411a161e6454c8c03164207ec0718d150eda340c07c89751936252c0ce8cf10e7e22ac45887db0f4e1ffc1748cd919e6036455c494b81c634543b68d0301f228a41c247998286038c3b68d0301f22dec3b68d0301f2010468586cd01c634544ba852121ae30c464d8723034e18145c98a0f19e2319416b894a81f30d2c3cc8c6501c60b5c37580411a1626ac4ba83130eda1edc1838d0319e203e4386870f0e4e18bc19981e3172a339c8158c0319b219c42a38b90972b340c678850120c503e60718d150ad61b8c07c80411a1625d427f8521021e042c67385450976300c27c93cb1072336477b93d715322ae692b8b9a93031bac3ae83111572435a3ccc34b01c634541a88c9b18061d743b68d032b622c543cc8cf080830c4c375876d1a0601041a58cf11302326c3ae95b121ae2c546018a991572339c070859d18c926063b68d0301c63454678856b0dc601041a586eb062626a44d2897506a20d4c1aa8c6505ae1edc18380f9172a13fc2908ce70d9e12ec2a284f929e620e441d882d10b6215c92f93630b2e27642208980972b1c34a2c8d668ec7326c1a88c64808339ac0718d150eda340c4d489a512ea33c4371873f11561f6c416804119360d7486b95dd162a300c5fb8c6509fe343c5908ce705a207e425d8d6d0a8a497cacf885b10fe17cc22087628083038c68a876d1a0633c4375831300821c3461884ff172a339a020c0e31a2a1db46818cf10e7e22bc42c88ab108620b42b587250e4e3afc67385011d6e55ec0ce8a99008233ea75fc0e31a2a1db46818cf10e7e22c43ff89ab16420e1467981a7173636d454c4b7b96f6339a735c76d1a060c4c0718d1519e215ac2be9006999f1ba475f4a298fee40f44cdc73f19e1038e60180e318ca28a464d876d133528a637383111c15266e68180e318ca0b5c1b986e70eaa30c41898ce7133622741838a99021e042c735479999ce28a454c40e398061d54375807d06263afc687889d09fe33c43cc8ce70eda340c59089ab0b3a038c07080dd1532051c781953122422e6c0f78681068e34ec7fd8cce9e071b9425d85450d9e26a44d289750fb21f843f190bb10a220cc38f925f0ec610ec6568cfa98c30c446304eed8eaa004a5c9ccf10e771cecade469980fa34546858c030db60c8437b88890d32343c2e38f0f1dda336234cc07d0642345436d86f71112342c6018e9b173626ac2eb869919b201cc78181ef03364d7c63280d910d2593cb208b9324ad23ce632939716411a66685807d1a2a3a6c5cd867d06421b6c37b8887207a222477688f318ca1a6443448f39a1625d403e88f319ce19f468a88d10f4e326c5128d029ddb19c47764f0f9a1601f468a8c031d362e6c1908f0303de066c9a0935f18ca0b3c06c91ef06de21da781c07300fa345436d8d0b18065654632934916413bde41687db1f120f1e2a683c69dcf07bc05647c9aa2e1f22772c8891d8f07bc4a44e9b864248b267ed26120952ade1568ab68b733a4c662457597823652138c6c50d7a59ba0c7cbc705722d420b0ca190af633f405240b58a2e154436b875721ce12947878fe51932531c36285b9031e00c48ec8161069202d48ae827112b215d49d0962e9c8b1ffc3f187ed28cd2fc67818e571dca04641c08e4497130cfc12091aa8efb080c1008022818303043be4ae59dce3c841138ec68f030fdc3c0880510120eb475d83cf0c0257da4b8cae512e22fc40fa8b889d03)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20dc42c87ff09ae39341c280b3051e021c3b2908b07ee0302497c92f185526661908c4c925f1c9c392892f033a03c40b7812523ca30d2497c4b1186924a60d391fb0df60d2cb1488908f870dcc16b938c8f53173c33c959324ee17f23b4c34325be27aa27dc553259e2b8c84640c1818213ea31fc4bd281d182e2ad834700e62ab430545ef8dba4cec30845bb958231321e6c06d05090f0eac68f00857f0d4476f4265a49e21ac3f182e30d5255fa0fbc54b149105de57e81f716d90316132814b040e0b1406285b917a233145ac8c4503ea2fbc5f18e0f0de205dc37d90c101fa3f3c44782cf069655143e28f5c82ef2f440bb8d951b5e1b7c37b912d0a821bf20bbca131b3e05dc6e991410aae36540d6863e82ef367c27f8bd103ea284c68d913f29f6084416b8d3920564502062c2650296081c1628bc10f860afc5c580c50cae01045f18fd902ee3f7c2858bbc82ef04647da894d07020bc47ed40c596e627446cf866f1caa2dec444889110c61f6c416884326be216499f82e301b253ec35686af059e031416985ef005e0f345ed85bb2c622f34494892d17662eb41e187690f5205dc5e345bb81b22de4252899908b22ecc2118bc701c214c42dd8a5c879b00bc3388d9f0cde24bc1e68eeb16f206b21e6c3f5125224b45de8b81079a0eb49a88bc697030dcc444882d125e33e4afa8a6d068253bc9008247169a09dc66d4b7b8dee1b7c5de42bf829609943e18bc116f62fcc5e18b81057e1bda5c0c88f0f8a08ba5bdc14b04ca21825bcc5530aaa005a3e1caff16050996190814b97b20b14ac4820706562f8c3e192531c1e36143dc94f902962e1ca2b94f082972d8438f904b27ca4b4c3ff87d10fc608c41a58c91227a099417482d702960ccc1a08adc8f870cac6e88bd92b1231345b095c90f8608ba141c64f0505182618986088f2b1d643ca49b38e621c8c4d98ba696cf12540204b17a1aa2c5a52dd2b914b52d6e36987552b952c8687791db098d1bf615c81f50e3a222444987cb0fb61bf41324af58daa3092556c173046249d2514c2d10df64b948608a2911252a2686987d9222a0b441a3860b0ef208c415a83251e1a04940ce8ec490030c8443c4743833a2a22177c6eb05dd1bfe0cb905e8dfb513c17482d50ffe33cc89e817b1d9615140c243998a064d721b3cbf51002596a0e1ce8f1899047e1b383a681ab0d1c55680d501d20e6206ad5171b620d1c2ad807302e6062c616811f0ba21b5464c9517038603543b0921324d2035c363874317fe277c2158c06823f30b42ad86d5068e32640e180730d02240c2d780ff261208ec0da40d5868e156c0398173185a1b5464c85d115ea034406b80d50d8e1bfc37e811e95eb070c3be939295731d7cad841c3868e070c556d2571d8a032c1ccceab185a2e043be41c38ab61a0436a8399038606cc982823b0c2e335c51c40f9aa2e03e254cd47d0fb242ec88a91df2ad647b2547d54d21e528a60f787ff1c5521963928723068e019c6ac8e308f371e6c06c90d30fb21f6c88a87f910ca465a3cdc55b00e60d1c92b8173033a1e6a507c35100e6283c3fc87db0fce434c908900c941f54f489d819d056a3b143bc81251d091c2636787089357316451c49a9906650ca4d2c6d5190d268e2b0853d110649bc423819d29ad120e11884830a6d266e36892b692eb469c739491fa1de3aaa420c4bd0a7e4e24444882d10864fe448847638ad64c349da441988fa106234cc6cd1811188666e852b2c790ee6b138d4c85f3070c052427b84f619e42e885fd1082091c4ba836106ba1d8c19e81bf040909ee1dc833d1082091c16b8d8106ba3a1c13d8361040e02b433d8841048e0b5c476939f06ba034431082f917c2247c5be8a828c430ee419e8841048e0b5c6c093de84f70ee41b0898104f61b54582864f040e3854195c69915e908168da820484f725d4420824506c20d7419e830f13361cd4310939f067a0b5c47689eb06ba0c3c1958361108209144cd891f04f60ee44fe82471b0241047f1830313023b241638d07017e252c71686370216405c20d8b6693370c3c1ae899a923f0d7419e8841048e0b5c1dc8d81061e410447689eb06c257548b68621923e2f821dcc9751082091416b8361273e0d7419e89810de2175c1878aad0c420cac18395b1026e247c0df87230e423b2416380bf0d8e42b471684c70216446c1dc83b508c23aac20d80ad134503d607a89588d331a64623940716e9266e3919493058e07241c5497586ba1c94ad8894b86ba1d8e1878be08d332d6c6238bd281c70d1436a8759184901063b180411a26300c0718c650d3207bc89087e3112657fc37b46998d323454755807c81c7038c54c83410d32345403e86d5129619e4481494b8d3234540718a990082344c67d83412876049468191e519e11a660718a990082344c34c894b1936010468991271116038c54c86cb0daa25d466c899b215619bc3fd8cfa933725d466c8c030082344c89388890fb63aac0f7912118ca038c54c8d030a8e545cb0f8b9a92eb252c64d8c030082344c89388890fb63aac0f7912118ca1b540718a990ab619fcad98d030cfe22243ed80411a26174467d921d20d1252e0208d13224e221c81e88891086252c4ba834b01c62a641a88c6505ae239c0928cfb0082344c67884bf289a14e63428739119e) (ReplayFast.packedGroup 6 0x108c627809917d203ec36a846f0b5e358c07f855517e608c41a38eab04de0c848939621111206743f38171024a489a2d7cc4f0db602645f48c3500623074538812923be2114445828f86421bda04ccc3501f6174404c91f70d0a0a3c62785158642541c748428f9522026607d867900621b54365828f0682145448190d523c2222c04c8af52c35026636580992c3514560188c1d22a60a3c1a080fb0cf21b54627846f0aaa1cd48558bf30ba200c460e8c350a7e25549048e4b1112224cb07882d10861ffcb0180d91d56327c28a819d0b6a16bc1c28b1d1ad653d41a58a848a2b0d048da816f024a04dc09a91df14ae25d42118a692ba911be07d85d10cf230d40188c1d187e43540329208851f00c460e9153064200c460e8c350a7e03ec36586fb1126222c3ff851517e6586c1478c4f08de30aa2c6ccf316050a3e5b9828f227a2c0a28ac0fb0062145460e8c350a7e1c5436a875f067a4044b0a451594e203ec2e886790062307461a853f097a1b2c61f90d523c22224448888b00ca210c42c961b189e0264755892f17e60cf41b188d30846233c8ce9601074e4544754845a82c31b548b240fb988a30ac0188c1d0a0a4e24444882d22fe304444888591086255461a87150b1a14fc02093d716e621043418697187e154c25281ad08b2313c211932481834b3c0204065897a41a2018c0311822019461f854702c2005c0f783210182145462240c1986a00c42dd8b0300ca030402080fb1896588c44486dd0642304461f85470d961c546158bfb219e10dc42d40c1986a019461f803118220c8428986fb1122216406093fa8b7716ec38a8c348b7700c4b0783211822019461f854723e230aa0b0c321006230440328c3f0a8e0584b078af902c201941a08031182230fc2a3960f1d161d9462743b1a9a630d20b0c95502c236d462241619856019461f8509271222240188c1128ae4c4c6014065806215440328c451d46338c6088a71002e153c0f78a4e80cb05840329515043719e4987416198961b740188c11186a1c542a0816100ca00c44aa951514de0c84b07912c82c300c460885410e2a1bcc62586dd1d4616ec8964065986a00c460887150a82019462786db02c23a8c9fe416180ca313c904888b00623aac3658955119a586a032c0311822150438a85510dae1d5c8728c2b097e019453880170df24ff4444866f2c1e3a8c421918f23fe1762032c5510eae439401886cb0df2222c0328c452436586a032c03118221b2c40687fa80631bcc2df80310cf6019404c88b92bca0312032c67b006216fc6228c4f00ca30fc9148161068a09ec1908be9224e22244438891186a40f442c853d0bca45d49179027091e1a140ce8b73153a5004762964324ae032ca924161989e019461f9229006216fc62286d70de62fcc3b095e52b961f544538be880cb255401886f30cf61b5c8558999186a01948938887106e40f42df8bf3185605847e88571094a2fa443c834b153d05866158c0317e61bcc7e8944d247a2fa43428c4b0ed60312032c03128ae5452018c789187e00c43e3851b0a3900c63c48c3f12aa16fc62288f918564edc61a83210062545410d86f518962224421897b00ca01c40b087d50762313a4bdc67b12aa52c483b8423095250440b08571189d00c628b80311fc9086e2df8c450b8e30d43c48c3f185612fc47c871506421b2c10d47c78b7e311461a8789187e30ac25f88f90e2a0c8436587c71896171c4bd821b980654541ea86f51112221c43f883726ea4d842af8c4f258a086c5f9497b8cf6155c252851709e51f1e4aa8c5d0f1230fc47c8c2b0cf630d419085570bae419479b821d12f61294a468459085628243e38c4f00ea15c4af7964292f71bc461583212a2a287437a8c4f22b2221a488c3d52ac51e2661a832124521bec444889110862164615869794e226b4ad181a717d209ec5f945bf8b7e083461583210aae1b5c37989551d5646dc9db851b1b5a03cc55790e72236453c8ca86c52a2a195476d8c4f08de3b322ecce2f17d2108ca7e45bf985630fc61a85a18dbe0c845fd90cf091e108c853446f910e40f44448843186a15c425f944d2bf214c215dcb4b1a820aea1d8d3b706423a2a147c21b14ce3074538809912aa06740d38c3f0aa64394a048c2b279212ec37c8889105a210c488814507620a3c2d085be876316f4147d2c31869086e04c89550aae284c61f8c2b051e067428d8a210372502428e85bd205612a48c58c5f1806545461a855f097e16a41ea8c4b0d2e176410d9192851f1bbc9db828e8577146c873428f942630fc2ab837f01322554147951512f602d2147ca13187e30ac8728a71013210cc4a789530df2452c444889310861ffc1c2834b051e1d442af8c350e2a12fca0893fd0a6616a423783b10cde04a409391ad17d20cfc5b982bb0f11284e5388549034e30ac04c95c10fba224c2af87ff070a0d2c9c340998eae1d6461f8bf324520c8437d889110b20264538892faaf630ac2b08c3481331d5c61f892f01311d96a1d94d5186902663ab90d523e6307461a84bd0e2a02643ab90d5291630fc391882d108618fc5b993d7188a46dc31786fb112221649a680c18ac230aa04cc75721aa3074a45875917e630fc219894f12a629c40d38c2b0dbe570425d80990fba452c44488871122224c2b4856d105a)) (q (ReplayFast.packedGroup 6 0x24343b6851b16c228bc87283210abe42e21b3c38b167609345b1857b0246292c5a885430e2a1db465b8b6106ce4394190912c86cf1d5c9c7857906e615ec37793db17ca0d9c0e58a21095254da1c5cb030246292c5a38e9712a906ae07084bd025219b40d58e64849b048c5258b510a860e2c58d824d162204a41a894bd168d09360918a4b16a2150c1c582d70eda2d8445c8b47110e40f444488430ae212fc93d944d0a620cfc342842303ef233c062412388fa2d8c106876d16c21b6c0918b0301b20c849ad90dd16220d0416784cb1675048e0fb81c1049a1494091424d968e07dc3b68b610082083459d847d16c60c8445c8889105a4bdc597824d0cae3bfa126cb030eda2d84106847d16c60354126447d8aaa24343ab81c109f611f459d85170b8612ac0ff447d83ee13ec23e8b61160643945a381c116a21c543ab85550a7e14149c1866f0a4a502455285bd1c3a54dc1a3858089f72d443ab804109f62d848728b030a322cec29f85110df222245a387db105a3ad497b8b59165e3fa4a2281ef22422c4228cc38b09f62d8487286cb00822d443ab8b470a161be4444888b0fb6146433787fb165e1a0c33f80c48a332c0c1db93371622233406244fb83ee49c223ec523113907de27d8b0308fa0e2c0fb820d121a1bcc062824d19622d8a126c67f06422bcc59d838b163622e4443824d16220d0416b84cb96a23edc5a3424da07a1b6c86e824d11a2132c428447d841a2cec59781f72a6e155423e84fb86262d8223ec54b121a0c84745923116c606b402041f78aaa0d1c1898b61064207dc36a80d50d02463c5818eab16c607bc0cd8777162107de1898b610642083459d8b5908fa2cbca9f81f688fb0c4c5b08321041a2c0c039838b16c20d1c2aa81c102ea036453a81ef229250621c5c38b160614641068b3a87171db45b0847d00822c0c28c8b3b0a362d1c285838b002e514c32b8643061e40621c5c47d00822d1c2858b03039a1d7c0f784fb16c6571c1c58b1089f72c0c28c8b3b2132146c2a881cd121a06e46a8447d9606146459d93a5213211f428d855109f6292c48692cf09562cbc00b854f03de3fac6c8802103ba3d849698b108a3314644aac76d16c114662649149135e155427d892f0ebe1db45b0851916b21b5433c89a52636292c8d88b10929f0f14020451989f614641908afe8a330c84486962516c63f9c74544fb8cde255428c8b592a7e2edcad08b6106420c3c27d451996a22554337875f0daa4c6c58890ab12f62d8c525894f092e2d8428c8b3a92f725540b0866f0daa42aca9b85d114961d7c98d8b110e3a2d445a38129097e50b40f7951f22421eee21187bb0fb125562aa85510aa6292c59d953f16a254dc24b83611621253e0b095370ba21e62497c71516a109669b28b4684af152412b82592861210618a884091f319e41db48f38d9623ca466cc7f224122e61909126914f1dfc09d489786222f223e4c34306c61f2231fc82d108618fa43cc36927651e56755865089431a343768795094121063ae92b0907b174433c800f1796486475592772a3e2036051843085931c9c39282c88fab1b549ac478d99be575c3c647c7959239843e38cc9286a31323e3c7130e2e376c5488c908f530ba43f18893166e1bda3cbd66d16c51e2e8179137017e46fc5fc93e88f133dec3838f848ef7155ca1247759bb60d4466447659c9e010237ac34312ad0a2e219828a8d2f43bca2445e5993e07fa2ecd54d230516fe1e28cf08b77153c2d7c67510e51636877914f0ee9125e0948a9888df43bc218446d970a2f741a88b8c88cf0dc49ed43d9960e2d745ea81f518910cae1958e1087630d7c5bb42b786563f6212dc7350d720cca11cc54d1cb905c639686c6825b377c6f38a151bf504ae11c89aa820339cc3b540fda92224149bc40e58dc615ac25d85010e261b3c9c0849716e2220c6e2877b02f602c441e846d053a289c27c40998dca0f647444031929e254c3658031183a30d438a84bd0a7e02645f4846f17e6040461f90d523c2222444888930f5e20b4421885b10b21ffc91c960302e2096c07e81a901ca158c29884670b2d0396096812b005e1e2c3cb80e4835306a44f6955081fb00c408090d508de0c8404c8bf317d20d3407e82b71605096e08083b1187d05c6094957b034e479c8ef85630ace0e141c4834d04b6225a080c031183a454c0b890e50eae026407d85d10cf22fa40188c1d186a14fc38a89550df24ff4444882d108648e4755858d14e204a48ef8423087604042bd951f1822023c720458d81f600c40b890e50df222244168eab2c0603644218c350e2a026460e853f27fa1d5c33c86d5120607041a38e2f1856583c211941123be157c09295e108a605aa28ac8450fd255b2237c0fb013205c423784a10ba219e40188c1d186a14fc25e94751d56547c21192c50abe14c4422888b22a61bea250c36b0f5111be0b889552c4a05c404c8be9186a03ec61f846f01c629c409494d288df00c41a180fb02e21d649ab855d028e05c604c8171189e1b6c5f48031183a30d429f871501f61b5433c85d108de14541a88bf30642269489685af2c1e108c2a984a129925754a44931e8a2b313c23780fb0cf205c45b986d506423b7c89386851126233c3ff84230b5e42ac2c68bf282e3313c61a80fb02e2233c342851482e3) (q (ReplayFast.packedGroup 6 0x3640918b551636069c2a4941502a60164737812502922bcc19f8241243e565419b82cf03de551a0a4c02d010a2c0c58d812316aa292c0d3854901b224bc12e4085810a05243aa86d3081e2c441a0802d2876056c54d873482930d3c5b0408582922d8c24a953f16b21c4c0918b29165e00b406c8b030da2430c44186af106602140e8449596c61c4c0918149165200b406c8b030da21254a9b88732162139663f82e8892b103ca8b8b10881f048c0a48b29005a0364581871705a2103c58d90d321861f64a9f9537222a12545b18edd01fd12561a78b610292048c594802d01b22c0c168871716aa430ca9b953f1dda1302207cb0302460524597802d01b22d541a280f1167601fc5b08841062a0d2c5a38501248a26ec5b18831113a427c40985290c5e01041e28f13081d05260918b55160600b406c814901e22cec24a8b1089832cec24ac59d168d052601680d90246052459d834f16c22d6c5b182d7092a1bac5aa8313168e15ac922834b0afa0c1c0859016892b048c5aa8501168d0d3e581802d01b2048c5aa807f03a303c459d414981e200b60138149005a07441a794e10d82130c57b440b8e462424716434f968e048c5aa802d02920744a9b8341004e2c0c3688b510ab21c5460289a283a300b40a48341004e156436b8b030da2048c5aa95cb16a21c540e88b6122022d6c5a3804116c612fc28389a3069e2edc5ac8e710e0213aa1a7d25700e606740b98125252d07460918b5502922d4429e8b030e8a0c840e88b5912de2bcc92b819d09622d1a0e8c12316a2009c5aa85a1168d052601682d702922d8419081231496009c5aa8b5103a258c43a280410df62d1c44891e50ac22164a13865883a32d4438a81231606292c5aa8549002e25ec0f788f28293292c016802702462d544c086eb05ae2c6c0d3852118620c4c7bf889d0e4e139481d8339066a0aa42be8f8b1efa3efc7d3814903a22c8c7b1402d96a2048c5aa8027069e2d8458885e314962d1c2b0840b005a2ca4597871716061b4429084c1008212b424a90370fde15f4a9f8eed2a6d178e581812316aa04a429090d718622c6c3aa8b4516c5102e27f840b008213060138b51098230bc52544c1805a0d3c5b08027089a54fc0918b2916221c5c58186d116aa226485d95a3168d102e0918b550a0e2d1a1a7c02d16221d140918b2916060c8438b8e490df654fc093c8891d8e3aaa016cb110e2e009c36b8b0302462d5448589070aae049c5b083210e8a1bec9728889110e22443ed87e710b20d3c89081ef005a394c5ac81f3178224c43058b6314961b6c2a48b6501b6178c2f4963110a22d1c020840b0982061c76a8993093256e414e819f21f50d3e013812716c21d141908b0316220b4458d90c103de0d3c4ccce5301890d3e09186fb11261ffc448885916222c0c5aa890b120e092c5148a4b0a92069cabd90cb07120d3c2cf474582464a02093c02716062c44168812316aa2d1c09381ef05c61f6481e8b15163656f43a24127804e2c540138e5316b22d1c588812316aa2c6c09393991496069c39d87459a0a2d8a093c12316aa2c0c5888bb717824b4c29e8b50804f048ca458b03004e2d8459d812716aa33fc5258d550da20c8437d88891122222c42188590e8a0b5c5a88715097a21cc337897b269a15845a3497baa7e3494a9b474596c20c8437d88890fb62c0c588899b224207bc3a28eab2a7d1d165818b6106421bec44487db162244840f78b1b14523aac06242598de230a450e41279606009c5b0812316aa2cec67f8a4b1aaa522c1a283210df622243ed87e704f62c444cd912103de06fc056860b0ab62bcc0b7825524e9009e093802704af14a486b40278246095c5b18b3b16062d5458d80271496069c0708258804f049c01395f116bd009e09380272ca62d62013cb0304ae2d8c3898123024e522c59d80270e8a2edc5e0897b2afd009e597802712f718bcaa74745868e2c0c58d890d0ab6495c0398a0f02e62c4409a812b260a4fa489a42578c12049a0d7c9bb168d049e59d8b0302462d545a38127163606bc52580e1137620d43f1898128fa2c420d7c12716362cec5a3804102462d540d78b6312761e3c59741af824e2c6c4868c60824f2d44581812316aa2d1c59d80410a1a242c483856112f61f843fe87451496069c07081af1aba0e241c282e90932124c09382571b111d16091948b16061b4438a8041168e25ec441866f02462d5459d8041168e1584a4e8b2f09761434a45899921b62d7c8228b591d6a2edc41590bb0e89266641c883b1086215c9a6497b82462d5459d8561293a2cbc25d850d291620cc42388591d6a55ec5ac8a4b0cfe4d32476c4911cc51ade35b8b9c8f931d643e443b191da0ec21e6c34707992556339909c8f4b130c3d2493b878a2c7a468c34715a502162a5808489971aec265477b8dae529a0e7c75f039d1d4e29f91c0819b03342b945db8bb63e0237cc9050ef5174e48285d286370d1c562428d851a0c6a347c031189919b60c9904e89231a3c76140438922010a32cc5132a4d102e283840a8af30fd479445238d7a1d4a28cd5732b35145ea4b865489f7024c49d44cb8d6a48fa23ed3911da10e2e2ee8a6486cf175c32c41cf811a073a126c51b09c5048e5a8812314960d9c5888129049a2d8c1c58b3b168e12fc2a886ef0a86) (ReplayFast.packedGroup 6 0x122c24385d7126e287a4a3c241020224e6024804d06263d3249bd1cd04423d2a08ac97f022a256a44aca0b06a232223dac98313de0d444b24101926e1ed43aa8073068e1b4c08088950ab2255a44ad48b0096013449c8895137225a4b238944912b012c0278715112a477a49cc04b009a26d44b19647127922563668847112a506c49c489590921fb442386cd1032506c4af4101926e1ed43aa80730096013c080896b140627cc4a388951032213c3f59337108e477c4e74101820201cc4ae826f1d5525762e88681009601348ce890f0b6e17e47cd8fa11f3a192c1fbc3f7008124de3da8101068e50ea3dac1010f69244e2b889e08f6b281c85088c882031ed43aa8101140e2326025804f009a2644518897713ee42fc913410182021ed43aa872300da04dc382c367223904763f6891282031ed43aa815502b204040a0811d0e0a046a080c06700da011c09a81370202249c59388689083019c0368073026a04dc120824f020228841b38c008f6b057c369852c81c7038c51585bf8a4e435a071ca0701c628aa08ad2211031038e86b80470096012418a85290a42522c42785bf128a27744cf89c909760454674896910321fa43f5882f0f664f1c97b815113e626e407188d6822b435c29089c90a52267c4ee83150eba1b4c024804d13fe15f449d856b1e4626e43f588af10321cfc4b4834b067a41641d1811511ae03847148f788b7f435c290948b109e14a418a84ff0eba1b4c025804f009226dc42487b50fda24dc40c895d1082271c78e81510b7e416446a4841808e0c543ae90d70a5214844db88490fda20644ae8ce9067a210c42a948b09fe012c42089db23c652f2420c561097e011c18a875d21ae14a429089b710921fb440c895d19d20cf43da8845107620bca4584ff009601240a88a9d143e436c46489b1297e210254ec6d3208a01049e392f711ba572c4de4937936e211441d882f128224dc49e84bf0ac24f1c1cc8a9d128d25764db8845107620bc4b1896512ba12f42b093c7073225ac54ecccf143d26de025804f23be32b44e345bf8b7e26da54dc61b2a392a660fa8900951f1b0426284c314422bdc4688022950b1784541c6f3018929ae33e80c494cb028c57d49af8ab619ec58e846300de26ba3d8c3210f610d961b28faa8f531ea461f4a4b80aa015c04a80970aed29260398bbb1471289e0048a26940b28141404289a2aa0a22510c0211441289e00c8c2d1395288633e85df1425285602a89ac942708fc4d642df80460b7c97d4a09a7ce082a4f6c2e30d1d272e397820b27e126be02b8a82935b199c61d866a93572f045e847118e2230fa4d4c71f21861f8c16882e9162607d45c2460f8dba1bdc444888f0fb6219c30782e292f733246e3907915b925be0ed964c925f023c8ab490d83ea07ec5e8463583f618d49d7490b8bee1942410c5d70c3216dc3324177904205dc613482183f62082484c5030081241e1a78d288c6718cc02048d3a552595a439d1632bf5072e0e584a9144121461878bec904307d45dc481385d21a3a3ebc6ef067e50ec1b99439271e0654aab874e8f63218401847a9a1a632223cec61923324ea23a2ce1920b91c468908c888073174401c8c6d1cf22a3a32cc3470e5e4f522f1d03b09cd16862e38b2c8b372c244d6452d868e255a27cc51f19691306351828e892b0364213935e889b0384222c1fb05d24b5c4d487e081f32a4407c443f8a7a1594a3f442783f6054a207c34327810d3e33885472a51097643181fb104107469438152835f155490d41a58ba252420cfce991d49048e0a680cd168e05245798b03010a292c0918b550a9200b406c86d12b9a14844e5871116c61af43178a6b16b21134873804118d22cba0a9c0cd029a2604588802d01b22c0c0918b55162a13020a6c14915e62c0c0428a4b02462d542a4802d01b22d8403f8b3b0642389c430953716b2514c0f787a882932d1c0668343121a05244f58b628293048c5aa8085149605240d2819f1606152401680d91216241c2b586e3029a2d84ae08993030e142485188871d5e4b8c41b879d0d5e0b543eb84f8829b0534341812316aa02145258149033a03341a18b030eba0c541d2834b084e46b459d414d82462d540428149033a03341a18b03005a03640a68b610eba0c541d2834b248a2c5459d414d8dc6005c28493ec82930334581802d01b20524869827b1621052601680d902462d543f08833029206bc59d4149805a03640428a4b02462d542a487e10f6605340a987e3112621643ec90bb019a052459781d1087e11142cd8b51025215942968b1111a62d8a0e8cb2f21622c0c36887fb16a1052636b80cd0686155c4988b6326fe22e45b040cd82921c640428b031636048c5aa8a4b034e152401680d9121a033468681d115e654dc5db825d16b2054ca168f750f6107460e88085005a0cfc1209402819b07440a4866f1606021401680d902462d5459d807f16c21b4c1a78b630eaa103c19f91ff277a15740668376881f0524042802d2ba22edc7558b58869f2d440918b55160600b406c808514962cec03f8b6103a2052458d81a70aca349c72d850d05ae0494020921f2ca62edc5ac41d1810a2c0c58d812316aa292c0d3802d01b22c44ac08b508293048c5aa8b03010a292c2a4802d01b205248de8b1082932c0c0428a4b005a)))) (q (q (ReplayFast.packedGroup 6 0x7bc3e5811500021bcc024804d04be0ae40a641e98f960454024804d1236097c15c88f6832b1f2c08a80491422065448d930311ed065650887cb022a012402681910f824c0c4754191809e012c42191df124105060a08191032a07a47558a1083d3013c025884323be1f2c0f7818d124106560ca8843000506560c8804f0096210c8ef84330fce20644f9877712ed064621987e70f96273c75581ef031a246c49e88190eee258a0c6c049009a24d20a0c81d02820004338888b0d961fec4e4418b8a8214da080c04b009e28c445c8889108604044fb415d85ae50e4afa833b0e4e22dcad7411582ba045400088b9051e4394518415d93ee00040258a0723ca279a0aac1fb1dad045608a8990829f206449e4141809e0124338844a81eb210c3f3804b009e000c0a0881901e9050642187e712c62064001411584f60452099c1f5029904564bb88890fce2064018800081eb477c4b440038096013c00140e3848203e401c4003927a477c4a2400181c6264400180011259000e0018953010307d40a9400392a6000c03cc2b902a5000e07a8a2b00960124026825f0f9e1ecc8f4815100f230c44e940019456000402780030eaa045404088d711b2231446a8cad10921fb440c87d7118d02060018a2b022a1d540718081026627c44c291e90f5a445440c87d712d104ce0718991000604545158a070a86012c02791e9034e1eb43d990bb0ffa239429a40818096013c0248945126630fc4a081a7097e053a001c003010104563b68a2a820337644f3400381ea038c025804f0092000c4ff8997034e053c25f89ee8007012c027800323d21eb485d8c9d13ed03d600088e0810328ac3b68a0680f31d6c503400381c62642000ca2b01c61db400186d30dd60b5c03c941701ea000499381008003013c024800106263d7a000c0790006045419794172916213c0408245132200041a086d3009e057c0aa873505920c4c8028fbd07023fe208ac04b009e04541898fa4822b03d4369800305ae1bac993941700f2040633184c727c503d60018341009604dca1d857d06263e2c7d3408180060204189804b009e01247d28f5f026a22f2040c00300f2091c16b86eb0da6011c993866327c6033c07a84c680f3000c000831305ae0d0419c95f50dd61b4c0278049009a3fbc7a693270b0605547f981011f92020403795ab1d5601e450193eb124502060268fc9009e3fbc0248f4d010201e44918a99187d0406026804f1fde01247a68033010201e4505891313e101e66548ff08007000c025804d00f228c44c8897706461b8c4f3408188a648ca03cc003140e28c42b589e68007000c03c808127521984041c04b009a39fa040c0790006012c026808106263e62040d4770cc241b445a407980061b9c00086d300f219849d488b52b323a7a03cc00312721d54369815d02be1cd432d93312751000e3aa80010da6000c040807902ba057c0c98735109e522cab492f480f3020400080030096013c0268f9f21520aa40068083275222b433d909100f1020e027804b009a3e7c0008081215207747c981eb03d222cc7cb875500061b4c3a5865d0d1a3ec40b189a71f223e8c1118fa501063ebc2c889008107287c3aa86e70da6012c02790470e0e3eb43038fb28103000400187550da6012c027804d116a02047cf8fa911660aac32e865f1f2e07740b189a71f263e447d18223070223c2040d2bf0002000c3aa86d302ba057c4658735109e4bd4a4540038dce1b4c0278049009a3d4c7a28003257e22d4465865d0cbe3e1a001c7550dce0124027804d1ea63d1436990a91d3e07a4acc8f6d25223d7c82382f31ed60b1479e84f51eb640cc47d40018da6013c024804d0202251c0ca81151ea63d1400092bf2752552c33680d70e9100060998101022a3d14024804f009a3d4c4a380011ece54b41ca4001809e0454024810100023dbc4a38195090e3db2000c1010092013c08a89471e8a442c7b3813302823cf40ca8f6d0f6a13d47b580010092013c02695d31ea50006024804f0006000404080830c0218947a5839f042d04ce4a38101022a06542128049009e028c7a281411e7a3db49428f670266122444a8f6a8267013c0248f6d090e3dba08ac9470da6045405180a128ee12141be818b026649a415e866327c104560ca894702021b4c08a8191031606343738d19257e19b4811418d868e06440c68049009a442c7a788c9260a44dc17548c9809a01240c881411e723d542db8f51112b13d43da42eba1d6007c065913524ae10c20c6c2a51141062e0808191032a251c1a393a903164514450418b809204040268f57032a4ea47aa8947090e3d3a08ac6eb032a251c33093a90da60454903813324d20af4b024133832a4ea44a38101009601247a38f49090e3d0a08ac195128e19849d48101068e012c02482eb0ab606340998f471e9205cc7a1873901b20452099c34704ee590c0808047031604cc02e8023006a29d2175c1952752251c08086d30b6e10c4811801f05d60504aa58937119222544c3493780923da47b28f3b09ea27844f7856513b90bae0ca93a9128e040402580491e8e3d242438f4305d63d02243c7390f6a282c2b089fe832b04040258049009a121c0ca81991e8a3cfc33088b50af9121e4a38101295242043698f4521d649a4465801d0d8e15fc024804f0146) (ReplayFast.packedGroup 6 0x173c13d82c50556191c7ff8629132a1e5a155c5cf0de20aac75593430d2e18a2155c6f104f60b1416b83050696173c28b90430f2e3b82116c2ab008208b47558656845b187c108862f03de3bbc27f86fb111e1f141168152855709ecac482c51dc1088674e82208553150c88a90bb0252120c8f642999a82138a13bc0e125920b9a131d33d0e52352211ac64f04ae1942115d0e10741085e197963a83d7108c3a941e9885a127208ec11d232d0766339957e832b1cdc0ca418d831a06546d789f91b7230d43aa80b507ea30c43b68313124a35846d58d83199e18bc6d9947107aa07640f48a91190a16740708ac701aa34cc31e860283d332e4162818f1fed07663b688970c622e8a0c6cdb90eaa063426481d78eda522a0cacdb90eaa1b9c36980b5032a30d46b083c903ae1c748918baf29163464ae58bc7190a07f4728862f1319075e0eb876d1b55075e05a81d70c82054a0ebcdb9186a06546b080b50a1a0f242f081af15e21aac5e394631a322b1c2268152835f0f2435287190bd506860c78cb8832b34146dc40b59b7202d46db8609008106366188d60816b02d402089f902a102d60ca80b5186a321402081d729b61d5c0c681af1b5e068461a41af9d5607bc89087e311260a3a0c6d4db13f234cca3186751d562f1c0f78a6f035e0c840c641d7990a30d46d581d728c63aac0f791210fc6224cae08d8283af34cc6d5854725a607bc7558daf0343363c06640b5832a075c03e8c35190a32e40e982d1064202d46b081a1158e544c51441a199fe0384b0b40b5986a32144fc80b51b0636ac2848aa90341075e0ca8c35190a0104a238db306421b7409386f6832b2a440ca81d3864206420cac1950cfe30d402089f9288e36cc19086dd0dee22243ed81d314da17447558c39010652140f782b305c6029416794ee83a730d456394471b661b7419086f711121f6c75581ef05d2053c06c96311ac106565488a831d5607bc1b982d7178e34cc65c8675032a536c2bd828f11121f2c8ed818f29964e320cacc351b56151c6c1850923d5064661a8bc710c236ba0c6c6f711121f6c8908a79029e31d20c5c08f0122316a0aac60b0fca2ff20a8c7bd258a0c3c4288bc90c6215fa0a7c0e119fe0ba46c392a0822b08ac89081d305320d6c1d4821682031abc93940fd9c361d1207ac3fd008102761fc804080f3106c32a40759cae106c020404f83ae0ba2026c6eb291d012e06c860a809347bc120834b070e5712023c63f147221549014007a77e424c03a91d9016e0e9a001c56f0d0e3a42000c0010de61a3c000800311120a3c003804b008e1a8c024804d18fe1f32025c11500f2001a023c0070002000c444828f0dbe0c844f188611281001e000800311120a3c36f8007123a00040018889051e1b7c025804d008e2a444b288fb13c605544a0404782020002003c0010006222414786df117227bc33c80010006222414786dd143e175c97980010006222414795ff0002000c444828f21ca0004001888906421bec289828f0dbe2782001c007000600040278a911172011c147404f80061f9c000828f0dbe250440c8964800f0644003804f125a254c0fe8a10809f001c3e58049009a013c13186731421001e3e58eab03de001a027c0030fb6000448b84c105c5011e36f89ee800f0454024804d125a54d4091400392a61f9c40c897710861f6c3e5804b009e01240268151000e000c0f782e30d5e011c0c6826301ea26e2023c04b009e24640c589208007001c0a880010006222c42187db0f961b2c024804d1d56005c2ac924d029e1f0448c809d1241001e00187db022a001c0f782e901b20b8c35781510f960124026804701fa2484a9a88fe81fb210c3e5804b009e012402685370e3a150c13188c0808f155c27484c50d823f949a7867b0dae0d0482c820701fa011c065c5570dae00cc5438a63017a059c20b8bba808f020c1a0867b022a0dfc00086f3008e295c40d874706e2327c3b040838cf610ac5348664800f000c2ab81510fb6001c755924d1f82210c3e5804b009e012402680cb0f82248404188c08197012c02789f311ba020e2a18536800f011c3ed8003032a155c33d81510dae001c010801f0986147413b842d0bba0ef44ce8b0b08b2188c2088c96800f011c001855703b2020c12380070106011c1238cee81071ab40f5804703d2008c065808283d71ab42ab8047000e07a60008321008e00741e085df187a295c1088a1f0d0a17ba0ecc151022a000400187db06fe1bcc17280d91331065636282cf05ca03649b94151822a000c44987ff0fb6011c1208151172e208c19f8115028209040f782e905c60364167921f23de4ddc1a58385033a495c4534151822a000400188930ffe1f6c0a881ef07ce005c36282cf1f1a0b920a8c7db0006050442182e30d5e053c4e08001064207620a7c04b009e26f40c589f282833aac0f782e905c6036416786f91a49000e3f380470282064400189b5029e258c0a880f9139d054600080030642064444987ff139224f442187db0002012c027819503de0b8c4e886af01eb1c7429b40038282064444987ff10861f6c3d7804b009e012402691df032a07bc0f4800301ea05441748241067e235c06c93e900e64c1492b90671e9907a6027804b1086477c4dc4195822a08d407a4191832a3aac0f781e90322)) (q (ReplayFast.packedGroup 6 0xa3c4448a91071a1bcc347801703de0fe21c6c67d139a07fc2548e3c86d7155429643639b2a350c21d8cac84574bfc30d8792839308ac0e486ed0eb21a343a78391071a0d8c42589610bae0dac3c68e2086d3090c676434d8e2a527a15bc68f192221ec56e422bac8a08ac187834d160a0da41d980070eb20e8c70f82b70dde1bd451383928767001c1a182b7840e0ada1a6c22b2c8a193a115d645046a4bfa003c007185a08acb12834c84570d3400392930ba23aac3408759187207bc14788890fb61bcc1158ba2869b001c37984a1051e1e4c44486951d561f6c0f79295069a2c3a1d4d48b1b4e18fc6b441cf8ea2122c3a74007828e001c0e792cf0cf60da45d1830f0ed221ca0e7c28f0f261a5444487bd04f61cdc00383f5016a1c5400b83a9039e081a1d4c01703de1f6c365960d054a216c1d3cea32242556a152c01703de1f6c365885b1d4609d68908c8a84bf0bdc388422b869a097a003c0070f2501f656b8031047235ba003d2931cea08ac003801700fa2914999880e80fb11fc3f9400784564a4c379840d000e0d0c73a87590d0649fc03e839b1c3e57a4310407d800e1a0c115834315d201f4838847f017a43847538ccc80fb4a4c93e822b1cea01f492e8119080d08ae11592931cea49f4407422b8eb2001c1a1822b054a59ea115c47f000e073c003834328264b744f5400784ea0e9c00383690f7a0c3c115400786d239d43ac8a330772003c1d483b3000e116a1d4c3a900f90ee603e8e7525261ef41f683a9861e49721d3d66b04eb0da446992930af61e4c73a807d2cb2168c2bc8a32839f0d0c1b4857b039e029400c800913964b7413a92c0872f583c8909574870f032c32a434d859e27b2193c6e52ce509c61a682c884bf1bbc1bd915b0ea1086ea29852a83b34484b0841858682206a099c1fd03b1032e37886d50b9e04cc16b86c702ba092c06582aa82cf2c8436340cb826609ec36a86f31d56061433f80cb03ba059cafa84e882cf032c10e800d051e22243ed803102ba173c75581ef05d203640c28fe5292219fc10d81330daa1bc416b86c7049609ec1d484b911261ffc4218b0b2ace287421181230a36551439e8f8b069614c41cb8cf31975032e2e78185292219fc2ab828f11121f6c018815d1d5607bc17480d90496086c09986d50de20b5c36392c704f60ea425c889110b2210c379895900663f94a5583870846123c06581670e4e097c28d873d1f1614c42cb8daa84bf1bc41b9925a82cf155c5d581670ec22eec1b9909119a9032e1a080ca830b04cc36a85cf0de20b5c36384c31d5607bc0ae827b00620ea414783210de60e9c0c2820d0ec223e20c2c8890fb60ba444987ff1122216442187cb030a49b41ad4185849619bc33a916f077254dc4d68aa71a5234cc15c8cf3227a08c42cd8355030a097a0aec1330daa173c37882d70d8e11f40ae8233093a35020aec47d1d5607bc018828f11121f6c0ae82e9045b0364abc415d82ba086c25686f1026609ec2e7847d1d560e9c37987610daa0b5c36384c3058a0ea425c85e10c0219e44d683b722a2305c2fc839f045a559c8b7827109ba395c24142718e6a0c9c5f8804082bb086c09986d50b9e1bc416b86c708fa3aac2ab827106e605748a8838709220ef43468cd51886596a138c21b02661b542e786f105ae1b1c23e85571d5619fca488031258e09ec0f783a9051e22243ed86f3045a559c27482e305d21a8c06c957909d61a7c08c811104e225640198387091e310c81d8bdb0a1a391c52c450d976a428a138c28f11261ffc19093f504e21a141a5888d171e2f3c8658a5e89d34164260c20d0ec111f623e86f102661b542e782d70d8e0aae5908eaa845b1bcc11682aa893b0804711448399e233ac2be9025206e3dc440185a888fb1bc42e7813305ae08cc36a964f223a03e481143a989fe086c018828f11121f6c1d48eab03de0ba402080d90a16144cb338d8c8753086c9e44133890619fc2e78031051e22243ed8133221e4482099c48308fa03545c183a900621bcc09943a9851e22243ed803104360ea423e848301aa0b8c16786f10de63fa487791db0b9e1b543d1448380620a3c44487db09063aac0f78487a24231ba241c031051e22243ed8eab03de44841d4821b105a31e464092f7008111f61d48031051e22243ed844b9d5607bc1f341618aa60582212c28f07fb22241fcc7db07cf448490243a9875200c414788890fb6173c75581ef185a1b5437882011a82514436343a9843600c414788890fb63aac0f791210de219e4a39908317be1a2c3428c85051e22243ed81ef22420c84a9043a78d1a19e42e782d706e6148c8fa439f851e222419086cb10b63a2c38a8db8851f0a3c19086fb073e0e9c1d443bd824228642eb9593077a49041ac942c877b1a3436a88cf08fa0bec81143a98dba1b7c8728d9b1b2a363410d851319e10e9e1cf83210df613fc14786dd0dbe1a7437990e51b3600c466089e91b1a1ec43468bbd2c8640ac4838b46873f0c84893950b051d0e562d78d4c835f14340d786aa870f19fc231435b91e61a7435490f681cb247c263400180020392021c00100850cee0008ebc8647000478342eb80021e4201dc001007500160008004810f000404342e780021dba164c0010fa50af67ac8c88856719e42fc42ab8de20b5c182834b0642) (q (ReplayFast.packedGroup 6 0x1b4c36a86b906c6098c32740a78176096c8df81b70daa1b4c32782cb0c02029ca11906b025a0d8c6f28de91bfa37e46f5817d007a11ac149820e825b096c16282cb2846460caca86b30d7254b41829545061a0424096425b8d6a1ca4aa641b7836e44d415182a10d661ae48b441b7873637ba0a5c6d50da61b5c58b8e7b09a207ec6d48d96817702ec0a58295074602ec36a86d3160a4eec0db847f083906de14a81b704b60c841d182958d6a1ca4aa682ca84b702ec0a5c0bf083902ee05d83211bfd02ee35a87292a9a0cac89b902f014a508c43e80b70daa1ca41c9829513fa07bc3bf8363267a37fc36986d524a6052c05d91370e520ad4395872d0e4233241d98c9104b60d2c1c187f90fb62e246ce82e887671b4c68d8dda852b1b54369814b0d661cb43949595050e08fc6ff8b051922213414a8dee87271cac36a86d30e520e4c22f84da852b1acc390829505e21d3c6f886d30ee90cae1d987290daa1acc36983a3160a39b40dbc72d0e420c3c19582c118c60d940db83a487670c841d1c30f1c3d0e663698adc87271cac394845f0dae1b4c36a8dff24a635e41c886d30daa052c36b948b0292374466081fb079613321c8c6d31a950cae36a86d3040e0caa1bac6d316090d8e36a9086810b4e5c042421d81422daa077c0ef01d20a843968729257646fc8c18a0d043a008c6f7811706c601041f2841a86c70fd4915840686b708ecaa688a08647148402640478aca011a0aac0d902a90a662a8829881c7292c19f80e280930b5c024406780ce01b443482d706e2487cb2781370f7d0576b10819d02b907f60788b5282bb0d4452040db9aa61b5401386ef1d560574100865512b255c47c74043834e1b4433981fd27ae1814866907525fa1fe41aa835301be036c35686a305a60e244548dc500860c8a198c2c51f95049e9c781cf0afd009e013812685870a3c44487db00624484a7d4027804e0a3c44487db0ba21b543778eab03de00c489082e905c60b3c363960915222c82155c6790ba21bcc109c6550bf106a685488b31145049e14788890fb6049c003802719a21ec401883a3019a2a440c0c1fb267e58249af41659b5201f208ac05500ae46ea080c2dd244501be037855b0cf604d409b805306822a1c8da8461290205945a6824506ea291c3619670804f001c379802715220314afa824515220d04a1d86ef0daa17441558330805b19e42e886d506820b5ca77818106e61bbc2ad8083014a01a4a408d2114a60612013c02d0202035416180070ba219ec093828f11261ffc4488859111e1f1444488430fb60c840a1948b0e6e00c42fe81ef2a3e1c4489082e305d2108c287897318ae2e0c35782d501b232140d487530a6e159c2b1812f004e1eac15c953319e60454043c213010d0b0e14788890fb600c45d9816718f104060168007020232ac0d6828f11261ffc44487db006231e48908e4321a506b65d987b11add0406379868f005a19ec14788890fce1f6c093948b000e04040f782c3035a3bac644804b0f5106b60038127291600b433d810103de0a3c44987ff1112143c03f80d9035a18fc5fe8cb8858719ec379828f11121b2c4cd8c8910b61a9c06283212755040614788890fb60c84388835b051e22243ed9121064253ec171834700e60402016c02d058607bc379868f051e22243ed848685870e4414788890fb6049c01681ef0e22143c416948b0e6e0b0c018912105c61abc26a8441078a10ec05a945d19010b0e0f791eb006100b61c8812729163aac1c9802d06c61c5c1614363851e2224421882d29da19c42878daf06c60852016c3930e2e3aac14788890fb61b2c42d94ed1d4644846a18eab0d96216c751807f01b207ec01643939d56322463783210262322a1c8c1271ad2569c14788890fb61bcc3478c79224207bc7558d1f0f4e35ba161c28f1112522ca3c4167aa62054a093c167024e0d1c9578a910af6062c0ff412782ce1d5c14788891086049c9c783412876157c0928391072614cc16184bd1aad0e4e09381670eae0a3c444882d06421cdc05a81911ac2360c97b94451a650e460188167024e0d04190875722460e4c57a81d310c214fc6b74127851e001c0938031072210cc1c983b3073232e21d9c28f0a7e32ac1ccc6fd02a50e4e5d9853f178d0e468918127835a0a3c44481670d96049c5f3885b2c1e19fc61685e4824f06b4093838d851e22243ed83211d5607bc1c94127835a19fc0b3812712f21792093c1ad024e0a3a0d6c007150505c652a8a6710c2357a0b3c757000e0e340b3839121120d249c7855f01960a3c4438837035a35846ba8d5702e212fc02093c921b506b63ab8007071a059c1c8908906924e3c2af818101960a3c44388370aa60ecc56d8abf035a0e6402043b38062001c1c6875702ce0e44844834903020c842a98239035a46021d1cbb3177a3a5c52e4391851e22241c683910e321c7401884af254e19cc77b8bb287230e3414788890d962ebc42d871503a508263a994111aad05c6003838d0eae059c84483490dde3aaca63945f2209059e0188017071a1d5c37783910af60dcc3a7816705ae1bbcacb82090f8604ec263865f02e250ea0b3c38d002e1bbc1c882d70daa17440b343918de61c6c1c84393872e0d6a1c8c38d072222241474391802e07bc36587db05c60e5c354885a871b) (ReplayFast.packedGroup 6 0x10c6d58cb9186a1cf456389f5190a069c0638db7021207bc75581d31b5e092c0fd828f1122224c2c58d8310b21ffc05a85070fba167c86583890ada15a424c8270821344843f18893051d031e64280b319722b1c0d3818d0e76360a021c113178e02cc65c8dab158e069c39e80c71b6e04247c58d8300860104283859910ba1ffc0c7838880873e2c4fa8ac70e7a30d46d580b3197236e438983f50086594c6d741139b56031c6db86eb021236e416b81130696464488b8313060d044e0598cb9158e069c1c287f7207a1cfc6c14109818e1cdc0c68db6818f031c54880c70e6e02d43778027051e224442c80b306421cf465c8dab158e064428981a7221a16642cf89291a66157c2478727238a429c3309438818f36e40598ac71b560a3c44888590a9232e40d392251b0502ce0638dab186a04240598db7000e36e4389828f11160c8461b8113002e07bc0cd827b18d629e42dd8b7e822730d408480b31b6e0a3c44487db000e36e40a6827b02260a3c44487db1d3605120a6c0090aa619fc5e3814d2b66052ea988c84828b2d3c641411184f61bc4190867b234e53ac34286911d22157c67b83e11ce5042606380b31b6e0a3c44487db04f636ac61a8ac7190a2894a3e8d60818f16240598db7000e3e2c0598db70642001c6dc8e9110020a744a580c704961624147889110b222243f386db186a321456389f51b061cf416890dd03360d5c2849311096e27640a280b12c5a0c92063c589016636dc14788890fb6001c13d8109018e005cb0681ef072e0e7a084c0b31b6e001c6dc81090222044e5e28b7f272e2bb2088c589016636dc147889110b222243f380071b720c8474d89a119062b0c6bf839f05a243740cd85091daa051412a832482132dbc3d88c32818f09ec2e880b31b6e001c6dc8c350f323212059cc3513021db46d580b31b0632142ce80e1158d02ee3778e0a81672c546b040a7acea2f1a045c01d048e0b749b6810080df146c81585df003a00342a9867b0eae06e40e589c5169a0da405240619112224c3ed87ff05d2051489e403f86e60b5cafa8eab11ce01bc8a7403d88060102012c48922c10026369814d0012042430080a7007e1b5435a86d30e52031c6f48def1bd600f40898dff0cae37cc0128df50c32199a012cdf901660f442348ebb0836202408881192c7237840bc8de4801300246f6803f0116454405d81dd23a6009436a82070496042405386d31bf237a46ee8df3022601842218dff0f0a1e0432b88291bea0fd4a6686191c01022e05386d3029a031c0458de682131b543698108814f1b5436980a70213193c5828dfe814f029c084412d8d1e24340a940a7814e187c6ff4109818e029c300803f1bfe186c7008df9052237d42348df30d123aea063c0091bd9029e0048ded007e37e439586d50e52054c1148de712de118c6ee8df308860c841c8403f8012029c01f80c71bda37ec6f3812d04521b5436986d71445039e26984cf2379031e01f86d50da6190c01f862f0822039c0638eb31bfa1494084412d9bce179c6f9410d84f60312084c6d31ae1039e2d28411007e18bc0638eb30af9031e086803f818e00fc20b8dfe807f1b4c36a8dff0d92031c6ff84131bea37cc0538de71bf600246f6803f0daa1ad435986d3021237a473382b1025a088c073412d87ea16b469788bb09a237dc6fe84ab0332335a084c03f05e237ba063c6d50da6195c6ff403f807e37fc20b922a807f029c6f3812d07ea0424063860100121acc3908dfb1bda37fc6f88df5007e37cc1d68153044637a430d874f1c0211d41ee880902b237f40c48739029616242394159801237b40ac833b1bca16ac0a5415982f641846f2412d82121b54369812d0cae3892096c401008104266ff86d50da6104c32b40c79bfe1b54369864e814f04b408480c70c5e029c36a86b50d661b4c582862b08221b4c36b83211af237cc2698dfa825b042406c80c70c5e029c6f780090e561b5439686d30dae1ca40ed8b19040e25bc9299009054e0c846bc80e1073246d45a9811908f6107a089c009044e37b2084c0c70daa1b4c5828def014e031c096841102b2377c08981090d6a1acc317862902fe1cac39086d30dae37ec10781b70b7a3302107c6b30d720c320dbc72b0e420ac40cc955f0b4d056636a923b1bbd04b631780090d6a1acc369841f0c56045c08c82f106420c3c7038e051c120e04664410d8daa0dd2063c0a7018e104c6ff40c7814e0fd46f780090daa1b4c36b8ded1bea37cc6ff83ad082e193c6fd8601018e37840848ddf09a6043418782f31bca2d5c65540c78daa1dfc10380090e5a1b5c39484f105c20f7c6ef880b23ae15cc8458289018e05646f140a7808248ac05386d508f629141f540ef967a0f2c5984055887a425a004c05500121b5436986431bfd029e6ff88df1be901569158009814e002402a801900a238d495440bb8da60532053cdef061e06dc3958721226e029c15080bb0a4a557a05dc0bb014e1b4c36a86b50e52193c30d80ef1bce0d8c33340ef8da61b5406282a1230640bc8df820f03de1b4c15a86d501de04b426d87c6841f1cac3948462825b1cac3948463002d03be150872b0e5a03bc5a940a78176096c05386b30e5645dc09686d70da6083c1318cc11c25098e0a58dfa841f029c05d86d30daa193c20a9460825b))))) (q (q (q (ReplayFast.packedGroup 6 0x3ba060c50301810cae54a82410cfa19a491b8a5080874b4c0f78042823b04741054323826e0904382911d0cd20f342eb89fa86231b4444c4301897a1514ad442f3867e4fa471c42f18b360062095d1470031031e2ad8073018e0cfc095833285df1a0c2a9819085c31fec00c42df96e603845d9404ba242434c0f7804a8013002469042dd8012510a159c00906d50a9e004899c853300245024297801214b214ac00908a109f6004827c8527002468e428d8012296a144c00914c10a0e004895684e30024aef426380124c9a12dc0090c3909560048c98849f0024481424380120f4a11ec009215508a600495e8844f0024498422580123e1a10cc0090601083e0048d0883db0024ae541e3801256da0f0c0092b650776004918e83a7002499541b980123dda0dbc009113d058e0048162835f0024a9740cf8012033a0d0c00928c906660049058832b00241ce4191801242320c7c00907690636004926682a30024847411d80120782083c0090b0103ce004873481d7002436340258a7a21c4a1e8598804300242ab851f28ae58c407584e30a3a03cc35e86c10d8a19ec08a899d0042250c22c842b004a4544330823f03c650b4a0284f31d62031418781d0804b19ec010963101e6147c28e855709c603ac6768f2d004a1082010c0092c6203ac2ab851f09c61b0408a80f30d7a1b144ce867b28ae129c010941f08a638ea010c009094a127c253963101d6155c28f84e30d82045407986bd0d8a267433d84b901b2515ca58842302a207bc0ee81db19da0084082818d0b620a34189873d102600643ec87e32176224c298828f0c6d0086004963101d6054428f851d0aae138c3608115020e1df433d80f30d7a1b144ce81dd19da076ca5884a719ae25d415882ef0041041e004867b2c6203ac07985570a3e138c36081150d7a1b144ce81dd19da076c252849f094e515c103811d288e46cc083818d20762d342338761069232620c6c09f020a1a6cac7830c82a30024a5884a72c6203ac2ab851f09c61b0408a80f30d7a1b144ce867b285a0544121823f03c631643188105018a0c4c2d841518012267467681ed187a2d0410c93a102a246fc73e827f06260312083c30f06ca041a010c51d0505006e010801b1a2d05662f8847b28d5026eab394ae810b00246b1404da136528200cc08500320134a598019010a01341a2875d03222bd44c08311173e026c0ac8d3281370d143ae8af501362a5c112818e82b336ac0c6804102b2358449d8d82832306443008085031a013432892fe83230064042804d0f1e021402692ff032218bc4c0818d008236bc61a8c8502a634cca3181fb1d71064604286451b65063e05b8a3e809b013465c418d809a021412b8cb8823b192c159404d986a0214189876d0dd604740ca8db90e2600646d5804d2a9e14a431781530e1a0d3c39187250e4e34cca2b948b02662f1c0398a0f190a3dfc434836f0a310136042876d06260474020804d001202140ca818d1b5636e438985e1003215f46c18f8b0a0e405c29087012916358409981af178e227ca31418d8afa36ea026c0850eda36ac0ca8db90c5e0c8c026948b1ac2360c7c584ff0792485c37183fe8313019caca417faa72054a08ec0850eda36bc042801902fe2f1c0c687371b560dfc07f9517046232141a8811d1b0505fe0bf8db904960dfc04280191b5e0684162815303ea346c64283131f9617449f19417164105fe39b8159831a02120a5c1f505721b4467e905c814f449c44987ff110e40f444487e72aca42dcb10936922760afc0c18297015e11dc88c408582b236bc00c80851b6e0a3c44487db2a2e3aac0f78c3522423212042cbc7010a03142e88679034236dc14788890f96052c75581ef21de26b405394ca829736dc14780850312031444487db003205fc6dc803f019a052c61a4189810a32e20bfcdb70032156c04280c503420a3c44987ff22760e0c1a58389033a32141a082d70666091c1028eaa82b3056404280cd03f630d20accc3502b202142f080c51b6e0a3c44487db26be448406c808500320d1c1ed867d0bc236dc0668db3190a363c2eb80672c82518c1ad913500b9056600c80850bc203141a38db70dba447c0668c3528c64d240398a39190a1e2cb20408582b236dc0038db9003230d413d8085190905660ac827b190905660ac8c3482f7174433c89ad24ee203486341599b6e0c846d78db7000e36e463f819a82ab174433c919d135a10bc007858d1d55053e1a082d706e20ccc4738245026a02920a6c0090de2298406780d702e5031e1a081b3241d010e0aa8a88803300646db876d008502ce1e48040803330d41478019004e36e456380c711121c4c0598dae818f2b1c00c8d61064230d463f814e8033010c063828f1112006400b81ef003a32846068671149d0076116935e8033010c00c851b13f240aa00cc14d018e0b6400c85e10086146c00e81d2829b3214063828f111230d43ed8145884e4482089c8930ffe22243f3953d2276226c80140c7986a2b1c0218daf018e044c48282ba8227031c0218017040608044fc8d168213146c14c40c7818e005c0f7828f1112222c3ed82e30d521b2c5e385bb1a65031e02186f30ba646541c3401da0560074006851d26fa08f416f898b0bc502d6127833f048256549f4918281673bdc6b040438166) (ReplayFast.packedGroup 6 0x210c065801d0de60064a4496490a6214cc2118125299200969cf80c48047001419080cb0de6008c1b480c50cae001c2be8f3480470014065801d0de6031432b80070222374a002c5d70de203ac06586f30cfa23a4012800509220bbc01184c50042195c0f185db0c4e0a9c0388943295658ac330833b04fd008e0118025000a0b8424888e90de20c84065801d0de6053432b81e30bb601f4177834714ea06d4529820a84bb007403e414d804e0bbc00e85530cfa175c37880eb07262b2c00c84c701ae053490f8dd315ae3654662893f1915053647485d7068e01cc0a64023819600748a084ff000a124447486f101961bcc010865703c6176c815400584ba0014065801d0046450212ec3210196007438e8023004e097469140058bae1bc41b5802300090dae075964f2a924472011c02511d2175c37880eb098a130c0578a210046005c19dc0352af10016065867d0bae1bc407584b9051e22240028abd04620c8400e8027077639247518c8b033642dc0f780ad1989009633e85d70de203ac25c828f0196009419d802729160d22002c027019600741dd882d0fb618040a986cb142e35cc6a38c8d1b32312426b84d505a207e436f80dd22420efc43f81f10b9a00121a4c887207a2224421801d00325924298842323a21a149b88dd28677175c37880eb051e222400e84c3015e006457b932d0e2a0a92012c8e90bae1bc407584b9051e222442180cb003a1bcc24882e1004a1314010855703c6006419d89a106920a9c1b48071299e472a1b4c0cb003a1bccb2483658cae23b21a4c6570bb50cee2ab834700e607f2012c67d0bae1bc407584b9051e224442c8889108600740138da906760d1c2ad807300120064b2483a920fa009219dc01d19a10b862eb8115011e027c11d8aee85bb0a3c44487db1d5607bc1cb8321071a0daa164d2cd15650afe5408cff18f501feb03807f19110a4601888cd14fd0a062c58c7684e3449c44487e70fb6066c0258ee684bb0074ada4233803a322a0f9d3e705b9077e2b08018831b009c01086f30196060632a85d282470d04ad281de807f00fca4140af89861b0433e8a15151d007600e8671015e00c46c7812282bb19f414085d9050d052650480ac828b3f440ae8c0a82270634144401d803a044c0a2827b194d05160a2801d18de3534018939702a50516089801d000e329a089c0af070e05140c085510eae044c19f82828227044c0a4418182260074637828f1112210c0a2801d070e2f940928d29025634f2089c113003a00c40f981811a5a1b7c9a48b3283e7007400b8ee5051d06061c3867d00620c8400e8347049e34a469e86df0a12109c9684145803a3534089c321028a00c4893939705a2044c0cd4145828a052600e8c6e828b0c8400e80af070e08cc434834b111a1a14b2191f70d8217742ff8d29132634f2098c0d904e102be1908145029202bc0a2801d026231bc1c3867d051e222442182d710d2090490f834b024a3b7c342825d0cd104c601383870cfa04c40578145051e224c3ff888910860c8400e862d18e2060416b921f024a07cc7c48aab06460976a51801883e70e1c41f87708263051400e80af04f60c84147888918de09ec1c3867d10c604c41b28c8903de2de40c840af870e19f4057818b062e0a3c44487db003a17840f98ee7074d07ce14788890d964ada0c5c53b0322522a057c717028a0a3c44487db004e007436580af0c5a216c2a58c15224207ec5994181804e332a057c145064205240a283750e2e0a3c44987ff110e40f444487db003a0e1c12585e10d96329c9b4953d22760afc42d8477015e05f414889bf05924cfc75141498a9639620a2c01d1a3e0074aae828f11161b2c17040b5811a062a00ec031051e22242f080b503de4d7c06c877f003a0e1c19f82d704824fa49bb8877171100762f08387006202d4147888903de1dfc9af80d9167202d4018828f111207bc3ed9121070e00640a282ef0039051600c832103021bcc2f08657028a001c7c5857d061e406a0a2c28f111200c405a81ef0fb6448400ec01d03e502d61c3839b016a00c41ce833b051e22243ed8019028a00761cc8031070e0604020828f1122216444488430642052453f8c811caa09740fd850b0b3600741a4433b87360e1c53a8387073602d41cd81f38062009c0c08041051e222441687db06420e1c12581f307920da412e8a43149a28f445f833b147507ce6558c79004e00c414788890fb60c841c3824b22424cfc0f98b3f11ea029a1cec38714ea0e6e0c086f30bc2195c0188321061e109c7ec41818302109c0184181870e0604038839b0d0617841ce833f048209ec045820b05e50e76147888900624d7c3ed912107360084b044181870e0e6c2f08181067e0b5c120959526ee4fca0c0c021073600c414788890fb60e1c0c081488737008401383870de60e6c92b81bf0ab60d1c039868304e10e6e018828f092a22221ccc031051e22249af81fb02920e1a1c9c4a50aa610b422c4391a572254212ac3450ab609521c3c7b1150a0a3c44487db178209ec5c1912100610dd629f801886d71b2c42d8e8b2ac105c61908171073d0da61e3854d1c7d0d963388e8286c7009c00c828f11161b2c3fd839f1e364f4429f8e5516490d2661f87db19121c442f4899a867707cc05340ef83de02b46e88a9303f6)) (q (ReplayFast.packedGroup 6 0xc4030867d000a009c07180b501964fdc44487db224201fa065c0610cfa0014001802701c601f400b81ef00620b3484a8b352b8d02d6030867d000a000c01380e300fa005c0f7803123fa009c9fb8889129231e203ec0030ba230b401880610cfa001403e8eab292200840f7862f01f2009c00c80b527ee22243ed912119120afc0328c78816b000c03e8eab00c230b401080270ba203e4a48862f03de00c4002965d04de4fdc40888890d0a1f6c89081d905d23a4463980e114ed01f600286f30caa01f2056c3fd27ed01f60d28003803a36540308003051e222400e807d1522322c4218dbf15ae568c00c407d80c2000c33e8027002a0cfc3ab800700620a3c44483910fb607fc0e580172c6e08ca001c00300c219f400e828f04f622241dd807d0ef602b465182a4815b018433e801d000a1bcc01085570082194c85280ad1b2a00741ea8dcc815b0c84187900e80fb0a3c44487db003a000c13d83bb110e0c840028d930062018433e824b02a61bcc0c5912d00fa2b6446d8ad515622aec53e8327118625f489081f90b92172c07780dd05ce10cc3b9407d851e222441687db04f60c8400e807d18ee44840f7801705de059203ec01d19ea51f463e4003806200741908003015a01f456c8d73279a08e2056c28f111220b4018801d022e02b453e8cf518f902b6147811711121f6c018801d21a651f460780cb1515000e147889110b222243ed8321003a00146c9803100c2092c37980ad077602d40758cc31516262462a8caf224207bc00b828b0042037c0208881197a4be400185490ad6061c4c98677244a4c4414e82ea81d70a3c00e80310196162c64540df8aa2018433e80050de600840208653214a142c48840cb851e22243ed8321006201841258153003a236c53e912103e2029a05ac4c90062001400e86f31b9e2b646468cc71b32434c89080d903de005c010934f0082194c1f7850b07aa403c818811913ae069c7e140ad803a374c03ec06110d20d2c19f8241051e224c3ff801d0cfa3b7c342964320120ad41c18cc480e319f4071406180620184036c28f11121f6c0a9801d0de603145e8827b2a62322a030c00502a61bcc2e8806d03ea01840388025051e22243ed912118de29fc2a7838c80e301840a9806d03ea1092030c06d02a607d414788890fb60ba406c888f0f8a0c8413d85d1000a1bcc038807d004a00645d78061151a0ae4117406182a607d444487db05c60b4c16a86af05d2224c3ff8843000a038406f8d75195635ec679913d00c20d4c1aa81a30a6e14e4185860e80fb01b40a981f5051e22243ed82e901b201c417186a911160c84365807d23ba0e5474585af2aee0384553407d800a01b40a981f5051e22243ed82e901b201c417186af0d520aac44585d10cf21b2c477960d00320e542d790691a7901c633c85d1000a3aac61c82d7004e1bbc1b9830d222e0aaca1d873328a901b6002806d000e01c400b81ef22522f6c0cd827b170501c62e8800502a61bcc038406d8ba200140a986f300da01c67558bd714ba00940f7962305be3cba036c06d171629745e681a7177a12c400c406d802e07bc2e88679000a054c3798bd714ba588c44487db05d2036416f88ef0425009601086552921008e2a981e0800b032c2eb86f30de200143628023004a001c090868d0eae074c35f80c50cfa03ac4104025819601c4012801d0196008c00282d711d201c41dd82db05b20b3c362828f11121f9c3ed85d7046602d475182e305ca07bc06c80ad002e2de41a3815d242608c411d806d064a3174092821d00f902d600c828f110e40f444487e70fb6222c190801d0d96216c1b187fb0a7634c40a48d47194a0d1c0a2407d91d202d433e85d718b639cca434071800a008c2eb811500fa03ec02082ef05ae154c16d86c50de2032c0388073068e29d4146921281f719ec565839318b901c6065828f000a0b5c038802300fa0bbc07d8117803a35cc6558c1b05022ac207dc3210a22097203ec0cb003a001416b802300e219ec167828f11121f6c37980c5047a05c401882c305ca2ec4070826c80e3008c2a980050d8a0932011c00505ae0b3c1478887207a222442187db0196175c0a986f3004619ec03e825f018a001c00c80710d62019401881ad0aae493203ec0230922175c00286c50de20c84065801d0de603ac07d865700fa155c271857d2c92406c1768117269e512a03ec321003a1bcc680807d0de60b640db876116fa082c51c94130ef103ee147888910860c84010801929160074b2494ff0846185c0b240eb81961bcc01380d380420d92038c01d17aa513c62440238196009400282d7051e22243ed80cb003a008c05681ef04ea03ea011c00505ae032c00e828f1112008c03883bb054a0d1c33e82cf0fce1f6c2eb86f30d96322c3b0885b266e3a8c00c912103de0574118831f183212f41a44071800a0b5c011828f1112032c00e88e905b21b140138c8b0e2e0a942ac87db0d961c5c42d8ea3174245cc86940238196007499640058196001401180258de628cc062402380460084013867b000a175c37880eb051e221c81e80cb003a1bcc0388393004a1a146e9814d26e100962eb926b2912131c06980d7004a06a20a6c02301960084013801d1ba63654088c571003101c601180212916009c00285d70de203ac25c828f1112) (q (ReplayFast.packedGroup 6 0x62e00c85430149060601081808313366c5758b430b422bf20c3c19f00810616341822883071f6c3f3804a8007000c6e8417b80060ada0b8c00312f5059600189a882c7000c3ba4157800634d20aac00308d9053600181c28293000c6ea4145800653da098c0031d1d04be00195088247000c586412180063c5a08ec0031599045e00184da822b000c6c241018006325207dc0032b1103c60018e6081df000cb1a40eb80064f62071c00315a1037e001907e81bb000c51640db800628d2065c0031b41030e0018cc8816b000c5d440ad8006304a055c0031a95029e0018d3e814b000c56e40878006371a03fc0031bb501f60018d4e80f3000c6d240718006372a036c0031af901960018b8480c3000c648405f8006314202ec00315c100fe0018bbe8063000c5a4402780062dd200ec0031569005e0018d78800f000c5ec4005865e4a22001c031003a005c0018eab040207bc33e805d004e00142c9819a800b005c0018027003a3aac1008d53185a00fc002909500be13e400b867d00064cdc00386f3003a1d8406a8005007e12b432a82bd061e405202fc017003a3aac1008d53185a345a013c05d0642009c01f801d1d5607bc0cd8c7880bb007475581ef000e00fc64991210fc6224c013801d002e000c75582010cfa001c002815327ee588c2c98d76804f0a3c44487db003a000c00b8eab03de0d1c33e80070de6009c2aa89a5006203fc137813105d1009e379868f003a0a3c44487db007e3aac0f780072242324c1478889002e00743ed803f1d5607bc38885d10cfa019400c401d804e005c003803f0006001400e86f3160a374c64582710d1d009e00c805d004e017c01f8005003a1bcc5828c8b198a0d4478c402780061554013405f802e092c01f800502a600746de8a01191232f461f8639216e066c0ea80a680bb00740038dd2804f007401f8003002e0d1c00380050de62c146e98c8b0d1e33149fb83512c421d0c444401780ba001475591db000e00fc02f8019000607bc2e88679004e0a3c448885911121f6c3798017001a17e401a80331ad6092432a848f013e12948758711291605ac0ce859f1542356a00bc03f000a3aac003805f0032431c215842303de17441478887207a222442187db00061bcc8a788111e221a1404f8587002e1c4465691751b45005ea88801680bf00fc0038eab03de009c19082dd000e00fca5d8031033634da013c02700bb01b40184027800e00fc00286f30ba23aac01290ef02f5001e3798007004e017406286790ba23aac0c690ef229e26b202ec027000e1bcc062803f031a20f2013c003004e017436094e280bb000c013805f007e234402e405f80062e64013405d8006009c003834707b6017402f80050de61954377867d266e054c0788061023a30e436280af20a6495a030c3470cfa057469d894d04d2102a02fc67d04961bcc2e880da80bb009ca2b8002807f0174001803f28ae009a02ec03f000e00143798a910556031201fc00300c201c4755803f0cf20d042aa80f32a2e174461690ef024604d402e8155048e091410284a3038a16d420d95ad0fe101762e88679185a020c64f814e807f018403886f3000630b42e88679007e07b40f4808314da1d841af8b7d030900fe00c803f09fe01840388eab0de6000ca8b85d10cf200140aa824521de46dcad688cf2baa1a6c2448078807f0a3c444882d00ba4b84379800300e2545c33c834104f61d8401f80f3076e14ecabb839e80bb01740028071051e2224416867900c23aac2e883f5003a017c10a8423005e46744678b012baa454434d846509de42d202ec0d900ba000c38a80712a2e3aac091853b0ab61564abb8ff480bb0174379800300e219e41a08157235203ca02ec6f3000601c4a8b8c2d00c23aac2e88679068243bc03e81ed00ba52e40418a6d0ec245447b0407d80061c540388eab2a2e0d040aa8247236e0814317853b0ab255dc724405f81b21bcc00180712a2e01f40308eab062e050c0028153042a00bc19093f71112210c8ef8753024a060c061812f0f5601fc3b081ed02aa017c8a8816a80bf545c0f68155048a1e0c33c85d1187230b40a1816321de301c04388cf1e4e1a6c08c84390156017c7af408788ca11e424095ad02323b040558fc7010e359203fc003037e000c1a0810101b201c47559517220a05aa03ec0711d56000ca8b8c2d22c645b42e886792a9a029405f912f1842001423795d480e3000c1a0800504f60b5c129807f00fa01c203fc6f304f629aa03ec24100ce487c9f49641026e01fa030c00306820014030827b04a601f433e82410312019c9f4877f2c8201fea5089fb205e46fc1b38a872a1d01f6030807184f62a0a030c0050555005e33c85d10425000e00280610006005c5488070802f01fc00185d1185a018433e824b0de6036c018807d002e07bc03f80ad051e22243ed9121112221640308041000608046a98c2d1a2e322453d8513057a3204a178c9280ff01840018c2d00fe29bc056c0610cfa0014001802701c601f400b81ef006202d494d80ac816b009c002845500c219f400180e300fa005c0f7803107ce02d43f193471126141496a86f680ff000c018806100fe0a3c44487db028200c403e801703de0a3c44487db2242224442c884300060064174829119023224284859a80ff01f400b81ef0006) (ReplayFast.packedGroup 6 0x47e0638061038e030c06c81c10aaa212408f87ed0cde047408b8347292a093c092807f2aaa03fa09ac4bd038215543a985370abe0494b2f816b02de1cc43938fb9262a16f405c852524aa370c23f88ac823f1b3c083905480b7016c16280fb026901ee08e80ab0da2001c0ab811f018a054c16280fb0cf207d496980610022029403d805b026b380c47e411f82ae0474003815303ea09ec08f412b8e3a0d1c1278087019604ac00c85590ab6158400b8cc1015642f4868843b28b904ae06e824b005a01843478347049e021c11880cb0256054409a8017198212ec2ce80d9292a05cc0ce81b100e62d3408b88cf084600642b09344825704948f687eb108e04aa09ac347049e020ca7180af00422922063c0c70cf20042093c5d106d64e5475540f3814a125c00b401d823a007412080610462045c34780191d56020c0f78ed70252029200ec11d022e020c399872f10224674ac9869301e6007400a85b7086255c432a8127114249240904127a51e048628f807481e717440ae401d822e1744377811d003a018416b836a803b045c0f7919d08461a3c041853b0e4a006489087d921760c5c377801d0abe1d441a5817a803b1d4c29a81290039020e29d872f0032156c2ac80110106039c347811700c203cc8ce84231d5607bc89080eb114903ce073855b01e6047411d82310e5e004403080dd022e1a3c2ac86ef0106006439281210696073c0558017180e3aac0f7826f22423b5c3ec8125217605ac3a980d908763cc2090d1970fd242c446640f381ce03cc33880030ba2020c39780110ab2156c00c868f023a01fc00b80c300c203fc1a882d10462465c3a087eb0d0a211c0f5866481cf156400b85550ab20064079868f024214ec74680830e5e0044043905b024a1c5418090cd033a01848de80e701b20c6498541218aaa006438a853b0ab23a3444c90bb010603cc00b8753086a33049e240f38ab602aa041c5550032021c2b080ca80ab253c9e24011868201549cf80111496031c01680f3025e174457a8761215e020c0a740f381e6005c36780190a7e1c5416b834100aa0cd41a58005273e030c07d905c80ab09ec0618011024a006407980170a7e00b403f868f00aa0d2ca5e80ca81e709ec079410d8a8202aa079c3b700221302072c6d10d1d031e002810c80d310c42bb406783c6485202ac2d706820cd409b8135066600641bf853f0e2a0154031c14b02a501560088a4b0cea091412380ab03321d8462f89ae80a706cc17c402d800a001a008c0050682093cafa824504a609ec0088247287604dc37782d7054e53bc01691c5266207da016c693169a018c0f04011800a00b48e2801106821bbc1b982d7034250ec09b80e480230d04127948b2876049400c86ef000a0dcc16b802d238a068425c87151d1a0044029811d1106211c29b887510be1c7c3e88cd52bea08c43478007000605242d087c100aa2552029c34104a60b5ca778b4d2bea19840348460805b0d04002943b003257d412281250abe014c016811501e5014e08e80f280230b5ca7783730dde1c94093400595220d0402980850aaa0044063813703760014196867d064604841b780672c8244d416591cf236a1efc49394a122d61bc4089844904c6137c26341d380fe032ca8080aa83770d041209258824319f400888412b29031e02980c72bd6014c0dd80530382014c2aa949501b2545c0018019022e1a3c09080ab002e150438440c78d8a487a029c01900fe1c4ca8b80030d9a0d0402980c70482487c19b86c3069647dc04381170d0a10fa063c05303da074c3b04053810e545c0018053018e01fc389853d0d9a5072063c12500fe3274211867d04f60c8a029c053015607b4695876080a70b5c029807f015607b43b0835d018e005c29e9499008d074e0df8ed2839b350499a41bb83823b4a0b0c73700c2058c061879b0d1d04fe85d903d0bae021c0658233084619947748685276a01fa046c13b027e02344c583b10189047e9698060820f1c5400c4039849a02141a1868102c206ec01c81cd249230b42e8810703a6047c25141cd9d56093201cc24d1d56097412681610d020d0c04281cd007249e467241cd839a1d7ca74425d8376093412f85c0814302840488097188106ee32a825c823f06ec046824d010a0d0c0b08681258a1d7c2e8803925060a7c08f42698d02574c01c425f8d1e006404281c70f92157c02f425da36e093612e82ef160a052400181c7022a093212ec003022e054c0a481c70c6a1a3a126c5c7000e4b64347423d85521f62116c1c70cde008c02fc0a500c2263c065405d80be038402e41c7845a071c2df814c838f03646708ab9068a071c2aa875f016e0e3c3c340f3a0b6005a05bc3ab01e602dc13c89b2847342ec119c087195a032a117c00303f61a3a114c1e30ec508760fe81528427038c038856100f1029e29e8541014d082e2b581e32af508161fa83ce8083126402041ff892601020fec63b008107e6202804083e30fec02041e987aa01020f1c507008107862ac81fc83b319243ce41d5985a2aba0d6c5d10359074e33e835a80cf014403341cb8cf629920d1c5010345006e007801a838b17743d241c38e2a268a0daccd3008100062a28000835b19e450d41a985b60a4a0d1c54516d1067e1878c1e83371bb45ef40f9985a03e20c6c6d102c9)))) (q (q (ReplayFast.packedGroup 6 0x4b4c41981ef00aa016a016c0610f3605fc00340158e2600b4008834105ae19ec055854b00c5001600a8005023901de0618087034e01da002c0190d1e0054041809100c202ac08b800500fe005c07989a5010e159405788cd002e1f844198cc1042902be21d8eab0ea607bc40f4091802a1ddc08b4083802a001400f8061002a001403f8017002a020c043868f002a00140b1811701e603fc11881371161020e2c480c310de01de07780050ec202940418282808f108c7928018805f02bc0304015805e19bc02381150ed2011c0178115002a011c061866f005e000c33986ef0d1e005c08a8077010e032c2ce80d9029a495c0c1819d037a1fe409586a1071101de0c28757003203bc0d580de808f00bc33780cb022a01fc0578061008e154c0c8801902c2058c0484047805e045406580170e3a021c6608077008e0062057c361003d0266030808701860584078873a81234074052408d8cde00440304079846e094468d4077810e005c03b868e805f1c7433785d100f2005c06584bb005e154c00c85fd012201fc2b880990d0a1e8445588430a62108c2308459011a431a04cc0cb0032024403f85710ba21c7433786650846082400b80cb005e0064048807f0ae21b8c42388af2192211441784bb0e3a026426b91951211026633781c702c60184008814c8123174433785fd005e154c377875703ba024493583590e9d024637785d1292200bc2a98c2d0d1a1a548bb8654805f00bc00c408d80222b9a017ccc1010e005c06584bb0ba21784219871d0cde15840469447285a05243728091013213dc1eb802f24be4344415848f217614c4211866b22a2116a017c561097602bc42a882d108626ec298802f0852205c10240af8b32165c058849b104e20944028815040a0ebc017896c8123158425d8839107620b4421885713764d342cd80a4811b021c06585611982174438e866f0a56524404d8655027e214c2cb848f00e901e606a801701f20294030868f092e006203bc1310b39019e0b3800680b7005c0658cc122fe3aac001401d8032016c2c4868f003a055c002871705a2430c06c86d1113242ec06595a3014a039c03d80ef038613fc66080af29c9016e06580ab0032150434786d1003a1c5c002908500b6001c34781670039016e04387570566021c00c84bf0156150400e868f0da2037400280a5025246f406c814d0a36115c2a886bd145e157c1a6401d802a01840558967018e007416280070d1e054c05286d103ea23f402d93a71c1d00764b380fa802b2a440304005803204743378015002e01dc3f08833011a0d1c127800501b20242002c08d023a01dc00a80170d1e19bc1a3824f003a072408b800500c20b448588515024a1f6485d85d100f205ac8a8866b084608ca00ec0770fc220cc00a80170d1e19bc046811d068e093c08b800500c20b448588515024a174400e80cd01b201e40b78173037a06c48a88066819b005c048ccc125c1023603b87e110661ecc3ec8015002e12f4055811d022e04bc347871d0cde02940a682a909b2018406f84470f9205c400e81dc80ef005400b86ef023a045c34780770eae0acc0528127092e018203bc077002a005c377811d022e1a3c052855d0faa03c409390b300c101de34780c700ed01e608b811d00f2051c04140798ba219bc14b816f10ca06c40958067ab22199a00ac0ab022e0474347866f00ce005403082d102520294077824f010e01e463f82e280f3032c2b085d101ba1c7433787d90fc242ec42c8233084610dc3358597047e13fc0e640158ba2447419f81410846005411c87d880cf032c25f81170ba20474347871d00ce01e488e87bb0281019e08e866f0ab20d1c0ee945700cd01e603080cb097e045c34780a5047a1a3c03bc06105a2045c63f89ec80cf021c091806680e302440478089068a014c976406da012076c8af406ba10601a422c405d86263bfc189805d1df207e4779405d924a1c94391876d0626017477a806982b212b202ec31303e23bca019c3f71de9007e00f96410482565416b921f019a0014817877f0119007e16b921f04820cfc9bd8005003e002c09d401f800a007c16b921f04820cfc9f4867d149600cc06b80d10226132ca50403385ae487c120833f27d24dec33e8a4b0f7e528481d8112803f090419f93e90cfa292c00280330016007c02e8077012201a202ec67d149600cc00f82d7243e035c0058289003221a4092834b048200140c5806b06e210ac334847f230e155c2a980eb042614cc4228847105e22bc5d2806d00f201c402e89ba80670904002833f0066022c5cb94e680670b5c120886905ea19f41b587bf00660bca066c0f90eed01660f7827680ab006402a820d002d01560638541086603640e08555020e1b3c25e811f026a108c09b814b019a1cc43938055024a05ac0a78059154a170c4a793ce80b310cc0e080d902d60164247827d1d562cac001414f838215547dc9315115a02e423f925480ab12f42a085330abe16f427f852500a9033600381c701b207042aa817502de0494299855f019a1c8c98a85bd2466149400584fb21d5033603080c3020e093c42d807f0ff25564066414b838e031c03080c301b207042aa8107068e19f4a4a824f024a01fc38f87ed2aca1a3a09bc0d9018e071c03081c10aaa19bc08e8347292a093c092816303a5) (q (ReplayFast.packedGroup 6 0x4714013cc432981001e00b8001002204740038eab03de1744010868f0e3a19bc0658079011a029401787a10d0a19942119325108a210c8588855004d00be00080cb115622bc3ed8859004f0ba410580d92af2021a008c011021a1a3c00880cb003a009c2b8807e804f12fc38a86d1062240f400e892b004e1e8403f40278846579c00b4011800e009c008802f02da00c434786d10002032c25f818b002e19fc01085570006578c07d82c503de06d41308ae704621184211933d296e01fa018c0010302005a017c7150022062c91a868e804f009c29e8087000208340c54027804e01fc00e868f00c21c5416880170002430c9d192d2804f009c03080cb01ca43c2013c7370006005c000818b0a8200bc01f80b500ca055401386e30ae24dbc86482d103de5102017c0610a82062c00b80010d1e00c40f7936f0155009604c80ca802f010c0128001005e000c00b85590ec20a5a021c001041a00ba018d1210fb240f416883511b8200c43718111219100be00b802f00aa010c0528019203a032a02ac02f004a000c0b1402f804a00ba021c07f004b000400e802100aa0524012804300aa000400e80210c9a103400b85570d064294807805b00e60d1c5398aa280b7032c00e801700aa0004010864d081a155c34190a5201e016c001808701e2078c7e181192061016e06e801d00de000202ac00101a60072029c0030185010e00e80170002155c19f801106ee09040458a090d8a4ddc81d8338802f0314001c017003a00042ab82270042000c47684a10cad005e00c8017038e032c021868f010a014c03f857100bd014e1b08043800e014c0218715002e071c0c5827b00aa04740c680ac80ab005c13d818b0e2a071c34786d102ca032c00b807f0ae208b2029c001041a005a021c5410cea1c5400b827b038e0634347402d8a7a078c114945d0fde1a14211866f23a1005e13d8153002e00b433f868102ae0404337868f0da21c7c3f180612a62001a016c01700020064109857d005a008434186570c8604b41038fe0805b1a3c33e807a802f040400b802d0085012e28f90208087006405381170f72000c09f88988073084c2be9012805b005c001930f0b9e17e418784ad0006559c3b24017800600042ab8021002e578c03581d5061e000401087650c62417c00c82131df9005e00080210c86195c1878019042615f480d40038002000c00b8043068600e401180210baa012c0168d8b0d3630b475591b71022233c6a0826708f228dc259872521f9012e0018017008600e401181ad236d00b60018043007200b402580010046175461685d117963642025c0010006010c00b8039004617546168d4100420d0c2ac8269038a3442016c003008600e401180010baa17446168bcb005a147c80f402d800200b42708074805b010c01c80010006005c34780230ba247dc00c82131d5620448a8823103de30b44ef802d01da1df40e280531e16049476b8060805b036402f40238d02052432a821d18a6008c01640438002000c0218021002e015402586851d5606b446790ef2b560482025c0430006005c0258055035a00040218021002e000c75590ef18762c0434d81208097000c0258eab22a22042025c05500063aac0218017000617d42fb90ef0002008440888cf229e4c844778019042615f4ad5903920523dcc221804a80ab46dc001404b800200840554043800619542fd8149043a195400190ef07de008c0218153004a071c0008f832236308c57240438292087432a802d895a048c816802583d2032a011c5d30001005e0018001003a1d6433f80250aae008420786c10d7607cc946400380022c1400b801d0aae089c096868f0292000c2e3801d0002155c11381150bda21ac3f1912112ce018200bc07f002e062c389824d02922c14327868f0006171c00080cb010e054c2b5834f045e4d9c055866f0aae008485281e91fba403c81a8195002a4a5457240178e2609340a48b050c9e005c34780030002021c0a9834f1a5602aa00bc0030b8e04b410381150d1e385c2f6936710d6062c3f180c72242018200ac09f21b100161a1868327e2318c403400181ba0054016833d000227ac03f4001800200b40088023010e522c00b86cf000a1c4c4418833019605344dd402d8d1e018400b802d014a1c5c00291b0805b018438b80232916000400b86cf000a1c7c3f187ed005a012c347402d804600b4001806129160014347814525a500b600280170d9e000403080232916035438b868f0e3e1f8c0334023800200b400a868f002e19fc011806106ea032c0e390d30fc220cc25d80c109ad00b60008015002e00b4030867b004500b6016818b0196000c34784bb038e434c3f08833259e02cc26c402d8ebe0952000c153005a005400b80ab0a961b3c002801d00fe1c4c38f87e30086021404380010195010e3478017002a0294a3e836100c100b634780170156152c3678005003a01fc389871f0fc60054003953104f6018200ac68f005a092c00a80a50186062c0028131237a505403080df003e00740c2808717d639ba016c68f018a00540528017000a31fc083963e802b001400b80c3002a01fc00e83750d1e004403080430059004633d8010805b1a3c00b8375000a4b4c3478081000d005634780c30e6e1c4c00b86cf000a00540308163005a02ac2a58883237a) (ReplayFast.packedGroup 6 0x12ec0f4856b1fda1f62022c01f00522acc000801f0b7e35a4a458029004600e4b0492d30cde00fc01186d10b8a0062017c023003e07d416f802914b900b600380290046007c0fe90511ae9005e0038235005d001e00080290046007caf9946d260218bc0a980070b7e522c6b48acf1b7e02cc22640078002005c980862f28da57cc016801f0b12522c0a98023000e36540598444800f0004011859d009e2604003402d8002007c2c4948b002e054c980862f28da1804002802321ae13fc6ab8d7b1ade15ac38981fb069e0ba49af87d9107222ac00c90bb0e7e4ed41049361053a11c200bc001260218bca3695f3003e071ca4580050052008c36890d702a600e401f87130ad601144ea8ab31ade07ec099957f176619bcaae80190afa00b42e28fd7091e31e4522832b0652005a022c0010e2600e400f8153038e522c01190d709fe038456b81fb026602cc52e81a305921a1441a87e30ed60f9a01fc0050052008c00f8d7b01c22b7a01cc01f00462afc0708d568067000486b80390b6602f40149071096a310c23c8032807300042df8001095a00e420483430d0600fc76c4039800200e4a36801f2916123c00290d709fe1d7418e83a1040e0d2c75683d905ee17cc2ba403980021bac000803f007212b4002875d0e16194433f8bbb011e02fc1d585d1009a3aaa01fcc43095a00a422780191e6604f4951852e8073310c014890f017241bc019c13d004b14bc00c4005800a00e4019801f0176008c0128bb318f20b440a9944f0fb242ec00c801f2b46355a012c001004600e484f862f003e1db4a4580bb21ae13fc07092cb004a1ab435782cf05a2135c3c9887910621a14108822b10ce184464740258002008c01c80e121ae13fc17287e110664b8400c4005806600140128b67007d00160008039003e02ec01190d709fe46140498095012e27544e18979003200141688058807f00fc77c40438cde096201fc001213e1db486b84172b763c1444b4039800200cc84f862f003e02ec014802321ae13fc01c8a7f15660b4425d8025007e2b5ca368adb02a61b940f4804314ba513c3ec883703be13da021c0010052238c44b403f8002007c55988e30eda522c01190d709fe02cc92f883110be466c44b8a5c807300a455f4033800200a4019876d159d00ce00080230eda007c05d8c891ad2522c86b84ff01c251f4018c7e11066135c25d8d8c80571b843718d9a805306fc0188025005612b4014402b8b7e0002014c001068a1d741d58031005209cc01283a50286435c017802b02162604b1d402fa5fe0002015c0010eca420c3ae90570056467c8cc845d148900ae21c8e951de638dc7348045005605e40544029800200940188029010a12b41a2875d07560b0418d83a5054600cc05b801902be05a408d810300020bf400f92ff0eca00440174033800200a41a2875d07560e94019803904d64ba40ad8001068a1d741d5802904d600640128031010a12b4160831b074a0a8c3b292ff005e415cb3c403980520d148d2403382ea05ac08d82170cb100a60a38001004a00c41a2875d0756470c8b683a521ea050c2df91790eca420c21c8efd1d5a3a540228e3702fa00a2017c765005e441c297403180021d741a283a507560a8c01881ed22da0b1c8b189e500e203a4875402fa33e10643b240238002095c0118033005e253c608403380020c542df8023095a30fca8d900a804700043c78022806300043ae81b68047008c012c2570001008e0118025188a5774000402f803e3072012c01f183a0094017800121ae0c54a3884ff185629c462586e503d24b142af80331ced00be1ba80010eda0c5484f862f187e4b142af802f0d0a1e4a017c00121ae13fc6158c4b03d21fd2012c001003e30ac2df948b187e312c627800103d21b9425d90d709fe15ac7448839107629c4416884310ae0bc426b40238002095c0008315004616fc61f801f2916435c27f8c2b183a29c425d80b309aa20c4415885f207a00940a992f116e60db400c8c4f0f42011c3b3402580020c542df8c3f003e307405980250bc208d2012c001003e307461590d709fe1d7484f93010e16313c62586d90ad607a473b4023800218bc31993011895007e58a8000803b32fc000401ba0de467c3b240179e2a3cac1fb8f1e80270fbc3b2401180021ba40c784c704b5001e0a981fb1915000e3b680018022000400b80070ba2000c06e86810036284c08440118002005c003800301ba0aea001c017185a000c00b80011b6a001a001c017000e000400985d51a82000c0088737003e1a3c28f84e700320364071805e8027004439b801d095a048c009801901c615f481b808703c6032a009c013002e4bac0034013803a048c256800300221cdc3b080070d1e005c00081ef040235040118025023247d4167801905c6038c2be87e31f8a004c00880070d1e1b440018713031601dc38f402580221cdc01c8018803b000c00380110e6e007c0124011802200740178086803b005c0008905003a036a017c0170002001c03f82bb00390046000802f00420042017c589002e001c000802f006224145a58d4121ce075410d4031803a01f2017c4330021001e00380528023007403f400780320044337811d000e01fc017801700022414037402f802e000401081a50136155c00180fb0caa0b140cd868d036a))) (q (ReplayFast.packedGroup 6 0x11c029803a8027004c01e40158042081c0228177014e3f2a009c021009e00ec01f87230e4a010400984f31b3e00541f1801f09c61b04050401f80320234a4586990042081c027803f0c5e00ec3918045003e1c4cabe80a1253e1b0c182928706964c740c44015809e00ec391806f00d9004e010804f007e0104317808d008a3be4009802b002a027c7fe4015811a01bc00a8086805700841038efb008a163c17b8fd5016a3f2a009c0970042013c01f8041040e00ec3928723011a011400f802b00d20b5c03980750d0a02bc18283c10696004c34c948b08b2367c7e64075811a01bc2be848c80e7023403a40698146013c01d8723011a00840228069115a072c21180b680d301bc002804f00761c8c01f8021015e12147f190410449008601e8073004211fc244841a8043013c01d8073007a01a439287230042127c27940218106157c0398095011a3bec0108ec1010a02dc0588423200202ec246408580e600f41f18069009e00ec391802100de55f40508241000a4102041c08d00de15f477e4075884610ac05b4073809e00fc01e807508263bd40108efb007a01a4027803f00ea104c03980851dfa13b41e18d9a80e700f4034806f00e6020a042c08d004201bc7714083809e00fc01e804100d200ec3938723004201bc83995d31fc60a6203ac04f007a01a401d872300de01d4036c38b07e500f6046803c804300840368091012a45c2036c085009e00ec3938723007e0234041806c810b013c01f808d01090086027808d007600fc77d87230e4e0084042d29f008e00f2010c085050e0a14048809505421e7c94e932f1df2011c054401f81560274034806f1bae0274037808d008218bc77d8153189e374c6e48da303f614046bd8021003e18b405e8264813b3bec046806f1b92078c0378da280a7014c01e4083808200f200fc06f1df2020c2568d8b00d21a6c05f801f013a02ac20983c31bad02ee25680691dea183405d84ed1b3502fe02080aa803f01bc10383d9003d02f62ca8efa817701bc05d40b780de02dc03a80bb9c663bf204fd01b0082081c04f8bc11fad021e8bc80870b0902de77a8efb09da02c47fc80b71df211e42598fbb0b223632058c03d00d23bd477d84ed1b36029c0588ef9016f163c6c640b180d201bc6c5869b013a3b043068f00813b4a7c94a804f22be00ea034c04700bd00f601e80b11df60fc404e403d9df6013401d87230e4a00f477c8069013902d627680a6816300f477c4087832e021a057c06f253e2a6c157804f03ce3b3c391803a807b3bec01e8ef2813b3bd404e8ef2815b0c2418182d700f902ae027803e815303d477a405d8cfe1942000c05d0001001600290e8814f001481f40a5800a4d4a04fc0050b7102660028e80812b001481740939a320002048c005226d023e0029654811b3f4c000408b999e0002043c1e50001021600292ba81070014ac54081a8e2000203fc0051cbd01f6002870280f700148a14079800a25c203bc915000101ce00289fa80e34a44000406f913a0002035d3a90001019e9f1800080cb4afc0004063a13e0002030c8b50001017e83d800080b714a400040598a4e000202ac7550001014e3ad8000809f1bac000404d8dd20002025c00506f901263228000808f19240004045800a0b12020c64b000100fe387800080771c3400040398e02000201ac313000100ce00081db006a088437580ce800f001c5594031800a32ca017cbc11d2500b6000805d0c3e1d92014c0010eaa1ba482b81d90e9a1d3c1f4906c8047000427f8ea1030d007e00287970661005e29080008027012c888400782a60004003876d1ad1001e00380010626355c00b80131af6427c0ef8005000218bc3aa8c1d1aae078c65581a70dd655ec42a885710ba1f6c41d886d0ffe44f41c2838917660d2c3a788690d1a0f9cafe8d750446184a009c00503c632ac0d3820b0e76492c429885d18f20d2c81e87ff276a44f43428a951765001e00280010dd6355c00383130a5250dc60e9049113a1c346ba8d7b0e461b942b58012800f00140008cab034e0e243fc87db0b12005c3758d570626594c2949437183a35bc00f889d0e1a35d40fd80071af61c8c37283e7176615ac024401f800a38344428e1a802f075c0004013800a32ac0248c7906a23914ae24007a7ae5292002c001062a054c000802d002e095c011898125fe18bc0178013008207fc01484e50002095c003800521ae13fc00f87df0fb21f84433903d106e20cc4dd8d752bfa35ec63c86e50ad64ed439f84f70c2613f414d8357019200ea014c001005a007c2df948b21ae13fc01487e11066355c8e384d68027000412b898100664bfc01690d709fe004c3c44029800200b4011898121a63202009c00104ae001c014801f2c32004a017c0011302007c2df948b21ae13fc6b480310f5100b60038029008e2b6c0008047005e005c12b802d000226041a1801f0b7e095c01480230da2435c27f8039007e2b3c55996090dc612ec2b581e90e260b4402284f707ce20e40f7961d10fd011e01180e1000216fc00f8d69002e00bc1a18257005a001c0148023007200fc6ba95fd1302112c022c0010ad6435c27f87df0fb2219c81e88370c261cfc108834b033d00be017800104ae007c2df80070052008c86b84ff130201140708039007e2b3c56d83e70dc6) (q (ReplayFast.packedGroup 5 0x10e44e14001800200140408063000600a2002c00100c6002c3ca8765000a02e4004400580161d9400380010006563c00d80048013001c005800f0002018c01085f500061d94256805d009e0de494a8ffb06e60dec02a800d0126002409c8359052a233c00c874b0a5d0036027800106f24a547fd801321de00340858030801f013c0008379252a3fec3b2837306f6000c05281bd0021003600980170236131c10c40098002018c2fa8003003a12b40098017009e4b6c3be809321fe03dc00480a528f5002e00080030eca0074003800100aa022c0018765095a0dcc1a58013002e522c031800b001e3ab4006804300f200bc07e400d8002000c00684ac801f000402a808b040e00363418ee8801700041bd876508f2000c2bf8070800f0004031806120ae1d9400080650006009a002c47f00d5000600f800b0026016c0028001014a01fc016800c80033a54005801300b600040248017000a3bcc00380b301310016009805b000200e40078005002a008c009810b0016016c0008049009e1d9430f85b1037200940c98032804b002c9d6807b03a1008e256892f188607b402540158026003c002810b0016016c00080770c3e008c3b28ef11886023c82f8014801f002c009805b0002013c08781b1037a003c03b92ef2ade06a430f821f00ce00463b2907119ae43ac012400f8022004c087800b00b600040248039036e07b41038045001e0bec0e840118016004c02d80010092013c2568ef90eca59dc30f8615001a0a8c55b8a45250d0016009805b0002005c005811b020600ac17e8005095a00443b24005823600ac17f801305fa4aac08181050016016c00080490072495c0f682070096001401b82b10d6e090a015c11b005605ac019890f0dfe0092019c0190026016c3b290830afa14ba015c11b02060414005801300b60004027802b095a1d9430f87b721d500ae009805b000200e408d8103020a07b4875400b8026016c000800b0f29003e0278309060e0ab403e400b8066004c02d80010136004c02d8001006617d401c804f0eca12b4621892f20be4a540d7800b05ae511401d804f04c6006409d852e8017004c02d8765188624bc94a804f095a3c14005804b2a8a31742168d44801b013c009810f0159002e019801300b6003c1f7802b125e000448585f50406002c00682490077004c00b84c700cd00ce009805b0ca20002018c4cb009e083c01985b08057004c02d876480431944031401f80b2004a00ace691dfa3b8477a838109ea00c2009c08d007a01bc00980211df602ac0208413040e054c00a801f1faa13c42768e690dfe3f5a00fd5d91355004e009804d00be) (ReplayFast.packedGroup 0 0x1a801300b6000c000805100ae022404b8f05096a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36001 : (runProg 6 (evenMask 217) (s36001,get4 s36001 0) p36001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h107 h109 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36001 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7696 u28 28),(R u1 Z12 1)⟩,⟨Z897,Z4649,Z897,Z897⟩,⟨Z1826,(R Z5358 u90 90),Z1826,Z1826⟩,⟨Z2613,(R (R Z6026 u4 4) u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z308 7),Z3837,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1124,Z4978,Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2816 126),(R (R (R Z6769 u4 4) u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4163 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1386 91),(R (R Z5081 u84 84) u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2243,Z5687,Z2243,Z2243⟩,⟨Z3114,(R (R (R Z6847 u4 4) u28 28) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u7 Z719 7),(R Z4434 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z5228,Z1614,Z1614⟩,⟨(R (R Z2450 u107 107) u109 109),(R (R Z5791 u107 107) u109 109),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3375,Z7155,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3677,(R Z7806 u98 98),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z4702,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z5381 u90 90),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2651,(R Z6622 u98 98),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),Z3877,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5004 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,(R Z5600 u109 109),Z2058,Z2058⟩,⟨(R u57 Z2940 57),(R (R Z6789 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4223 u109 109),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R Z1470 u30 30),(R (R (R Z5135 u56 56) u84 84) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u76 Z2284 76),Z5715,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3200 126),(R (R Z6867 u4 4) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z768,Z4490,Z768,Z768⟩,⟨Z1653,(R Z5259 u107 107),Z1653,Z1653⟩,⟨Z2481,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2481,Z2481⟩,⟨Z3428,Z7338,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1058 117),(R Z4911 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1936,(R Z5401 u90 90),Z1936,Z1936⟩,⟨Z2682,(R (R Z6727 u4 4) u68 68),Z2682,Z2682⟩⟩,⟨⟨(R u1 Z389 1),Z4055,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R Z5027 u107 107),Z1222,Z1222⟩,⟨(R u57 Z2097 57),Z5636,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2961 121),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4279 u90 90) u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u126 Z1536 126),(R (R Z5158 u84 84) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2356 62),Z5737,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R Z3235 u64 64),(R Z6922 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z4543 u56 56) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1718,(R Z5284 u107 107),Z1718,Z1718⟩,⟨Z2505,Z5841,Z2505,Z2505⟩,⟨Z3505,Z7471,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z270,Z3775,Z270,Z270⟩,⟨(R Z1098 u30 30),(R Z4938 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1975 u98 98),Z5526,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u117 Z2761 117),(R (R Z6749 u4 4) u68 68),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z459,(R (R Z4111 u56 56) u120 120),Z459,Z459⟩,⟨Z1296,Z5056,Z1296,Z1296⟩,⟨Z2175,Z5665,Z2175,Z2175⟩,⟨(R u57 Z3029 57),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z690,Z4382,Z690,Z690⟩,⟨Z1582,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1582,Z1582⟩,⟨Z2402,(R (R (R Z5765 u56 56) u109 109) u120 120),Z2402,Z2402⟩,⟨(R Z3315 u120 120),(R Z6996 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4595 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R Z5329 u90 90),Z1791,Z1791⟩,⟨Z2560,(R (R Z5962 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3569,Z7564,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R (R Z7742 u28 28) u98 98),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),Z4666,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1835,(R Z5363 u90 90),Z1835,Z1835⟩,⟨Z2629,Z6134,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z318 71),Z3859,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1128,Z4984,Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R (R Z5569 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R Z6774 u4 4) u68 68),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u91 Z1391 91),(R Z5102 u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2248,Z5693,Z2248,Z2248⟩,⟨Z3118,(R (R Z6851 u4 4) u68 68),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z725 7),Z4445,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5241,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z5796 u107 107),Z2454,Z2454⟩,⟨Z3384,Z7224,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R Z7816 u98 98),(R u1 Z41 1)⟩,⟨Z983,(R (R Z4722 u56 56) u120 120),Z983,Z983⟩,⟨(R Z1894 u53 53),(R (R Z5385 u90 90) u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2661,(R (R Z6713 u4 4) u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z336 7),Z3881,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z5010,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,Z5611,Z2071,Z2071⟩,⟨(R u57 Z2944 57),(R (R Z6794 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z609,(R (R Z4241 u56 56) u120 120),Z609,Z609⟩,⟨Z1481,(R (R Z5140 u84 84) u109 109),Z1481,Z1481⟩,⟨(R u76 Z2288 76),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3204 126),(R (R Z6874 u4 4) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z778,(R (R Z4503 u56 56) u120 120),Z778,Z778⟩,⟨Z1657,Z5266,Z1657,Z1657⟩,⟨Z2488,(R Z5818 u109 109),Z2488,Z2488⟩,⟨Z3445,Z7364,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3741,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R Z4915 u84 84),Z1070,Z1070⟩,⟨Z1946,(R Z5407 u90 90),Z1946,Z1946⟩,⟨Z2700,(R (R Z6733 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z402 1),Z4075,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1232 u120 120),(R Z5034 u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2136,(R (R Z5650 u56 56) u120 120),Z2136,Z2136⟩,⟨Z2965,(R (R Z6812 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z657,(R Z4292 u90 90),Z657,Z657⟩,⟨(R Z1547 u90 90),(R (R Z5163 u84 84) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u62 Z2364 62),(R (R Z5744 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3255,Z6931,Z3255,Z3255⟩⟩,⟨⟨(R u76 Z801 76),(R Z4559 u109 109),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1726,(R Z5291 u109 109),Z1726,Z1726⟩,⟨(R u57 Z2521 57),(R (R Z5851 u56 56) u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3524,(R Z7502 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z288,Z3782,Z288,Z288⟩,⟨Z1105,(R (R Z4943 u90 90) u107 107),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5532,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R (R Z6754 u4 4) u28 28) u68 68),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4124 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5063 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2187 u98 98),Z5670,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u121 Z3046 121),(R (R Z6833 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z696,(R Z4391 u109 109),Z696,Z696⟩,⟨(R u91 Z1586 91),(R Z5197 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2406,(R (R Z5771 u56 56) u120 120),Z2406,Z2406⟩,⟨Z3321,Z7006,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1803,Z1803⟩,⟨Z2579,(R (R Z5978 u4 4) u68 68),Z2579,Z2579⟩,⟨Z3593,(R Z7595 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R Z7754 u28 28),(R u65 Z24 65)⟩,⟨Z917,(R (R Z4683 u56 56) u120 120),Z917,Z917⟩,⟨Z1849,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1849,Z1849⟩,⟨Z2635,(R Z6362 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z322 71),Z3863,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),Z4992,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2032,(R (R Z5584 u56 56) u120 120),Z2032,Z2032⟩,⟨(R u117 Z2864 117),(R (R Z6781 u4 4) u68 68),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4184 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u91 Z1427 91),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2256,Z5700,Z2256,Z2256⟩,⟨Z3123,(R (R (R Z6858 u4 4) u68 68) u98 98),Z3123,Z3123⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4459 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1638,Z5247,Z1638,Z1638⟩,⟨Z2461,(R Z5801 u107 107),Z2461,Z2461⟩,⟨Z3390,Z7301,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,Z7828,(R u65 Z66 65)⟩,⟨Z1023,(R (R Z4727 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1919 u109 109),(R (R Z5390 u90 90) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2668,(R (R Z6718 u4 4) u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z343 7),Z3886,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z5015,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u120 120),(R Z5620 u107 107),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2948 57),(R (R (R Z6798 u4 4) u68 68) u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z621,(R Z4258 u90 90),Z621,Z621⟩,⟨Z1490,(R Z5146 u84 84),Z1490,Z1490⟩,⟨Z2316,(R Z5726 u109 109),Z2316,Z2316⟩,⟨(R u126 Z3208 126),(R (R Z6878 u4 4) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z785 76),Z4511,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1672 1),Z5271,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2497,(R Z5827 u109 109),Z2497,Z2497⟩,⟨Z3454,Z7385,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3757,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1080,Z4923,Z1080,Z1080⟩,⟨Z1953,(R Z5417 u90 90),Z1953,Z1953⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6739 u4 4) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4083,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5040,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2149,(R Z5655 u109 109),Z2149,Z2149⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6816 u4 4) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1557,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z1557,Z1557⟩,⟨(R u126 Z2386 126),(R Z5754 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3260 u125 125),Z6975,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z808,Z4570,Z808,Z808⟩,⟨Z1765,(R (R Z5300 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5860 u56 56) u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3534,Z7519,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z292,Z3789,Z292,Z292⟩,⟨Z1110,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1110,Z1110⟩,⟨(R u7 Z1993 7),Z5541,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),(R (R Z6759 u4 4) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4139 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1372 91),(R Z5067 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2198,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2198,Z2198⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z702,Z4404,Z702,Z702⟩,⟨(R u91 Z1591 91),(R Z5201 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2413,Z5777,Z2413,Z2413⟩,⟨Z3326,Z7031,Z3326,Z3326⟩⟩,⟨⟨Z866,(R Z4623 u109 109),Z866,Z866⟩,⟨(R Z1816 u107 107),(R Z5346 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2585,(R (R Z5994 u4 4) u68 68),Z2585,Z2585⟩,⟨Z3609,(R Z7647 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3666,(R Z7764 u28 28),(R u65 Z29 65)⟩,⟨(R u91 Z954 91),Z4690,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1865 u98 98),(R Z5375 u90 90),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2645,(R Z6493 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z327 71),Z3873,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z4999 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,Z5591,Z2048,Z2048⟩,⟨Z2869,(R (R (R Z6785 u4 4) u68 68) u98 98),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z591 76),Z4211,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1459,(R Z5121 u84 84),Z1459,Z1459⟩,⟨Z2280,(R Z5709 u109 109),Z2280,Z2280⟩,⟨(R u62 Z3181 62),(R (R Z6863 u4 4) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z751 71),Z4470,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1646,Z5251,Z1646,Z1646⟩,⟨(R Z2477 u64 64),(R Z5806 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3422,(R Z7333 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7847,Z88⟩,⟨Z1051,(R (R Z4905 u84 84) u90 90),Z1051,Z1051⟩,⟨Z1928,(R (R Z5396 u90 90) u109 109),Z1928,Z1928⟩,⟨Z2675,(R (R (R Z6723 u4 4) u68 68) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3963 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1193,(R Z5022 u107 107),Z1193,Z1193⟩,⟨Z2083,(R (R (R Z5629 u56 56) u109 109) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2953 121),(R (R Z6802 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z646,(R Z4271 u90 90),Z646,Z646⟩,⟨(R Z1498 u125 125),(R Z5151 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2321,Z5732,Z2321,Z2321⟩,⟨Z3231,Z6905,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z791 76),(R Z4523 u109 109),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1703 65),(R Z5279 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2501,(R (R (R Z5836 u56 56) u109 109) u120 120),Z2501,Z2501⟩,⟨Z3470,(R Z7424 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z247,Z3762,Z247,Z247⟩,⟨Z1089,Z4930,Z1089,Z1089⟩,⟨(R Z1971 u98 98),Z5522,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u117 Z2746 117),(R (R Z6744 u4 4) u68 68),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z440,Z4095,Z440,Z440⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5046,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2161,(R (R Z5660 u56 56) u120 120),Z2161,Z2161⟩,⟨Z3018,(R (R (R Z6821 u4 4) u68 68) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z683,(R Z4310 u90 90),Z683,Z683⟩,⟨(R Z1574 u27 27),(R (R (R Z5180 u56 56) u84 84) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2393 126),(R Z5759 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3294 126),(R Z6982 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4586,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1782,(R (R Z5310 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u121 Z2547 121),Z5868,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,(R Z7529 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z296,Z3824,Z296,Z296⟩,⟨Z1118,(R Z4971 u109 109),Z1118,Z1118⟩,⟨(R u71 Z2007 71),(R (R Z5548 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z6764 u4 4) u68 68),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z493,(R (R Z4154 u84 84) u107 107),Z493,Z493⟩,⟨(R u91 Z1377 91),(R (R Z5075 u84 84) u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2212,(R Z5681 u109 109),Z2212,Z2212⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R (R Z6843 u4 4) u28 28) u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4412 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u91 Z1597 91),Z5223,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2435,(R (R Z5786 u56 56) u120 120),Z2435,Z2435⟩,⟨Z3337,Z7115,Z3337,Z3337⟩⟩,⟨⟨Z878,(R (R (R Z4640 u56 56) u109 109) u120 120),Z878,Z878⟩,⟨Z1820,(R (R Z5354 u90 90) u107 107),Z1820,Z1820⟩,⟨(R Z2607 u98 98),(R (R Z6010 u4 4) u68 68),(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3615,(R Z7691 u28 28),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R (R Z7733 u28 28) u98 98),(R u1 Z13 1)⟩,⟨Z909,Z4651,Z909,Z909⟩,⟨Z1829,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1829,Z1829⟩,⟨Z2616,Z6059,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z309 7),Z3840,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1125,Z4980,Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R Z5560 u109 109),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2818 126),(R (R (R Z6771 u4 4) u68 68) u98 98),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4168 u84 84),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u91 Z1388 91),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2244,(R (R Z5690 u56 56) u120 120),Z2244,Z2244⟩,⟨Z3115,(R (R (R Z6848 u4 4) u68 68) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z720 7),(R Z4435 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5232 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u109 109),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3376,Z7156,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R Z7808 u98 98),(R u65 Z34 65)⟩,⟨Z971,Z4704,Z971,Z971⟩,⟨Z1871,(R (R (R Z5382 u90 90) u107 107) u109 109),Z1871,Z1871⟩,⟨Z2656,Z6666,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),Z3878,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z5005,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,Z5601,Z2061,Z2061⟩,⟨(R u57 Z2941 57),(R (R Z6790 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4227,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R Z1471 u30 30),(R Z5136 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2285,Z5716,Z2285,Z2285⟩,⟨(R u126 Z3201 126),(R (R Z6868 u4 4) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z772,Z4494,Z772,Z772⟩,⟨Z1654,(R Z5260 u109 109),Z1654,Z1654⟩,⟨Z2482,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2482,Z2482⟩,⟨Z3430,Z7347,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1062 117),(R (R Z4912 u84 84) u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,(R Z5402 u90 90),Z1937,Z1937⟩,⟨Z2686,(R (R Z6728 u4 4) u68 68),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z392 1),(R Z4058 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R Z5030 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2117 121),Z5638,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R (R Z6809 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,(R (R Z4282 u90 90) u109 109),Z652,Z652⟩,⟨(R u126 Z1541 126),(R (R Z5159 u84 84) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2358 62),(R (R Z5740 u56 56) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3242,Z6923,Z3242,Z3242⟩⟩,⟨⟨Z798,(R (R Z4544 u56 56) u120 120),Z798,Z798⟩,⟨Z1720,(R Z5285 u109 109),Z1720,Z1720⟩,⟨Z2506,Z5842,Z2506,Z2506⟩,⟨Z3509,Z7472,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z284,Z3776,Z284,Z284⟩,⟨(R Z1101 u30 30),(R Z4939 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1976 u98 98),Z5527,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u117 Z2764 117),(R (R Z6750 u4 4) u68 68),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z460,(R (R Z4112 u56 56) u120 120),Z460,Z460⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5057 u84 84) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2183 u98 98),Z5666,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u57 Z3030 57),(R (R Z6830 u4 4) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z692,Z4383,Z692,Z692⟩,⟨Z1583,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1583,Z1583⟩,⟨Z2403,(R Z5767 u109 109),Z2403,Z2403⟩,⟨Z3317,(R Z6998 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z849 65),(R Z4599 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1792,(R Z5330 u90 90),Z1792,Z1792⟩,⟨Z2567,(R (R Z5966 u4 4) u68 68),Z2567,Z2567⟩,⟨Z3570,(R Z7578 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R (R Z7743 u28 28) u98 98),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4671,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1839,(R (R Z5364 u90 90) u107 107),Z1839,Z1839⟩,⟨Z2630,Z6286,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z319 71),Z3860,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z4985,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R (R Z5574 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2851 u53 53),(R (R Z6775 u4 4) u68 68),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u91 Z1392 91),(R Z5105 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2250,(R (R Z5695 u56 56) u120 120),Z2250,Z2250⟩,⟨Z3119,(R (R Z6853 u4 4) u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z733 71),Z4448,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1634,(R (R Z5244 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2455,(R Z5797 u107 107),Z2455,Z2455⟩,⟨Z3385,(R Z7254 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R Z7817 u98 98),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),(R (R Z4723 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1900 117),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2663,(R (R Z6714 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z337 7),Z3882,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z5011,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R (R Z5614 u56 56) u120 120),Z2074,Z2074⟩,⟨(R u57 Z2945 57),(R (R Z6795 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z615,(R (R Z4242 u56 56) u120 120),Z615,Z615⟩,⟨Z1484,(R Z5141 u84 84),Z1484,Z1484⟩,⟨(R Z2289 u107 107),(R Z5723 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3205 126),(R (R Z6875 u4 4) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4504 u56 56) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1658,Z5267,Z1658,Z1658⟩,⟨Z2489,(R (R (R Z5820 u56 56) u109 109) u120 120),Z2489,Z2489⟩,⟨Z3446,(R Z7375 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3753,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1076,Z1076⟩,⟨Z1949,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1949,Z1949⟩,⟨Z2706,(R (R Z6735 u4 4) u68 68),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z418 65),Z4078,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5035 u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2140,(R (R Z5651 u56 56) u120 120),Z2140,Z2140⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6813 u4 4) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z663,(R Z4294 u90 90),Z663,Z663⟩,⟨Z1553,(R (R Z5164 u84 84) u107 107),Z1553,Z1553⟩,⟨(R u62 Z2365 62),(R (R Z5750 u56 56) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3257,Z6965,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z802 76),Z4562,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1729,Z5292,Z1729,Z1729⟩,⟨(R u57 Z2522 57),Z5852,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3528,(R Z7512 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z289,Z3783,Z289,Z289⟩,⟨Z1106,(R (R Z4944 u90 90) u109 109),Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R Z5534 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R (R Z6756 u4 4) u68 68) u98 98),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4127 u84 84) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u91 Z1368 91),(R (R Z5064 u84 84) u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2188 u98 98),(R (R Z5672 u107 107) u109 109),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6834 u4 4) u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z699,Z4399,Z699,Z699⟩,⟨Z1588,(R Z5198 u90 90),Z1588,Z1588⟩,⟨Z2407,Z5772,Z2407,Z2407⟩,⟨Z3323,Z7016,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z856 65),(R Z4614 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u107 107),(R Z5339 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2581,(R (R Z5982 u4 4) u68 68),Z2581,Z2581⟩,⟨Z3595,Z7602,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R Z7760 u28 28),(R u65 Z25 65)⟩,⟨Z924,(R (R Z4684 u56 56) u120 120),Z924,Z924⟩,⟨Z1850,(R Z5371 u90 90),Z1850,Z1850⟩,⟨Z2637,Z6386,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z324 71),Z3864,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z4993 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,(R (R Z5585 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u117 Z2865 117),(R (R Z6782 u4 4) u68 68),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4186 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5113 u84 84),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2259,(R (R Z5705 u56 56) u120 120),Z2259,Z2259⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R (R Z6859 u4 4) u68 68) u98 98),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4462,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,Z5248,Z1640,Z1640⟩,⟨Z2463,(R Z5802 u107 107),Z2463,Z2463⟩,⟨Z3412,Z7314,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,Z7829,(R u65 Z67 65)⟩,⟨Z1044,Z4730,Z1044,Z1044⟩,⟨Z1924,(R (R Z5391 u90 90) u109 109),Z1924,Z1924⟩,⟨Z2669,(R (R Z6719 u4 4) u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z344 7),Z3923,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1177,(R (R Z5018 u56 56) u120 120),Z1177,Z1177⟩,⟨(R Z2080 u120 120),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2949 121),(R (R Z6799 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z626,(R Z4263 u90 90),Z626,Z626⟩,⟨(R Z1495 u125 125),(R Z5147 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2318,(R (R (R Z5729 u56 56) u109 109) u120 120),Z2318,Z2318⟩,⟨(R u126 Z3209 126),(R (R Z6879 u4 4) u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z787,Z4514,Z787,Z787⟩,⟨(R u65 Z1698 65),(R (R Z5274 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,(R (R (R Z5829 u56 56) u109 109) u120 120),Z2498,Z2498⟩,⟨Z3456,Z7386,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3758,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z4926,Z1082,Z1082⟩,⟨Z1954,Z5510,Z1954,Z1954⟩,⟨(R Z2716 u84 84),(R (R (R Z6740 u4 4) u68 68) u98 98),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4086 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),Z5041,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,Z5656,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6817 u4 4) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1562,(R Z5172 u84 84),Z1562,Z1562⟩,⟨(R u126 Z2388 126),(R Z5755 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3263 u125 125),Z6976,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4579 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,Z5301,Z1770,Z1770⟩,⟨(R u121 Z2541 121),(R (R Z5861 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z7520,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z293,Z3816,Z293,Z293⟩,⟨Z1114,Z4968,Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R Z5542 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),(R (R Z6760 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4140 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 Z1373 91),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2200,(R Z5678 u107 107),Z2200,Z2200⟩,⟨Z3071,(R (R (R (R Z6840 u4 4) u28 28) u68 68) u98 98),Z3071,Z3071⟩⟩,⟨⟨Z703,(R (R Z4409 u56 56) u120 120),Z703,Z703⟩,⟨(R u91 Z1592 91),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2423,Z5778,Z2423,Z2423⟩,⟨Z3327,Z7035,Z3327,Z3327⟩⟩,⟨⟨Z873,(R Z4627 u109 109),Z873,Z873⟩,⟨(R Z1817 u107 107),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2586,(R (R (R Z5998 u4 4) u68 68) u98 98),Z2586,Z2586⟩,⟨Z3611,(R Z7649 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3668,(R Z7766 u28 28),(R u65 Z30 65)⟩,⟨Z956,Z4692,Z956,Z956⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z5376 u90 90),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2646,(R Z6495 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z328 71),Z3874,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5000,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u56 56),(R (R Z5595 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z2876 u120 120),(R (R Z6786 u4 4) u68 68),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4215,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1461,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1461,Z1461⟩,⟨(R u76 Z2281 76),Z5710,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 Z3182 62),(R (R Z6864 u4 4) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z754,(R Z4478 u107 107),Z754,Z754⟩,⟨Z1649,(R (R Z5255 u56 56) u120 120),Z1649,Z1649⟩,⟨(R Z2478 u64 64),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3424,(R Z7335 u98 98),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1053 117),(R Z4907 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1930,(R Z5397 u90 90),Z1930,Z1930⟩,⟨Z2676,(R (R Z6724 u4 4) u68 68),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z368 71),Z3967,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,(R Z5023 u107 107),Z1196,Z1196⟩,⟨(R u57 Z2086 57),(R Z5631 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R (R Z6804 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4274 u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1499 u125 125),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2348,Z5733,Z2348,Z2348⟩,⟨(R Z3232 u64 64),Z6908,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z794,Z4530,Z794,Z794⟩,⟨(R u65 Z1704 65),(R Z5280 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2502,(R Z5837 u109 109),Z2502,Z2502⟩,⟨Z3471,(R Z7434 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z267,Z3763,Z267,Z267⟩,⟨Z1092,Z4931,Z1092,Z1092⟩,⟨(R Z1972 u98 98),(R Z5523 u107 107),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u117 Z2748 117),(R (R Z6745 u4 4) u68 68),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z446,Z4097,Z446,Z446⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5048 u56 56) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2162,Z5661,Z2162,Z2162⟩,⟨(R u57 Z3019 57),(R (R Z6822 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z685,(R Z4311 u90 90),Z685,Z685⟩,⟨(R Z1579 u27 27),(R Z5181 u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 Z2394 126),(R Z5760 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3302 126),Z6986,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4587,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R (R Z5311 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u121 Z2548 121),(R (R Z5872 u56 56) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,Z7537,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z298,Z3830,Z298,Z298⟩,⟨Z1119,Z4972,Z1119,Z1119⟩,⟨(R u71 Z2010 71),Z5550,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6765 u4 4) u68 68),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z4155 u84 84) u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u91 Z1378 91),(R (R Z5077 u84 84) u90 90),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2213,(R (R (R Z5684 u56 56) u109 109) u120 120),Z2213,Z2213⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R (R Z6844 u4 4) u28 28) u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4414,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u91 Z1598 91),Z5224,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2437,(R (R Z5787 u56 56) u120 120),Z2437,Z2437⟩,⟨Z3341,(R Z7132 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z879,(R Z4642 u109 109),Z879,Z879⟩,⟨Z1821,(R (R Z5355 u90 90) u109 109),Z1821,Z1821⟩,⟨(R Z2610 u98 98),(R (R Z6014 u4 4) u68 68),(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3616,(R Z7692 u28 28),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R Z7735 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4662 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1830,(R Z5361 u90 90),Z1830,Z1830⟩,⟨Z2619,Z6110,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z312 7),Z3854,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1126,Z4981,Z1126,Z1126⟩,⟨(R u71 Z2019 71),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,(R (R Z6772 u4 4) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z4172 u84 84),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u91 Z1389 91),(R (R Z5086 u84 84) u90 90),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2245,Z5691,Z2245,Z2245⟩,⟨Z3116,(R (R Z6849 u4 4) u68 68),Z3116,Z3116⟩⟩,⟨⟨(R u7 Z722 7),(R Z4439 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5233,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),(R (R Z5794 u107 107) u109 109),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3380,Z7163,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3690,(R Z7812 u98 98),Z35⟩,⟨Z974,Z4706,Z974,Z974⟩,⟨Z1873,(R (R Z5383 u90 90) u107 107),Z1873,Z1873⟩,⟨Z2658,Z6694,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z333 71),Z3879,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),Z5006,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2067,Z5602,Z2067,Z2067⟩,⟨(R u57 Z2942 57),(R (R Z6791 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z599,Z4232,Z599,Z599⟩,⟨(R Z1472 u30 30),(R Z5138 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u76 Z2286 76),(R Z5718 u107 107),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3202 126),(R (R Z6869 u4 4) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z773,(R (R Z4501 u56 56) u120 120),Z773,Z773⟩,⟨Z1655,Z5261,Z1655,Z1655⟩,⟨Z2485,(R Z5816 u107 107),Z2485,Z2485⟩,⟨Z3441,(R Z7356 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1064 117),(R (R Z4913 u84 84) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1940,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1940,Z1940⟩,⟨Z2694,(R (R Z6731 u4 4) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u1 Z395 1),(R Z4059 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5031 u109 109),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R (R Z5640 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),(R (R (R Z6810 u4 4) u68 68) u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,(R (R Z4283 u90 90) u109 109),Z653,Z653⟩,⟨(R u126 Z1542 126),(R (R Z5160 u84 84) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2360 62),Z5741,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3245,Z6926,Z3245,Z3245⟩⟩,⟨⟨Z799,(R Z4554 u107 107),Z799,Z799⟩,⟨Z1723,(R Z5286 u109 109),Z1723,Z1723⟩,⟨Z2507,Z5846,Z2507,Z2507⟩,⟨Z3512,Z7480,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z286,Z3778,Z286,Z286⟩,⟨(R Z1102 u30 30),(R Z4941 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1977,(R (R Z5529 u56 56) u120 120),Z1977,Z1977⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z6751 u4 4) u68 68),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),Z4114,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5060 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2185,Z5667,Z2185,Z2185⟩,⟨(R u57 Z3032 57),(R (R (R Z6831 u4 4) u68 68) u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z693,(R Z4387 u107 107),Z693,Z693⟩,⟨(R u91 Z1584 91),(R Z5195 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2404,Z5768,Z2404,Z2404⟩,⟨Z3318,Z7002,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R (R Z5331 u90 90) u107 107),Z1794,Z1794⟩,⟨Z2572,(R (R Z5970 u4 4) u68 68),Z2572,Z2572⟩,⟨Z3589,(R Z7590 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7751 u28 28),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z4676,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1843 u4 4),(R (R Z5365 u90 90) u109 109),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2632,(R Z6311 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z320 71),Z3861,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R Z4988 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,Z5576,Z2024,Z2024⟩,⟨(R u117 Z2862 117),(R (R Z6779 u4 4) u68 68),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u91 Z1393 91),(R (R Z5107 u84 84) u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2253,Z5696,Z2253,Z2253⟩,⟨Z3120,(R (R (R Z6856 u4 4) u68 68) u98 98),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z739 71),Z4452,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1635,Z5245,Z1635,Z1635⟩,⟨Z2458,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2458,Z2458⟩,⟨Z3386,Z7277,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,Z7825,(R u1 Z43 1)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4724 u56 56) u120 120),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R u117 Z1903 117),(R (R Z5388 u90 90) u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2665,(R (R Z6715 u4 4) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z338 7),Z3883,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z5013 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u120 120),(R Z5618 u107 107),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2946 57),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z618,(R (R Z4243 u56 56) u120 120),Z618,Z618⟩,⟨Z1485,(R Z5142 u84 84),Z1485,Z1485⟩,⟨Z2308,(R Z5724 u107 107),Z2308,Z2308⟩,⟨(R u126 Z3206 126),(R (R Z6876 u4 4) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4506,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5268 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,(R Z5821 u109 109),Z2491,Z2491⟩,⟨Z3451,Z7377,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3754,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z4920 u84 84),Z1077,Z1077⟩,⟨Z1950,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1950,Z1950⟩,⟨(R Z2713 u120 120),(R (R Z6737 u4 4) u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4081,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5036,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2145,Z5653,Z2145,Z2145⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6814 u4 4) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4296 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1555,(R (R Z5165 u84 84) u109 109),Z1555,Z1555⟩,⟨(R u62 Z2367 62),(R (R Z5751 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3258 u125 125),(R Z6972 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u76 Z803 76),Z4566,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1734,(R (R Z5295 u56 56) u120 120),Z1734,Z1734⟩,⟨(R Z2530 u53 53),(R (R Z5854 u56 56) u120 120),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3531,Z7515,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z290,Z3784,Z290,Z290⟩,⟨Z1107,(R Z4945 u90 90),Z1107,Z1107⟩,⟨(R u7 Z1987 7),Z5535,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z6757 u4 4) u68 68),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z473,(R (R Z4128 u84 84) u90 90),Z473,Z473⟩,⟨(R u91 Z1369 91),(R (R Z5065 u84 84) u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2194,(R Z5673 u107 107),Z2194,Z2194⟩,⟨(R u121 Z3055 121),(R (R Z6835 u4 4) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z700,Z4400,Z700,Z700⟩,⟨Z1589,(R (R Z5199 u90 90) u107 107),Z1589,Z1589⟩,⟨Z2408,Z5773,Z2408,Z2408⟩,⟨Z3324,Z7024,Z3324,Z3324⟩⟩,⟨⟨Z859,(R Z4618 u107 107),Z859,Z859⟩,⟨Z1814,(R Z5341 u90 90),Z1814,Z1814⟩,⟨Z2582,(R (R Z5986 u4 4) u68 68),Z2582,Z2582⟩,⟨Z3596,Z7627,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R Z7761 u28 28),(R u65 Z26 65)⟩,⟨Z940,Z4688,Z940,Z940⟩,⟨Z1852,(R Z5372 u90 90),Z1852,Z1852⟩,⟨Z2642,Z6394,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z325 71),Z3866,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z4994 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z5586,Z2041,Z2041⟩,⟨(R u117 Z2866 117),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4188 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1439 76),(R Z5116 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2264 u12 12),(R (R Z5706 u56 56) u120 120),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z6860 u4 4) u68 68) u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4466,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,(R Z5249 u107 107),Z1641,Z1641⟩,⟨Z2465,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2465,Z2465⟩,⟨Z3413,Z7318,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,Z7830,(R u65 Z69 65)⟩,⟨(R Z1046 u53 53),Z4732,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1925,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1925,Z1925⟩,⟨Z2670,(R (R Z6720 u4 4) u68 68),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z362 71),Z3931,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5019,Z1182,Z1182⟩,⟨(R Z2081 u120 120),(R Z5623 u107 107),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2951 121),(R (R Z6800 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z628,(R Z4264 u90 90),Z628,Z628⟩,⟨(R Z1496 u125 125),(R (R Z5148 u84 84) u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2319,(R Z5730 u109 109),Z2319,Z2319⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z6881 u4 4) u68 68),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z788,Z4515,Z788,Z788⟩,⟨(R u65 Z1700 65),(R (R Z5277 u107 107) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2499,(R Z5831 u109 109),Z2499,Z2499⟩,⟨Z3458,Z7409,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3759,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1083,Z4927,Z1083,Z1083⟩,⟨Z1965,Z5515,Z1965,Z1965⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6741 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4087 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),Z5042,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2157,Z5657,Z2157,Z2157⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6818 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z680,(R (R (R Z4304 u56 56) u90 90) u120 120),Z680,Z680⟩,⟨Z1563,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1563,Z1563⟩,⟨(R u126 Z2390 126),(R Z5756 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3291 126),Z6979,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4580 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1773,Z5302,Z1773,Z1773⟩,⟨(R u121 Z2542 121),(R (R Z5866 u56 56) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,(R Z7524 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z294,Z3817,Z294,Z294⟩,⟨Z1115,Z4969,Z1115,Z1115⟩,⟨(R u7 Z1996 7),(R Z5543 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),(R (R Z6761 u4 4) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z484,(R Z4149 u84 84),Z484,Z484⟩,⟨(R u91 Z1374 91),(R Z5071 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2207,(R Z5679 u107 107),Z2207,Z2207⟩,⟨(R Z3092 u64 64),(R (R (R Z6841 u4 4) u28 28) u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z704,(R (R Z4410 u56 56) u120 120),Z704,Z704⟩,⟨Z1594,(R Z5206 u90 90),Z1594,Z1594⟩,⟨Z2426,(R (R Z5780 u56 56) u120 120),Z2426,Z2426⟩,⟨Z3328,(R Z7072 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z875,(R (R (R Z4637 u56 56) u109 109) u120 120),Z875,Z875⟩,⟨Z1818,(R Z5352 u90 90),Z1818,Z1818⟩,⟨Z2590,(R (R Z6002 u4 4) u68 68),Z2590,Z2590⟩,⟨Z3613,(R Z7665 u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3672,(R Z7774 u98 98),(R u65 Z31 65)⟩,⟨(R u91 Z958 91),(R (R Z4698 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2647,(R Z6554 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z329 71),Z3875,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5002,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u56 56),Z5596,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2938 57),(R (R Z6787 u4 4) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4219 u107 107),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1464,(R Z5128 u84 84),Z1464,Z1464⟩,⟨Z2282,Z5711,Z2282,Z2282⟩,⟨(R u62 Z3191 62),(R (R Z6865 u4 4) u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z758,(R Z4482 u109 109),Z758,Z758⟩,⟨Z1650,Z5256,Z1650,Z1650⟩,⟨(R Z2479 u64 64),(R Z5809 u107 107),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3425,Z7336,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3722,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R Z4908 u84 84),Z1054,Z1054⟩,⟨Z1931,(R Z5398 u90 90),Z1931,Z1931⟩,⟨Z2680,(R (R Z6725 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z369 71),Z3971,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u56 56),(R Z5024 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2089 57),Z5632,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R (R Z6806 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4275 u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u126 Z1530 126),(R Z5155 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2351 62),(R (R Z5735 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3233 u64 64),Z6911,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z795 76),Z4531,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1706 u98 98),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2503,Z5838,Z2503,Z2503⟩,⟨Z3501,(R Z7447 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z268,Z3764,Z268,Z268⟩,⟨Z1095,(R (R Z4934 u56 56) u120 120),Z1095,Z1095⟩,⟨(R Z1973 u98 98),(R Z5524 u109 109),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u117 Z2749 117),(R (R Z6746 u4 4) u68 68),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z450,Z4099,Z450,Z450⟩,⟨(R u121 Z1279 121),(R (R Z5054 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2163,(R Z5663 u107 107),Z2163,Z2163⟩,⟨(R u57 Z3020 57),(R (R Z6823 u4 4) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z686,Z4375,Z686,Z686⟩,⟨(R u91 Z1580 91),(R Z5182 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2396 u109 109),(R Z5761 u109 109),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨(R u126 Z3303 126),(R (R Z6993 u28 28) u98 98),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4591 u107 107) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5312,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5954 u4 4) u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3566,Z7550,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3833,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,Z4973,Z1121,Z1121⟩,⟨(R u71 Z2012 71),(R Z5553 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z6766 u4 4) u68 68),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4158 u84 84) u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u91 Z1379 91),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2214,(R Z5685 u109 109),Z2214,Z2214⟩,⟨Z3103,(R (R (R Z6845 u4 4) u28 28) u68 68),Z3103,Z3103⟩⟩,⟨⟨(R u7 Z714 7),Z4418,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1603,(R Z5226 u107 107),Z1603,Z1603⟩,⟨(R (R Z2448 u107 107) u109 109),Z5788,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3372,(R Z7134 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z882,(R Z4646 u109 109),Z882,Z882⟩,⟨Z1823,(R Z5356 u90 90),Z1823,Z1823⟩,⟨(R Z2611 u98 98),(R (R Z6018 u4 4) u68 68),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3618,(R Z7694 u28 28),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7738 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4663 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1832,(R Z5362 u90 90),Z1832,Z1832⟩,⟨Z2623,Z6126,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),Z3858,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1127,(R Z4983 u109 109),Z1127,Z1127⟩,⟨(R u71 Z2021 71),(R Z5565 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2842,(R (R Z6773 u4 4) u68 68),Z2842,Z2842⟩⟩,⟨⟨(R u76 Z573 76),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u91 Z1390 91),(R (R Z5087 u84 84) u90 90),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2247,Z5692,Z2247,Z2247⟩,⟨Z3117,(R (R Z6850 u4 4) u68 68),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z723 7),Z4443,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5234,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2453 u107 107) u109 109),(R (R Z5795 u107 107) u109 109),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3382,Z7199,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3691,(R Z7815 u98 98),(R u1 Z40 1)⟩,⟨Z977,Z4708,Z977,Z977⟩,⟨Z1893,(R (R Z5384 u90 90) u107 107),Z1893,Z1893⟩,⟨Z2660,Z6702,Z2660,Z2660⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨(R u71 Z1167 71),(R (R Z5009 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R (R Z5605 u56 56) u120 120),Z2069,Z2069⟩,⟨(R u57 Z2943 57),(R (R Z6793 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z603,Z4236,Z603,Z603⟩,⟨Z1475,(R (R Z5139 u84 84) u107 107),Z1475,Z1475⟩,⟨(R u76 Z2287 76),(R Z5720 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3203 126),(R (R Z6870 u4 4) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z774,(R (R Z4502 u56 56) u120 120),Z774,Z774⟩,⟨Z1656,(R (R Z5265 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2486,(R Z5817 u109 109),Z2486,Z2486⟩,⟨Z3443,(R Z7359 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z194,Z3739,Z194,Z194⟩,⟨(R u117 Z1067 117),(R Z4914 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1943,(R Z5406 u90 90),Z1943,Z1943⟩,⟨Z2695,(R (R Z6732 u4 4) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z398 1),Z4067,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5033 u56 56) u109 109) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2131 u107 107) u109 109),Z5642,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6811 u4 4) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z654,(R Z4291 u90 90),Z654,Z654⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2362 62),Z5742,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3246,Z6929,Z3246,Z3246⟩⟩,⟨⟨Z800,(R Z4555 u107 107),Z800,Z800⟩,⟨Z1724,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1724,Z1724⟩,⟨(R u57 Z2509 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R Z7491 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z287,Z3780,Z287,Z287⟩,⟨Z1103,(R Z4942 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5530,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z6753 u4 4) u68 68),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z462 u12 12),Z4118,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1312 u28 28),(R Z5062 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2186 u98 98),(R (R Z5669 u56 56) u120 120),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u121 Z3045 121),(R (R Z6832 u4 4) u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z695,(R Z4390 u109 109),Z695,Z695⟩,⟨(R u91 Z1585 91),(R Z5196 u90 90),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2405,Z5769,Z2405,Z2405⟩,⟨Z3319,Z7003,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R (R Z5332 u90 90) u109 109),Z1797,Z1797⟩,⟨Z2576,(R (R Z5974 u4 4) u68 68),Z2576,Z2576⟩,⟨Z3591,(R Z7594 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R Z7752 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4682 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1844 u4 4),(R Z5366 u90 90),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2634,Z6359,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z321 71),Z3862,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),Z4991,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R (R Z5578 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u117 Z2863 117),(R (R Z6780 u4 4) u68 68),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4182 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5109 u84 84),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2254,(R (R Z5699 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3121,(R (R (R Z6857 u4 4) u68 68) u98 98),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4458 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1637,Z5246,Z1637,Z1637⟩,⟨Z2459,(R Z5800 u107 107),Z2459,Z2459⟩,⟨Z3388,Z7289,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,Z7827,(R u1 Z44 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z4726 u56 56) u120 120),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u117 Z1909 117),(R (R Z5389 u90 90) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2666,(R (R Z6716 u4 4) u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z342 7),Z3885,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5014,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,(R Z5619 u107 107),Z2078,Z2078⟩,⟨(R u57 Z2947 57),(R (R Z6797 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,(R (R Z4244 u56 56) u120 120),Z620,Z620⟩,⟨Z1487,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1487,Z1487⟩,⟨Z2310,(R Z5725 u109 109),Z2310,Z2310⟩,⟨(R u126 Z3207 126),(R (R Z6877 u4 4) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z783 u12 12),Z4510,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5269 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2495,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2495,Z2495⟩,⟨Z3452,Z7384,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3756,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z4921 u90 90),Z1079,Z1079⟩,⟨Z1952,(R (R (R Z5416 u56 56) u90 90) u120 120),Z1952,Z1952⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R (R Z6738 u4 4) u28 28) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4082,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z5039 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2147,(R Z5654 u107 107),Z2147,Z2147⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6815 u4 4) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4301 u56 56) u90 90) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1556,(R (R Z5166 u84 84) u109 109),Z1556,Z1556⟩,⟨(R u62 Z2368 62),Z5752,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R Z3259 u125 125),Z6973,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z804,Z4567,Z804,Z804⟩,⟨Z1735,Z5297,Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z5856,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3533,Z7518,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z291,Z3787,Z291,Z291⟩,⟨Z1108,(R Z4946 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R (R Z5539 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2772,(R (R Z6758 u4 4) u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u76 Z477 76),(R Z4136 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u91 Z1370 91),(R Z5066 u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2196,(R Z5674 u107 107),Z2196,Z2196⟩,⟨(R u121 (R u91 Z3057 91) 121),(R (R Z6837 u4 4) u68 68),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z701,Z4402,Z701,Z701⟩,⟨(R u91 Z1590 91),(R (R Z5200 u90 90) u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2409,(R (R Z5776 u56 56) u120 120),Z2409,Z2409⟩,⟨Z3325,Z7026,Z3325,Z3325⟩⟩,⟨⟨Z864,(R Z4619 u107 107),Z864,Z864⟩,⟨(R Z1815 u107 107),(R (R Z5343 u90 90) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2584,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2584,Z2584⟩,⟨Z3608,(R Z7646 u28 28),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R Z7763 u28 28),(R u65 Z27 65)⟩,⟨(R Z943 u27 27),Z4689,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1861,(R (R Z5374 u90 90) u109 109),Z1861,Z1861⟩,⟨Z2644,Z6395,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z326 71),Z3868,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),Z4995,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2045,(R Z5589 u107 107),Z2045,Z2045⟩,⟨Z2868,(R (R Z6784 u4 4) u68 68),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z588 76),(R Z4191 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1447,(R Z5117 u84 84),Z1447,Z1447⟩,⟨Z2279,(R Z5708 u107 107),Z2279,Z2279⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z6861 u4 4) u68 68) u98 98),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z749 71),Z4467,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1643,(R Z5250 u109 109),Z1643,Z1643⟩,⟨(R Z2475 u64 64),(R Z5805 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3415,Z7326,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3716,Z7843,(R (R Z87 u68 68) u98 98)⟩,⟨(R Z1049 u53 53),(R Z4904 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1927,(R (R Z5395 u90 90) u109 109),Z1927,Z1927⟩,⟨Z2674,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z363 71),Z3935,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1187,Z5020,Z1187,Z1187⟩,⟨(R Z2082 u120 120),(R Z5624 u107 107),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2952 121),(R (R Z6801 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z631,(R Z4267 u90 90),Z631,Z631⟩,⟨(R Z1497 u125 125),(R Z5150 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2320,(R Z5731 u109 109),Z2320,Z2320⟩,⟨Z3211,(R (R Z6882 u4 4) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z790 76),(R Z4519 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1701 65),(R Z5278 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2500,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2500,Z2500⟩,⟨Z3469,Z7420,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3760,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z4929 u109 109),Z1088,Z1088⟩,⟨Z1966,(R (R Z5518 u56 56) u120 120),Z1966,Z1966⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6743 u4 4) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4091 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5044 u56 56) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2159,Z5658,Z2159,Z2159⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z682,(R Z4306 u90 90),Z682,Z682⟩,⟨Z1569,(R Z5176 u84 84),Z1569,Z1569⟩,⟨(R u126 Z2391 126),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 Z3293 126),Z6981,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4582,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,(R (R Z5304 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5867 u56 56) u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,(R Z7528 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z295,Z3823,Z295,Z295⟩,⟨Z1116,(R Z4970 u107 107),Z1116,Z1116⟩,⟨(R u7 Z1997 7),Z5545,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2795 u53 53) u56 56),(R (R Z6762 u4 4) u68 68),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4151 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1375 91),(R Z5072 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2210,(R Z5680 u109 109),Z2210,Z2210⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R (R Z6842 u4 4) u28 28) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4411 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1595,(R Z5207 u90 90),Z1595,Z1595⟩,⟨Z2427,Z5782,Z2427,Z2427⟩,⟨Z3333,Z7104,Z3333,Z3333⟩⟩,⟨⟨Z877,(R (R (R Z4639 u56 56) u109 109) u120 120),Z877,Z877⟩,⟨Z1819,(R Z5353 u90 90),Z1819,Z1819⟩,⟨Z2599,(R (R Z6006 u4 4) u68 68),Z2599,Z2599⟩,⟨Z3614,(R Z7690 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3675,(R Z7801 u98 98),(R u65 Z32 65)⟩,⟨(R u91 Z961 91),(R (R Z4699 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1868 u68 68) u98 98),(R Z5380 u90 90),(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2649,(R Z6562 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z330 71),Z3876,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5003 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2057,Z5598,Z2057,Z2057⟩,⟨(R u57 Z2939 57),(R (R Z6788 u4 4) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z4222 u109 109),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1469 u30 30),(R (R Z5129 u84 84) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u76 Z2283 76),(R (R Z5714 u56 56) u120 120),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6866 u4 4) u68 68),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z762,(R Z4483 u109 109),Z762,Z762⟩,⟨Z1652,Z5258,Z1652,Z1652⟩,⟨(R Z2480 u64 64),(R Z5810 u107 107),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3427,Z7337,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3726,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),(R Z4910 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1934,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1934,Z1934⟩,⟨Z2681,(R (R Z6726 u4 4) u68 68),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z370 71),(R Z4049 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1210,Z1210⟩,⟨(R u57 Z2095 57),(R (R Z5635 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),(R (R Z6807 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4278 u90 90) u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u126 Z1535 126),(R Z5156 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2354 62),Z5736,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3234 u64 64),Z6920,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z4541 u56 56) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1717,(R Z5283 u107 107),Z1717,Z1717⟩,⟨Z2504,(R (R Z5840 u56 56) u120 120),Z2504,Z2504⟩,⟨Z3503,(R Z7450 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z269,Z3774,Z269,Z269⟩,⟨(R Z1097 u30 30),Z4936,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1974,Z5525,Z1974,Z1974⟩,⟨(R u117 Z2758 117),(R (R Z6748 u4 4) u68 68),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z457,(R (R Z4110 u56 56) u120 120),Z457,Z457⟩,⟨(R u121 Z1280 121),(R (R Z5055 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,(R Z5664 u109 109),Z2166,Z2166⟩,⟨(R u57 Z3021 57),(R (R Z6824 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z687,Z4379,Z687,Z687⟩,⟨Z1581,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1581,Z1581⟩,⟨Z2401,(R Z5762 u109 109),Z2401,Z2401⟩,⟨(R u126 Z3306 126),(R Z6995 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4594 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R Z5327 u90 90),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5958 u4 4) u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3568,Z7562,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3835,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1123,(R (R Z4976 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R Z5554 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2815 126),(R (R Z6767 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z4159 u84 84) u109 109),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u91 Z1384 91),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2242,(R Z5686 u109 109),Z2242,Z2242⟩,⟨Z3104,(R (R (R Z6846 u4 4) u28 28) u68 68),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z716 7),Z4419,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5227 u109 109),Z1606,Z1606⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R Z5790 u107 107) u109 109),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3373,Z7153,Z3373,Z3373⟩⟩,⟨⟨Z884,(R Z4647 u109 109),Z884,Z884⟩,⟨Z1824,(R Z5357 u90 90),Z1824,Z1824⟩,⟨(R Z2612 u98 98),(R (R Z6022 u4 4) u68 68),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3619,(R Z7695 u28 28),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36001 ok36001)
