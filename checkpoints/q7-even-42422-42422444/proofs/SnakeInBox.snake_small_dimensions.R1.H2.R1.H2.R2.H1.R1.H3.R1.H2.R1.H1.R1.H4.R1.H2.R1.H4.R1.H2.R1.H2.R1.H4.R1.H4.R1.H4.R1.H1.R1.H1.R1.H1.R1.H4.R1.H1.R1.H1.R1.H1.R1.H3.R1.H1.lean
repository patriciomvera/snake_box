import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s29668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154363039840) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 14362820694) (lf 57727649128487) (lf 57727649128487)) (node (lf 132505178546321) (lf 792708308187611144) (lf 132505178546321) (lf 132505178546321)) (node (lf 3350935) (lf 936857586492899398) (lf 3350935) (lf 3350935))) (node (node (lf 81605370723245044590002182) (lf 1523868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 131956831289446) (lf 1466419) (lf 1466419)) (node (lf 122060489244874) (lf 9396092940) (lf 122060489244874) (lf 122060489244874)) (lf 3195211)) (node (node (lf 118207768879251) (lf 117660227125288) (lf 118207768879251) (lf 118207768879251)) (node (lf 125908377215173) (lf 1080989267377651812) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 7674755346455666966554) (lf 135805726941351) (lf 135805726941351)) (lf 3473785)) (node (node (lf 6375596055) (lf 15033794656) (lf 6375596055) (lf 6375596055)) (node (lf 129207314768067) (lf 8855473106447699329120) (lf 129207314768067) (lf 129207314768067)) (node (lf 1080995317645164718) (lf 12349390886) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 12483354678))) (node (node (node (lf 1597587) (lf 1026906487148806168) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 136352864600136) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916739) (lf 111059801817096) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 107764890763326) (lf 3244303) (lf 3244303))) (node (node (lf 2214731785) (lf 12483526782) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276715) (lf 126456320278582) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195679) (lf 7674737328758622568468) (lf 123710025195679) (lf 123710025195679)) (lf 3408215)) (node (node (lf 88520954929289) (lf 963882476215304232) (lf 88520954929289) (lf 88520954929289)) (node (lf 118210990497987) (lf 9150620998433449492552) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500754985) (lf 8191147090228696973344) (lf 66527500754985) (lf 66527500754985)) (lf 83571943735320)) (node (node (lf 6509830169) (lf 136351925502072) (lf 6509830169) (lf 6509830169)) (node (lf 114912724082829) (lf 1117021358905032810) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 11140923430) (lf 974947) (lf 974947)) (lf 128655343566859))) (node (node (node (lf 581639) (lf 119856968712216) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 126458065109076) (lf 1433647) (lf 1433647)) (node (lf 14295908500) (lf 7305604284502109274124) (lf 14295908500) (lf 14295908500)) (node (lf 3244315) (lf 7674755369545411149892) (lf 3244315) (lf 3244315))) (node (node (lf 7674638256168252833928) (lf 119858310889512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015844126878) (lf 1008923970718318646) (lf 105015844126878) (lf 105015844126878)) (node (lf 193520556703776) (lf 7305658333195195957270) (lf 193520556703776) (lf 193520556703776)) (lf 3375461)) (node (node (lf 102815008792731) (lf 117656200593448) (lf 102815008792731) (lf 102815008792731)) (node (lf 44535120453641) (lf 8265123246295321624660) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098570) (lf 114359947362336) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060139048)) (node (node (lf 3422871587) (lf 981902378054402134) (lf 3422871587) (lf 3422871587)) (node (lf 7449731143) (lf 5903651732698609958920) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 855785096081817648) (lf 8523800663) (lf 8523800663)) (lf 1080976068271767563))) (node (node (node (lf 106507) (lf 8486529178191163850776) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568553951430) (lf 855785093665898508) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3359031) (lf 1071965570348154950) (lf 3359031) (lf 3359031))) (node (node (lf 10182981044251920580612) (lf 15704342568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1613893) (lf 1035937877941076040) (lf 1613893) (lf 1613893)) (node (lf 1603338648727093284) (lf 122055857782806) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3309935)) (node (node (lf 86322065875085) (lf 1080990361923141672) (lf 86322065875085) (lf 86322065875085)) (node (lf 114362699792520) (lf 9150621006130030886998) (lf 114362699792520) (lf 114362699792520)) (node (lf 69826438324327) (lf 855785095276511268) (lf 69826438324327) (lf 69826438324327)) (lf 14227767307)) (node (node (lf 56628540153895) (lf 1523766) (lf 56628540153895) (lf 56628540153895)) (node (lf 62127843418185) (lf 8191093033839028895752) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438225983) (lf 122057602613296) (lf 69826438225983) (lf 69826438225983)) (lf 1080981565829988363)))) (node (node (node (node (lf 548869) (lf 125352782102539) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 15436562534) (lf 57727112224777) (lf 57727112224777)) (node (lf 8855446076609906966672) (lf 936849886690279432) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3547567) (lf 13557497930) (lf 3547567) (lf 3547567))) (node (node (lf 1695889) (lf 14362574934) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 136355146301546) (lf 12550824083) (lf 12550824083)) (node (lf 999919527894007962) (lf 7674521155976508391444) (lf 999919527894007962) (lf 999919527894007962)) (lf 3457357)) (node (node (lf 963853893275631750) (lf 128655343566888) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1026937276696404162) (lf 136351925125240) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135255904018598) (lf 8781587012478017601562) (lf 135255904018598) (lf 135255904018598)) (lf 3219847)) (node (node (lf 12819112095) (lf 16107536496) (lf 12819112095) (lf 12819112095)) (node (lf 1053962173263995074) (lf 1117015861346893920) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 62129856913457) (lf 7674701309857208188966) (lf 62129856913457) (lf 62129856913457)) (lf 117656804573238))) (node (node (node (lf 1409359877) (lf 85772108546072) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064430763) (lf 119860458373196) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14430134419) (lf 936823496263729160) (lf 14430134419) (lf 14430134419)) (node (lf 3178773) (lf 111063425695806) (lf 3178773) (lf 3178773))) (node (node (lf 5436088337) (lf 1026943870812586080) (lf 5436088337) (lf 5436088337)) (node (lf 104466155454634) (lf 1053952271081603126) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926708973774) (lf 114359142055956) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3391835)) (node (node (lf 101715631349909) (lf 1080976068271767592) (lf 101715631349909) (lf 101715631349909)) (node (lf 127008023060679) (lf 8043735291414593568844) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227497) (lf 12349341728) (lf 62129454227497) (lf 62129454227497)) (lf 963853892201398296)) (node (node (lf 123705863954589) (lf 981894681473007688) (lf 123705863954589) (lf 123705863954589)) (node (lf 114362968260748) (lf 6493884492663606050824) (lf 114362968260748) (lf 114362968260748)) (node (lf 679987) (lf 12349423658) (lf 679987) (lf 679987)) (lf 954873081225707592))) (node (node (node (lf 1630343) (lf 128653061865496) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 14228111444) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 8781343810401557757964) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 13154189380) (lf 3162407) (lf 3162407))) (node (node (lf 10134659219) (lf 136350985551912) (lf 10134659219) (lf 10134659219)) (node (lf 401441) (lf 1035947767908483126) (lf 401441) (lf 401441)) (node (lf 15101206689) (lf 855785094336987158) (lf 15101206689) (lf 15101206689)) (lf 3506533)) (node (node (lf 120409073885339) (lf 1117012562409111592) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729259970569) (lf 1117009264277127252) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411765419) (lf 122056528871456) (lf 131407411765419) (lf 131407411765419)) (lf 9060728872)) (node (node (lf 12013838499) (lf 1026940573351444570) (lf 12013838499) (lf 12013838499)) (node (lf 14966989007) (lf 6051252706886319079432) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 7453340386469849055280) (lf 7986667575) (lf 7986667575)) (lf 1008922873824018516))) (node (node (node (lf 1155085) (lf 1277992) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 125359358771296) (lf 1450033) (lf 1450033)) (node (lf 1108007568553853078) (lf 7453340366678639755276) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3440961) (lf 13556842570) (lf 3440961) (lf 3440961))) (node (node (lf 117108525703317) (lf 12482691112) (lf 117108525703317) (lf 117108525703317)) (node (lf 55530505183301) (lf 954875283671515212) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369535652) (lf 7305631313796454940698) (lf 15369535652) (lf 15369535652)) (lf 3441009)) (node (node (lf 87971467575436) (lf 1117021358502264872) (lf 87971467575436) (lf 87971467575436)) (node (lf 99739700883462732043010058) (lf 8412724223781565628506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332299202606) (lf 936838889426518052) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 14630469643)) (node (node (lf 88859811084653856798556166) (lf 14362001462) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553901283135817486237712) (lf 7010510420318724866056) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1720444884026638398) (lf 891817192172601406) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1008926169741606923)))) (node (node (node (node (lf 548875) (lf 128651317035019) (lf 548875) (lf 548875)) (node (lf 10994736874783047434250) (lf 1523838) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5839167571) (lf 104462731952136) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 114361558171728) (lf 3227913) (lf 3227913))) (node (node (lf 1433759) (lf 15436316774) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 16644030584) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701915) (lf 7305658332095684329492) (lf 69825498701915) (lf 69825498701915)) (lf 3244369)) (node (node (lf 18143619768341) (lf 954873077803057192) (lf 18143619768341) (lf 18143619768341)) (node (lf 47834058006599) (lf 8486457146985404858440) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 6494001599448057430048) (lf 62129454243941) (lf 62129454243941)) (lf 3408255)) (node (node (lf 14966579355) (lf 109962706092086) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921869) (lf 9150666049822886068324) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792662138928) (lf 108862791794726) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 128649974431755))) (node (node (node (lf 2483134469) (lf 1026904284635398168) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 128656551526476) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 999873891047030792) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 122058542137406) (lf 3162391) (lf 3162391))) (node (node (lf 11879456909) (lf 1035953269090599012) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 954875276826345526) (lf 1564735) (lf 1564735)) (node (lf 1008928926440472734) (lf 9932963860) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277151)) (node (node (lf 828750302635278484) (lf 1026937269984591912) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8486430125394151096454) (lf 954875279644983372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 104464342564896) (lf 66528037642313) (lf 66528037642313)) (lf 1278087)) (node (node (lf 725166411895472272) (lf 981896880496263244) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5436465227) (lf 8781280757807751200776) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 108863060230186) (lf 1728691) (lf 1728691)) (lf 1008916274136809483))) (node (node (node (lf 79791760533807327459983364) (lf 102264782372888) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 126458199326806) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672278) (lf 7010528436916257636364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326247) (lf 8781560015069509140550) (lf 3326247) (lf 3326247))) (node (node (lf 10403111059) (lf 13422362664) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 1080987063388209206) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 104463671476246) (lf 6778806339) (lf 6778806339)) (lf 3457383)) (node (node (lf 120409073868947) (lf 1080987063388209192) (lf 120409073868947) (lf 120409073868947)) (node (lf 114912455614661) (lf 9150566962934502342742) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772237994) (lf 6494001601647080685604) (lf 15772237994) (lf 15772237994)) (lf 1105974)) (node (node (lf 801734203301724323) (lf 1035951071141085280) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 16040714443) (lf 7674566185375712411656) (lf 16040714443) (lf 16040714443)) (node (lf 136356019618006) (lf 855780693203468336) (lf 136356019618006) (lf 136356019618006)) (lf 1117009264881107028))) (node (node (node (lf 1207006482449645572) (lf 10470015016) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11216124826914795094032) (lf 136354475212896) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558297154224275530) (lf 8191246158425383026700) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162439) (lf 130855843250256) (lf 3162439) (lf 3162439))) (node (node (lf 116558702772373) (lf 123151745204264) (lf 116558702772373) (lf 116558702772373)) (node (lf 112713432342723) (lf 1080976073238118476) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616103) (lf 7674638252865355120666) (lf 61029942616103) (lf 61029942616103)) (lf 3359091)) (node (node (lf 2214846491) (lf 136347898544168) (lf 2214846491) (lf 2214846491)) (node (lf 120410416455883) (lf 8486529214475047567450) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192058063) (lf 7010555472807673069606) (lf 132507192058063) (lf 132507192058063)) (lf 15704342535)) (node (node (lf 1035923583015338118) (lf 15435874358) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132505178595529) (lf 8191102041038283653128) (lf 132505178595529) (lf 132505178595529)) (node (lf 16644964576) (lf 999903583229689918) (lf 16644964576) (lf 16644964576)) (lf 1117012563415990362)))) (node (node (node (node (lf 1204359) (lf 85772107841560) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 123158724870216) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107619411) (lf 8191237149027105013768) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 122058139566174) (lf 3244301) (lf 3244301))) (node (node (lf 1140957193) (lf 1278078) (lf 1140957193) (lf 1140957193)) (node (lf 16644513944) (lf 117660227125302) (lf 16644513944) (lf 16644513944)) (node (lf 69825364451415) (lf 855785094202769428) (lf 69825364451415) (lf 69825364451415)) (lf 3424597)) (node (node (lf 1261025489527685140) (lf 1035937872303685672) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 98531217785703672605851654) (lf 8855464086054305038408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 828759099197227040) (lf 66528037642343) (lf 66528037642343)) (lf 83571943604235)) (node (node (lf 8191210140627843104918) (lf 128654404042806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1495239061920104460) (lf 1080990362862747750) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175194289) (lf 8191291208715307974694) (lf 16175194289) (lf 16175194289)) (lf 112162668904459))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (node (lf 96768634470564) (lf 117661971955796) (lf 96768634470564) (lf 96768634470564)) (node (lf 1531270608053633044) (lf 7453160222693544607756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293463) (lf 1071961172301643838) (lf 3293463) (lf 3293463))) (node (node (lf 14026940553) (lf 12483657768) (lf 14026940553) (lf 14026940553)) (node (lf 12819316910) (lf 1026937269984591926) (lf 12819316910) (lf 12819316910)) (node (lf 193520556818512) (lf 7674566193072293806102) (lf 193520556818512) (lf 193520556818512)) (lf 3440993)) (node (node (lf 1269787) (lf 981902372551442472) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 8265105231896812109908) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 108862389141536) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 117658214260822)) (node (node (lf 1008894837687255184) (lf 963886880033259604) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5302214727) (lf 81372987424776) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 8191291210914331230250) (lf 8121147495) (lf 8121147495)) (lf 109959619084299))) (node (node (node (lf 900803498022609030) (lf 963853891597418520) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819243183) (lf 14362329174) (lf 12819243183) (lf 12819243183)) (node (lf 135804653068487) (lf 8781415867995595816972) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326251) (lf 13288407110) (lf 3326251) (lf 3326251))) (node (node (lf 14161240211) (lf 14630469672) (lf 14161240211) (lf 14161240211)) (node (lf 13624729795) (lf 1080990361923141686) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 891795196571336726) (lf 57731139018789) (lf 57731139018789)) (lf 3441003)) (node (node (lf 981886983818403986) (lf 1080989262411497512) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 114362699792580) (lf 9150593984532266614870) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826572574827) (lf 747687705076613156) (lf 69826572574827) (lf 69826572574827)) (lf 13422878792)) (node (node (lf 11544076450) (lf 1117021361992040554) (lf 11544076450) (lf 11544076450)) (node (lf 1712209) (lf 6125057697579801018376) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 891809490222497840) (lf 25233924214) (lf 25233924214)) (lf 1008923973335646294))) (node (node (node (lf 112711552966797) (lf 116559776546900) (lf 112711552966797) (lf 112711552966797)) (node (lf 131953275027628) (lf 131956697071716) (lf 131953275027628) (lf 131953275027628)) (node (lf 122610245066955) (lf 8191264172823892541452) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342663) (lf 14899019870) (lf 3342663) (lf 3342663))) (node (node (lf 84022336846697872777953286) (lf 8456159272) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907840311491) (lf 119859250708570) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 8191210137324945391642) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375481)) (node (node (lf 2080595991) (lf 13691617356) (lf 2080595991) (lf 2080595991)) (node (lf 129207314784459) (lf 1080983765792981082) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080995317913796814) (lf 8191147093527231856678) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 16644104312)) (node (node (lf 26940786663461) (lf 1032246) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353741) (lf 7010555456314998652936) (lf 132506252353741) (lf 132506252353741)) (node (lf 3252619) (lf 909834889216999492) (lf 3252619) (lf 3252619)) (lf 1035951068658057312))))) (node (node (node (node (node (lf 90117) (lf 123153758814219) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 14631256154) (lf 57727112241161) (lf 57727112241161)) (node (lf 8855446076609906966728) (lf 855785093397463048) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3449251) (lf 13289062470) (lf 3449251) (lf 3449251))) (node (node (lf 1187975) (lf 13423050824) (lf 1187975) (lf 1187975)) (node (lf 3691405347) (lf 136354877866086) (lf 3691405347) (lf 3691405347)) (node (lf 122060489244826) (lf 130851279847436) (lf 122060489244826) (lf 122060489244826)) (lf 3293515)) (node (node (lf 118208171548823) (lf 119859250413608) (lf 118208171548823) (lf 118208171548823)) (node (lf 125908377247941) (lf 125356808847460) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 114359544709146) (lf 131407143297191) (lf 131407143297191)) (lf 3506553)) (node (node (lf 6375858207) (lf 15302230116) (lf 6375858207) (lf 6375858207)) (node (lf 981897982156300482) (lf 1035951068054077536) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1076488969238724782) (lf 101166210678822) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 109960223064118))) (node (node (node (lf 1597603) (lf 1053928084913078296) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 13422805064) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295916691) (lf 909801898499457032) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 108864402407486) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 1008916278163537992) (lf 3288473609) (lf 3288473609)) (node (lf 105015911276699) (lf 136351925076022) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025162959) (lf 891794097059708948) (lf 123710025162959) (lf 123710025162959)) (lf 3424599)) (node (node (lf 101715631349911) (lf 1008918473160097832) (lf 101715631349911) (lf 101715631349911)) (node (lf 127007083520195) (lf 1035937873914544200) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273269289) (lf 792721502327144480) (lf 57731273269289) (lf 57731273269289)) (lf 10201653272)) (node (node (lf 6509830161) (lf 12483657854) (lf 6509830161) (lf 6509830161)) (node (lf 112713566560397) (lf 1117024657439916144) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 999890383721447462) (lf 974931) (lf 974931)) (lf 131953878499339))) (node (node (node (lf 1122439) (lf 123155503644696) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 128657088397396) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 7453178237092054122508) (lf 117112082825364) (lf 117112082825364)) (node (lf 3277083) (lf 909834883848290372) (lf 3277083) (lf 3277083))) (node (node (lf 1543675923) (lf 123156845821992) (lf 1543675923) (lf 1543675923)) (node (lf 516145) (lf 1080981565829988406) (lf 516145) (lf 516145)) (node (lf 15101321425) (lf 91269531746326) (lf 15101321425) (lf 15101321425)) (lf 3391845)) (node (node (lf 120407194837147) (lf 1008926169741606952) (lf 120407194837147) (lf 120407194837147)) (node (lf 57729259986953) (lf 9150611997831264501844) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545429098538) (lf 8191291205416773091360) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3624206347)) (node (node (lf 6644097059) (lf 1035945573582946390) (lf 6644097059) (lf 6644097059)) (node (lf 7449862223) (lf 7231817306008113594376) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 891813893100847152) (lf 8523800631) (lf 8523800631)) (lf 112158642372619))) (node (node (node (lf 221195) (lf 8855464059666025971736) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (node (lf 999917328870719638) (lf 909828289194442764) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3424567) (lf 8191291228506517274698) (lf 3424567) (lf 3424567))) (node (node (lf 86321931657363) (lf 16107044904) (lf 86321931657363) (lf 86321931657363)) (node (lf 55530236715075) (lf 1080973874214862920) (lf 55530236715075) (lf 55530236715075)) (node (lf 1876164) (lf 10067181590) (lf 1876164) (lf 1876164)) (lf 3342703)) (node (node (lf 88521223348365) (lf 1117019159478976552) (lf 88521223348365) (lf 88521223348365)) (node (lf 114362699776136) (lf 9150639020528540401750) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826438324303) (lf 12349374500) (lf 69826438324303) (lf 69826438324303)) (lf 14362402902)) (node (node (lf 30239724199971) (lf 13422362678) (lf 30239724199971) (lf 30239724199971)) (node (lf 62128917192781) (lf 738665112659066888) (lf 62128917192781) (lf 62128917192781)) (node (lf 1720444884563640414) (lf 11812012080) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1117010364392734806)))) (node (node (node (node (lf 548871) (lf 1117019160485757030) (lf 548871) (lf 548871)) (node (lf 57727649128457) (lf 15704997994) (lf 57727649128457) (lf 57727649128457)) (node (lf 8855446076609906933904) (lf 12349145096) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3383707) (lf 999910180299456586) (lf 3383707) (lf 3383707))) (node (node (lf 1302663) (lf 14631010394) (lf 1302663) (lf 1302663)) (node (lf 102266595197074) (lf 15704506474) (lf 102266595197074) (lf 102266595197074)) (node (lf 1826911) (lf 82473304375316) (lf 1826911) (lf 1826911)) (lf 3490125)) (node (node (lf 963857191877664902) (lf 131953878499368) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1026937276964839618) (lf 8265060189303468556360) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130857387475110) (lf 10335617050) (lf 130857387475110) (lf 130857387475110)) (lf 3416479)) (node (node (lf 14966595743) (lf 16644407416) (lf 14966595743) (lf 14966595743)) (node (lf 1053962173398212802) (lf 8855473108646722584676) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856716849) (lf 104464745218086) (lf 62129856716849) (lf 62129856716849)) (lf 117653515976715))) (node (node (node (lf 2483101701) (lf 10200875032) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578930204834) (lf 123158993305676) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14698569923) (lf 122054918258696) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 909831585313407038) (lf 3195157) (lf 3195157))) (node (node (lf 5436219409) (lf 1080987066341130336) (lf 5436219409) (lf 5436219409)) (node (lf 104466155454618) (lf 1080973869248479286) (lf 104466155454618) (lf 104466155454618)) (node (lf 8265145767599913156766) (lf 8191291198819703324692) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440987)) (node (node (lf 101715094446217) (lf 1117004865827602472) (lf 101715094446217) (lf 101715094446217)) (node (lf 127008023044291) (lf 8486457149184428113996) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 999900283084193824) (lf 66527500738633) (lf 66527500738633)) (lf 1035911486239457304)) (node (node (lf 88521223381137) (lf 1008916279237279816) (lf 88521223381137) (lf 88521223381137)) (node (lf 112713499443340) (lf 7453115184498247565320) (lf 112713499443340) (lf 112713499443340)) (node (lf 1666396739890462770) (lf 101166479114282) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963880280480464968))) (node (node (node (lf 1122313) (lf 131951596797976) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 119861129461846) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 7453205258689818394636) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211559) (lf 999906876395864132) (lf 3211559) (lf 3211559))) (node (node (lf 10403094675) (lf 11543756840) (lf 10403094675) (lf 10403094675)) (node (lf 175926021586976) (lf 1117012562409111606) (lf 175926021586976) (lf 175926021586976)) (node (lf 123709957996704) (lf 12349259798) (lf 123709957996704) (lf 123709957996704)) (lf 3359079)) (node (node (lf 102815008776339) (lf 119855223881768) (lf 102815008776339) (lf 102815008776339)) (node (lf 57729796874249) (lf 8412697199984778100822) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973834954) (lf 10738270240) (lf 15973834954) (lf 15973834954)) (lf 1409031)) (node (node (lf 11476983971) (lf 1080983768879988826) (lf 11476983971) (lf 11476983971)) (node (lf 16040730831) (lf 6125039683181291503624) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 7674701315354766327856) (lf 16712130791) (lf 16712130791)) (lf 1026937269984591883))) (node (node (node (lf 1206973497100812292) (lf 10469425192) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 7583703087) (lf 126458870415456) (lf 7583703087) (lf 7583703087)) (node (lf 9076798001593970114710) (lf 7305793435686459179020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3473729) (lf 130855440597066) (lf 3473729) (lf 3473729))) (node (node (lf 85772108734610) (lf 116553870131240) (lf 85772108734610) (lf 85772108734610)) (node (lf 55531042054213) (lf 963882482926272588) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369535652) (lf 7674611231267590848538) (lf 15369535652) (lf 15369535652)) (lf 3457393)) (node (node (lf 86321998758028) (lf 128651317035048) (lf 86321998758028) (lf 86321998758028)) (node (lf 99740291179273090748661770) (lf 8486511200076538052698) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090855) (lf 122056797306916) (lf 132507192090855) (lf 132507192090855)) (lf 15033491552)) (node (node (lf 88859811120685952352403462) (lf 14630469686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 101553901350691461298454544) (lf 7305658325498614562824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040049) (lf 909831590682116158) (lf 2040049) (lf 2040049)) (lf 1026940568519524363)))) (node (node (node (node (lf 286739) (lf 131950456062064) (lf 286739) (lf 286739)) (node (lf 10994736874783047434250) (lf 112163608428616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107603027) (lf 855758702970912776) (lf 6107603027) (lf 6107603027)) (node (lf 3293449) (lf 14899675230) (lf 3293449) (lf 3293449))) (node (node (lf 1695903) (lf 15704752234) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 109963645616182) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034719) (lf 747678908983590932) (lf 53332690034719) (lf 53332690034719)) (lf 3342673)) (node (node (lf 13745439023113) (lf 981894675969933352) (lf 13745439023113) (lf 13745439023113)) (node (lf 56630151028807) (lf 9150539933640156676168) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 828753601639006240) (lf 66527500755045) (lf 66527500755045)) (lf 3441023)) (node (node (lf 12819095703) (lf 112161729380406) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 1080989263351119972) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792661942320) (lf 8191246172719034187814) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 131948911968267))) (node (node (node (lf 2483200005) (lf 11543969816) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 131955086458956) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 81373255860236) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211543) (lf 12751536190) (lf 3211543) (lf 3211543))) (node (node (lf 14026940557) (lf 125354795581540) (lf 14026940557) (lf 14026940557)) (node (lf 4228309039) (lf 981896874993221686) (lf 4228309039) (lf 4228309039)) (node (lf 1004422578034032798) (lf 999880488116797460) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3318163)) (node (node (lf 828746454143238280) (lf 1035944469373550632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8486466154191170060422) (lf 9150611993433217990732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 855771897110446112) (lf 66528037642281) (lf 66528037642281)) (lf 1277963)) (node (node (lf 1008894837821505688) (lf 1008918478260535372) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 5436465223) (lf 6124985639985762959368) (lf 5436465223) (lf 5436465223)) (node (lf 16510501042) (lf 891806191687614506) (lf 16510501042) (lf 16510501042)) (lf 1053952271081603083))) (node (node (node (lf 79791760605864921497911300) (lf 102264782962712) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449600047) (lf 128657222615126) (lf 7449600047) (lf 7449600047)) (node (lf 122609976631495) (lf 7453250294686092181516) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195179) (lf 114362497499206) (lf 3195179) (lf 3195179))) (node (node (lf 12013723795) (lf 13690830888) (lf 12013723795) (lf 12013723795)) (node (lf 13356277955) (lf 1117015860944044086) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 7305793441184017317910) (lf 7181492323) (lf 7181492323)) (lf 3342697)) (node (node (lf 837756402579759250) (lf 123153758814248) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 110514274869385) (lf 8412724221582542372950) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857655943338) (lf 828753601907441700) (lf 130857655943338) (lf 130857655943338)) (lf 442379)) (node (node (lf 1351717) (lf 1080987067414872160) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 87970057289736) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 8781505959779352690736) (lf 2039929) (lf 2039929)) (lf 116557293273172))) (node (node (node (lf 95118293082253) (lf 1409180) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 15033417824) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275482) (lf 891789699013197836) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211591) (lf 999913473465630800) (lf 3211591) (lf 3211591))) (node (node (lf 1237015) (lf 125351036895272) (lf 1237015) (lf 1237015)) (node (lf 117111478853827) (lf 116560715825236) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 882806692369694746) (lf 57731273252903) (lf 57731273252903)) (lf 3391859)) (node (node (lf 2214846487) (lf 1409078) (lf 2214846487) (lf 2214846487)) (node (lf 129206509478091) (lf 8634103167064992415834) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192058031) (lf 7305703377987562766374) (lf 132507192058031) (lf 132507192058031)) (lf 15704580202)) (node (node (lf 126455045701766) (lf 15704342582) (lf 126455045701766) (lf 126455045701766)) (node (lf 123709085556937) (lf 747672311913824264) (lf 123709085556937) (lf 123709085556937)) (node (lf 3162371) (lf 104465953521726) (lf 3162371) (lf 3162371)) (lf 119855828156506)))) (node (node (node (node (lf 1335431) (lf 10470227992) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151123) (lf 108860778528776) (lf 5839151123) (lf 5839151123)) (node (lf 3293453) (lf 130854232637544) (lf 3293453) (lf 3293453))) (node (node (lf 2214731789) (lf 12483526710) (lf 2214731789) (lf 2214731789)) (node (lf 16644513944) (lf 119859250413622) (lf 16644513944) (lf 16644513944)) (node (lf 105784551419033653416149022) (lf 12349243412) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473749)) (node (node (lf 88520954929301) (lf 1053952271081603112) (lf 88520954929301) (lf 88520954929301)) (node (lf 98531217821735768226848774) (lf 9150611991234194735176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243913) (lf 7305703374689027883040) (lf 62129454243913) (lf 62129454243913)) (lf 117656804573195)) (node (node (lf 1318945) (lf 112162669690956) (lf 1318945) (lf 1318945)) (node (lf 1495237412451287052) (lf 1117019159881777254) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507191877809) (lf 936839988938145830) (lf 132507191877809) (lf 132507191877809)) (lf 116560715481099))) (node (node (node (lf 73735) (lf 112160387203096) (lf 73735) (lf 73735)) (node (lf 96768634470540) (lf 119860995244116) (lf 96768634470540) (lf 96768634470540)) (node (lf 186922681532436) (lf 6272586616372495335436) (lf 186922681532436) (lf 186922681532436)) (node (lf 3326231) (lf 7453376426261984362564) (lf 3326231) (lf 3326231))) (node (node (lf 11879587985) (lf 109962706092072) (lf 11879587985) (lf 11879587985)) (node (lf 12819316894) (lf 1035944469373550646) (lf 12819316894) (lf 12819316894)) (node (lf 193520556818464) (lf 87970996813846) (lf 193520556818464) (lf 193520556818464)) (lf 3473761)) (node (node (lf 1270031589404983306) (lf 1008923970718318632) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 57729259987013) (lf 8486466160781729382484) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 8191246169420499304480) (lf 1925227) (lf 1925227)) (lf 125354795368459)) (node (node (lf 1335331) (lf 981901278542774356) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 8781316786604770230280) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 122057199960106) (lf 8121147479) (lf 8121147479)) (lf 981896874993221643))) (node (node (node (lf 109960827576454) (lf 8265123213309972791320) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (node (lf 122609976533143) (lf 7305703363693911605260) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178801) (lf 130855172161606) (lf 3178801) (lf 3178801))) (node (node (lf 7748434236364146507923) (lf 15033172008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14161600707) (lf 126452293746742) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 111060741341206) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457387)) (node (node (lf 981886983952621714) (lf 1117018059967332392) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 936859236700815496) (lf 1008923972731666518) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574823) (lf 828759099465662500) (lf 69826572574823) (lf 69826572574823)) (lf 13691314252)) (node (node (lf 15302172834) (lf 1117024660526923888) (lf 15302172834) (lf 15302172834)) (node (lf 62127843434573) (lf 6493992579054663139336) (lf 62127843434573) (lf 62127843434573)) (node (lf 25233924200) (lf 114361021104176) (lf 25233924200) (lf 25233924200)) (lf 1008923970718318603))) (node (node (node (lf 94568470151309) (lf 125355869569124) (lf 94568470151309) (lf 94568470151309)) (node (lf 1080961229026328720) (lf 136354743648356) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066907) (lf 8781559983183671934988) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424585) (lf 130856782774366) (lf 3424585) (lf 3424585))) (node (node (lf 84023517438318590189256710) (lf 109963645616168) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125908377182403) (lf 1117015865373425760) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 855768598575562778) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408249)) (node (node (lf 4228112411) (lf 14228488276) (lf 4228112411) (lf 4228112411)) (node (lf 120410416439491) (lf 1117012562812010586) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317913796782) (lf 792724800862027814) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 16643981323)) (node (node (lf 22542605918217) (lf 13423296584) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556881) (lf 7305703361494888349704) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260675) (lf 936856486981271620) (lf 3260675) (lf 3260675)) (lf 1053965465221333003))))) (node (node (node (node (node (lf 155653) (lf 1035953267681312868) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 15033909344) (lf 26940786647049) (lf 26940786647049)) (node (lf 8265082710607389065360) (lf 882806691161735176) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3482023) (lf 108864000032838) (lf 3482023) (lf 3482023))) (node (node (lf 1302673) (lf 13691486284) (lf 1302673) (lf 1302673)) (node (lf 3691405331) (lf 15436071014) (lf 3691405331) (lf 3691405331)) (node (lf 122060489179290) (lf 999876090070286348) (lf 122060489179290) (lf 122060489179290)) (lf 3375437)) (node (node (lf 711652314142883974) (lf 125356808634408) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 954875284611965122) (lf 126456320475238) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 135805189808295) (lf 8191291202118238208026) (lf 135805189808295) (lf 135805189808295)) (lf 3539321)) (node (node (lf 10805829787) (lf 15436447846) (lf 10805829787) (lf 10805829787)) (node (lf 1053955576194228418) (lf 9150639026026098540640) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1974385) (lf 1071957877524906022) (lf 1974385) (lf 1974385)) (lf 112155286749191))) (node (node (node (lf 106663500726406) (lf 1080949682677350424) (lf 106663500726406) (lf 106663500726406)) (node (lf 837765199746654370) (lf 116561923440716) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14698602707) (lf 114358336749576) (lf 14698602707) (lf 14698602707)) (node (lf 3293455) (lf 891817186803892286) (lf 3293455) (lf 3293455))) (node (node (lf 5435957257) (lf 1008918477186793548) (lf 5435957257) (lf 5435957257)) (node (lf 105015911211163) (lf 981894675969933366) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099727) (lf 8781541973183208931348) (lf 122610245099727) (lf 122610245099727)) (lf 3490135)) (node (node (lf 101715094462601) (lf 1026932871938015272) (lf 101715094462601) (lf 101715094462601)) (node (lf 118211393167559) (lf 9150666034429723279432) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 8781442900588476366880) (lf 66528037642341) (lf 66528037642341)) (lf 918817895927611416)) (node (node (lf 10625756950164884619280) (lf 918844286689706056) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912724033677) (lf 6051162634893771505672) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 8781650069469870669862) (lf 811091) (lf 811091)) (lf 12483354750))) (node (node (node (lf 1237127) (lf 125354526933016) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 131955623329876) (lf 3288719399) (lf 3288719399)) (node (lf 117112082825364) (lf 7674539165976971395084) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244321) (lf 114362363281476) (lf 3244321) (lf 3244321))) (node (node (lf 1812111379) (lf 125355869110312) (lf 1812111379) (lf 1812111379)) (node (lf 516129) (lf 1117010363385823286) (lf 516129) (lf 516129)) (node (lf 123710025113761) (lf 96767089967126) (lf 123710025113761) (lf 123710025113761)) (lf 3424613)) (node (node (lf 102814874558611) (lf 1026940568519524392) (lf 102814874558611) (lf 102814874558611)) (node (lf 57729796874309) (lf 1026937271729553492) (lf 57729796874309) (lf 57729796874309)) (node (lf 1630363545428901930) (lf 936836690403262496) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 117656804573224)) (node (node (lf 11208532131) (lf 1080981569856733270) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 7674539163777948139528) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 12349472816) (lf 7986798679) (lf 7986798679)) (lf 963886874261880843))) (node (node (node (lf 352267) (lf 8855473066865280729112) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951382) (lf 12349177868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3522871) (lf 936859780147445834) (lf 3522871) (lf 3522871))) (node (node (lf 117108257235091) (lf 16643981352) (lf 117108257235091) (lf 117108257235091)) (node (lf 55531042021443) (lf 1117002671233892424) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876132) (lf 130851950936086) (lf 1876132) (lf 1876132)) (lf 3375473)) (node (node (lf 720662262378037388) (lf 126452293746728) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 1080981566769725526) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 101166076461092) (lf 69826438291503) (lf 69826438291503)) (lf 14362001419)) (node (node (lf 56628540137507) (lf 13690830902) (lf 56628540137507) (lf 56628540137507)) (node (lf 62127843418129) (lf 6494001586253917896712) (lf 62127843418129) (lf 62127843418129)) (node (lf 1720444884563640382) (lf 130853695766576) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 117656804900950)))) (node (node (node (node (lf 155659) (lf 126452897923174) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 16107651184) (lf 1400875) (lf 1400875)) (node (lf 8855446076609772716176) (lf 101164197412872) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3178761) (lf 111063023288394) (lf 3178761) (lf 3178761))) (node (node (lf 1433735) (lf 15033663584) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 136355548954736) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 7674566191972782178324) (lf 53332690034775) (lf 53332690034775)) (lf 3178833)) (node (node (lf 963857191810515078) (lf 12483280936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1026937276964864197) (lf 9150503904843137646664) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 135255433986214) (lf 6125057710773940551712) (lf 135255433986214) (lf 135255433986214)) (lf 3359103)) (node (node (lf 10671579287) (lf 1409150) (lf 10671579287) (lf 10671579287)) (node (lf 1679437) (lf 9150621013826612281444) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 855775195645329446) (lf 62129454063665) (lf 62129454063665)) (lf 123151745204235))) (node (node (node (lf 4630585349) (lf 83566507917336) (lf 4630585349) (lf 4630585349)) (node (lf 1053944579064422562) (lf 125358016593996) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698569875) (lf 9127657480) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 114361960628286) (lf 3227925) (lf 3227925))) (node (node (lf 9731940489) (lf 1117015863360159840) (lf 9731940489) (lf 9731940489)) (node (lf 104466155389082) (lf 1117002666804314166) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008928926708973726) (lf 936830093333495828) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3473755)) (node (node (lf 101715631349897) (lf 963886874261880872) (lf 101715631349897) (lf 101715631349897)) (node (lf 127008023109831) (lf 8855392030659290234956) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738601) (lf 101165808025632) (lf 66527500738601) (lf 66527500738601)) (lf 1116976279532273688)) (node (node (lf 123705863938201) (lf 1035937877001551944) (lf 123705863938201) (lf 123705863938201)) (node (lf 114362968211596) (lf 7674476113383164837896) (lf 114362968211596) (lf 114362968211596)) (node (lf 2023635) (lf 104465013653546) (lf 2023635) (lf 2023635)) (lf 981894678989979720))) (node (node (node (lf 40134926082057) (lf 136349643374616) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449468971) (lf 123159664394326) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 91268860657676) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260711) (lf 111063962566726) (lf 3260711) (lf 3260711))) (node (node (lf 12013707411) (lf 442408) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 1026943867054456886) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 101165136936982) (lf 6913040483) (lf 6913040483)) (lf 3408231)) (node (node (lf 120407194820755) (lf 1026943867054456872) (lf 120407194820755) (lf 120407194820755)) (node (lf 12101532530700077023300) (lf 8486484176279750525014) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15973834922) (lf 130852622024736) (lf 15973834922) (lf 15973834922)) (lf 1409035)) (node (node (lf 12013854883) (lf 1117012565899018330) (lf 12013854883) (lf 12013854883)) (node (lf 13893198023) (lf 7305631303900850290696) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 104465416306736) (lf 16712130775) (lf 16712130775)) (lf 1035944471588290644))) (node (node (node (lf 9887797105876965343236) (lf 123155772080168) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703081) (lf 128657893703776) (lf 7583703081) (lf 7583703081)) (node (lf 1794139) (lf 7453376395475658784780) (lf 1794139) (lf 1794139)) (node (lf 3522881) (lf 122059750096976) (lf 3522881) (lf 3522881))) (node (node (lf 116558434312338) (lf 117653515976744) (lf 116558434312338) (lf 116558434312338)) (node (lf 55531042086981) (lf 981896881435787340) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 8191120065332397817882) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 87971467526284) (lf 1117024657037197352) (lf 87971467526284) (lf 87971467526284)) (node (lf 99740291233317385788735498) (lf 8855446081551400173658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090831) (lf 999889284209819684) (lf 132507192090831) (lf 132507192090831)) (lf 15301640203)) (node (node (lf 127005338427555) (lf 15033172022) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912858317001) (lf 7674593206973476683784) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040033) (lf 936853188446388286) (lf 2040033) (lf 2040033)) (lf 1053962166686400523)))) (node (node (node (node (lf 548899) (lf 131949851967499) (lf 548899) (lf 548899)) (node (lf 96218878664867) (lf 116561655005256) (lf 96218878664867) (lf 96218878664867)) (node (lf 5704933443) (lf 7453367386077380771848) (lf 5704933443) (lf 5704933443)) (node (lf 3178765) (lf 1507432) (lf 3178765) (lf 3178765))) (node (node (lf 1695919) (lf 16107405424) (lf 1695919) (lf 1695919)) (node (lf 1515672) (lf 112162668904502) (lf 1515672) (lf 1515672)) (node (lf 69825498701911) (lf 96766955749396) (lf 69825498701911) (lf 69825498701911)) (lf 3375445)) (node (node (lf 18143619768329) (lf 1008916274136809512) (lf 18143619768329) (lf 18143619768329)) (node (lf 56630687899719) (lf 8486511190180933402696) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 91270202834976) (lf 57731273498697) (lf 57731273498697)) (lf 3473791)) (node (node (lf 14966579351) (lf 116559775957046) (lf 14966579351) (lf 14966579351)) (node (lf 1495239061920104516) (lf 9150639029324633423974) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1657386792259289136) (lf 891803992664358950) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 9060728886))) (node (node (node (lf 4630683653) (lf 10200989720) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 136353133035596) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647172) (lf 5682272791614206427148) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227927) (lf 130854635290686) (lf 3227927) (lf 3227927))) (node (node (lf 10805715081) (lf 126454307209318) (lf 10805715081) (lf 10805715081)) (node (lf 8523341879) (lf 1035940071326974006) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1071938082557460500) (lf 1843297) (lf 1843297)) (lf 3375457)) (node (node (lf 828750302635278472) (lf 1117009263874179112) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8486466157489704943750) (lf 1035940072937799756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129453998121) (lf 7453376406470775062560) (lf 62129453998121) (lf 62129453998121)) (lf 10470088758)) (node (node (lf 1008894837821505680) (lf 1080976072298594380) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6376005711) (lf 7305577260705321746440) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 111062083518506) (lf 2023543) (lf 2023543)) (lf 1117002667811340360))) (node (node (node (lf 110511187435657) (lf 8043744270026546003992) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702699) (lf 131955757547606) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631447) (lf 93467883945996) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260715) (lf 8781587036667273412678) (lf 3260715) (lf 3260715))) (node (node (lf 14161207443) (lf 14227767336) (lf 14161207443) (lf 14161207443)) (node (lf 13624713411) (lf 1080989262411497526) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 108861718052886) (lf 1876069) (lf 1876069)) (lf 3359083)) (node (node (lf 981871590655615122) (lf 1035953265466703912) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 114912455614601) (lf 8486511197877514797142) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 7674593222366639472676) (lf 1957999) (lf 1957999)) (lf 1523847)) (node (node (lf 1315073083908046852) (lf 1117015864433901664) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 16040714439) (lf 8191075019440519381000) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161192) (lf 107763951239216) (lf 206716307161192) (lf 206716307161192)) (lf 116556688949259))) (node (node (node (lf 112710479126669) (lf 12483657884) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 126459138850916) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224209946) (lf 8781541968785162420236) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227975) (lf 8781650092559614853200) (lf 3227975) (lf 3227975))) (node (node (lf 47830433718291) (lf 126450682740776) (lf 47830433718291) (lf 47830433718291)) (node (lf 125907571876035) (lf 117660227453014) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 12349292570) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 4228128799) (lf 1523884) (lf 4228128799) (lf 4228128799)) (node (lf 120410282221763) (lf 1026940570264436826) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411994831) (lf 7674638259462424887334) (lf 131407411994831) (lf 131407411994831)) (lf 15704342539)) (node (node (lf 126455515504774) (lf 16107044918) (lf 126455515504774) (lf 126455515504774)) (node (lf 132505178579145) (lf 93467615510536) (lf 132505178579145) (lf 132505178579145)) (node (lf 3187075) (lf 1071961177267748926) (lf 3187075) (lf 3187075)) (lf 119855223881739)))) (node (node (node (node (lf 1597575) (lf 918820096091717656) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 128656283091016) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430150867) (lf 891787499989942280) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 7453367415764194721854) (lf 3162383) (lf 3162383))) (node (node (lf 3288473613) (lf 125354795368502) (lf 3288473613) (lf 3288473613)) (node (lf 16644513944) (lf 123157785346102) (lf 16644513944) (lf 16644513944)) (node (lf 123710025195735) (lf 104463537258516) (lf 123710025195735) (lf 123710025195735)) (lf 3490133)) (node (node (lf 84122774184073) (lf 1117002666804314152) (lf 84122774184073) (lf 84122774184073)) (node (lf 98531217821735768159698950) (lf 1026930674659786824) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243881) (lf 7674638256163890004000) (lf 62129454243881) (lf 62129454243881)) (lf 136348502523915)) (node (node (lf 6509830175) (lf 123157785968736) (lf 6509830175) (lf 6509830175)) (node (lf 1495239061920055308) (lf 9150666053121420951658) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16174948529) (lf 8781587019075087368230) (lf 16174948529) (lf 16174948529)) (lf 119859250413579))) (node (node (node (lf 188423) (lf 116558433779736) (lf 188423) (lf 188423)) (node (lf 95119165653132) (lf 123159530176596) (lf 95119165653132) (lf 95119165653132)) (node (lf 117112149942421) (lf 7010456379322219577356) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490073) (lf 108864805060676) (lf 3490073) (lf 3490073))) (node (node (lf 14027071633) (lf 116559775957032) (lf 14027071633) (lf 14027071633)) (node (lf 105015844126878) (lf 1117009263874179126) (lf 105015844126878) (lf 105015844126878)) (node (lf 1585320401457250336) (lf 720658410730946582) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490145)) (node (node (lf 10404368998033136959498) (lf 1026938369496236072) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 40136939708425) (lf 8855401042256591503444) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801099) (lf 891800694129475616) (lf 61030076801099) (lf 61030076801099)) (lf 10470088830)) (node (node (lf 2617548835) (lf 1080980470345105492) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 7674521149379438624776) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 130853293113386) (lf 8121147447) (lf 8121147447)) (lf 1008918473160097803))) (node (node (node (lf 109961364447366) (lf 981868290106933272) (lf 109961364447366) (lf 109961364447366)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068439) (lf 7674638245168773726220) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211569) (lf 999907975907491910) (lf 3211569) (lf 3211569))) (node (node (lf 1220629) (lf 15301640232) (lf 1220629) (lf 1220629)) (node (lf 14161633475) (lf 136347898544182) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727339044) (lf 114359276273686) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506539)) (node (node (lf 88521223397525) (lf 125352782102568) (lf 88521223397525) (lf 88521223397525)) (node (lf 936859236700815496) (lf 8486529212276024311894) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826572574799) (lf 7674638258362913259556) (lf 69826572574799) (lf 69826572574799)) (lf 13690830859)) (node (node (lf 15302230181) (lf 131952939090032) (lf 15302230181) (lf 15302230181)) (node (lf 62128917192783) (lf 828752500516749320) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130745) (lf 8191291214212866113584) (lf 16712130745) (lf 16712130745)) (lf 1035945571099918422))) (node (node (node (lf 112160656195725) (lf 136350985846904) (lf 112160656195725) (lf 112160656195725)) (node (lf 131953275027600) (lf 15301853284) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245001371) (lf 114358605185036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457353) (lf 15972810856) (lf 3457353) (lf 3457353))) (node (node (lf 84023517546404981246148614) (lf 112162668904488) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 117111747322053) (lf 123157785591904) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118569510) (lf 7674728324857902694426) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3424633)) (node (node (lf 6375596059) (lf 14362706006) (lf 6375596059) (lf 6375596059)) (node (lf 129206509461699) (lf 8486529217773582450784) (lf 129206509461699) (lf 129206509461699)) (node (lf 8855513644349823500462) (lf 855785095410728998) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1106046)) (node (node (lf 57727112241189) (lf 13691732044) (lf 57727112241189) (lf 57727112241189)) (node (lf 132505178579089) (lf 96766150443016) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293443) (lf 13154844740) (lf 3293443) (lf 3293443)) (lf 1080987063388209163))))) (node (node (node (node (node (lf 286725) (lf 1080989262411497483) (lf 286725) (lf 286725)) (node (lf 57727649128485) (lf 15302344804) (lf 57727649128485) (lf 57727649128485)) (node (lf 8855378520966094717072) (lf 891813890416492552) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3514795) (lf 1071965575314260038) (lf 3514795) (lf 3514795))) (node (node (lf 1433745) (lf 14228357204) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 131957099724906) (lf 12550824099) (lf 12550824099)) (node (lf 120410617757850) (lf 8781650055176219508748) (lf 120410617757850) (lf 120410617757850)) (lf 3391821)) (node (node (lf 7895918115861830975622) (lf 126456320278568) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1026932878649893058) (lf 128655343730794) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135255904018630) (lf 936833391868379162) (lf 135255904018630) (lf 135255904018630)) (lf 3187075)) (node (node (lf 10805829783) (lf 15704883306) (lf 10805829783) (lf 10805829783)) (node (lf 1053962173398221003) (lf 1080987064327864416) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 62129856913489) (lf 7305766428382346068006) (lf 62129856913489) (lf 62129856913489)) (lf 112155286749195))) (node (node (node (lf 872488965) (lf 1116978479696379928) (lf 872488965) (lf 872488965)) (node (lf 1053937981860438178) (lf 117661435084876) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14430134467) (lf 8191291192222633558024) (lf 14430134467) (lf 14430134467)) (node (lf 3326223) (lf 8781541996272953114686) (lf 3326223) (lf 3326223))) (node (node (lf 3288604689) (lf 1080976071224852556) (lf 3288604689) (lf 3288604689)) (node (lf 102816351084699) (lf 1026930672914726966) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245099679) (lf 909808495569223700) (lf 122610245099679) (lf 122610245099679)) (lf 3359067)) (node (node (lf 88520954912905) (lf 1035940071326973992) (lf 88520954912905) (lf 88520954912905)) (node (lf 127007486189767) (lf 1117002667207360584) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227529) (lf 855785095008075808) (lf 62129454227529) (lf 62129454227529)) (lf 954846692946640920)) (node (node (lf 88521357631641) (lf 954873083708735560) (lf 88521357631641) (lf 88521357631641)) (node (lf 114362968260804) (lf 6124949611188743929864) (lf 114362968260804) (lf 114362968260804)) (node (lf 811059) (lf 855785095679164458) (lf 811059) (lf 811059)) (lf 918844280247222283))) (node (node (node (lf 1368199) (lf 126454038577176) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (node (lf 14295793812) (lf 8191048000041778364428) (lf 14295793812) (lf 14295793812)) (node (lf 3195173) (lf 8191291225207982391364) (lf 3195173) (lf 3195173))) (node (node (lf 1812127763) (lf 126455380754472) (lf 1812127763) (lf 1812127763)) (node (lf 4228259873) (lf 1026940568519524406) (lf 4228259873) (lf 4228259873)) (node (lf 15101321377) (lf 8191147084731138834454) (lf 15101321377) (lf 15101321377)) (lf 3457381)) (node (node (lf 120407060603027) (lf 1035947767908483112) (lf 120407060603027) (lf 120407060603027)) (node (lf 44535120437257) (lf 1035944470984310868) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 8781587015776552484896) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 126452897726504)) (node (node (lf 11476967587) (lf 117659287928918) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 693629116385280008) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 101166881767472) (lf 7986798647) (lf 7986798647)) (lf 981901273039798283))) (node (node (node (lf 614411) (lf 11544002600) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 14630764634) (lf 16040583343) (lf 16040583343)) (node (lf 1108003719927611542) (lf 101164465848332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3350935) (lf 122059347443786) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670547) (lf 1032232) (lf 117108525670547) (lf 117108525670547)) (node (lf 46734412161093) (lf 109963646058568) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369535652) (lf 6272613645666841002010) (lf 15369535652) (lf 15369535652)) (lf 3408241)) (node (node (lf 87971467575444) (lf 1080992560946429992) (lf 87971467575444) (lf 87971467575444)) (node (lf 58829979623499) (lf 1117010363788755030) (lf 58829979623499) (lf 58829979623499)) (node (lf 110620845065368920025317422) (lf 114360215797796) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 14630838362)) (node (node (lf 88858040197222780681601030) (lf 14227767350) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62128917192777) (lf 828753600028393480) (lf 62128917192777) (lf 62128917192777)) (node (lf 1720444884563509310) (lf 882809992917844030) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 117656200593419)))) (node (node (node (node (lf 286731) (lf 1080992560946429963) (lf 286731) (lf 286731)) (node (lf 1342097980609806346) (lf 16644522104) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1728595) (lf 1071957875511640072) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 13960151120) (lf 3211529) (lf 3211529))) (node (node (lf 1695879) (lf 15302099044) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 16107159664) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034767) (lf 87970862596116) (lf 53332690034767) (lf 53332690034767)) (lf 3211601)) (node (node (lf 1253401) (lf 918844280247222312) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 918844283602698312) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 738678306798600224) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3383707)) (node (node (lf 12819095707) (lf 12483657782) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921925) (lf 1035953267077333092) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662138960) (lf 8781505954281794551846) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 125351036895243))) (node (node (node (lf 1409392645) (lf 954846689523728408) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 126457528238156) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043744303020015894674) (lf 130851011411976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3277077) (lf 8191291221909447508030) (lf 3277077) (lf 3277077))) (node (node (lf 10805715085) (lf 123155772325984) (lf 10805715085) (lf 10805715085)) (node (lf 102816283967642) (lf 109959619084342) (lf 102816283967642) (lf 102816283967642)) (node (lf 1008928926708908190) (lf 122055723565076) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490139)) (node (node (lf 720660063086346376) (lf 981901273039798312) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7896134315035445444742) (lf 9150539935839179931724) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139051561) (lf 1071957877122252832) (lf 57731139051561) (lf 57731139051561)) (lf 83571944439832)) (node (node (lf 123705863938193) (lf 109962706534472) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695823) (lf 76974940848136) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 107763548586026) (lf 2023603) (lf 2023603)) (lf 1008916276754251848))) (node (node (node (lf 79790579942186610048679940) (lf 10201579544) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856248672326) (lf 8191102043237306908684) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3309863) (lf 909835983359918150) (lf 3309863) (lf 3309863))) (node (node (lf 14161191059) (lf 1523752) (lf 14161191059) (lf 14161191059)) (node (lf 4765294659) (lf 1035951066443415606) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1071957876451164182) (lf 7181475939) (lf 7181475939)) (lf 3424615)) (node (node (lf 120409073901723) (lf 1035951066443415592) (lf 120409073901723) (lf 120409073901723)) (node (lf 12101532530700077006856) (lf 8855419057754612645974) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 130857655943338) (lf 1071944679627227168) (lf 130857655943338) (lf 130857655943338)) (lf 116559775957003)) (node (node (lf 12013887651) (lf 119858311184474) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 7453205256490795139080) (lf 14966972619) (lf 14966972619)) (node (lf 16577781975) (lf 8191210149419573297200) (lf 16577781975) (lf 16577781975)) (lf 1080980466318344203))) (node (node (node (lf 1207006482650996746) (lf 125354795368488) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 62125695639569) (lf 131956428636256) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232909840411) (lf 108861046964236) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 13959495760) (lf 3547567) (lf 3547567))) (node (node (lf 116558702747794) (lf 119852807667752) (lf 116558702747794) (lf 116558702747794)) (node (lf 55531042021381) (lf 1035940076964331596) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616135) (lf 7010555466210603302938) (lf 61029942616135) (lf 61029942616135)) (lf 3506545)) (node (node (lf 1302559) (lf 131949851967528) (lf 1302559) (lf 1302559)) (node (lf 113813212455107) (lf 9150593986731289870426) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192090799) (lf 828759099599880230) (lf 132507192090799) (lf 132507192090799)) (lf 15435874315)) (node (node (lf 95668720124038) (lf 15301640246) (lf 95668720124038) (lf 95668720124038)) (node (lf 132505178595533) (lf 91268592222216) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974497) (lf 12752191550) (lf 1974497) (lf 1974497)) (lf 1080983764853276683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502573176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 117661166649416) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933395) (lf 107761266884616) (lf 5704933395) (lf 5704933395)) (node (lf 3195149) (lf 15973417070) (lf 3195149) (lf 3195149))) (node (node (lf 927837191354318982) (lf 16644276344) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 2031801) (lf 116560715481142) (lf 2031801) (lf 2031801)) (node (lf 69825498701903) (lf 8191147083631627206676) (lf 69825498701903) (lf 69825498701903)) (lf 3391829)) (node (node (lf 18143619751945) (lf 1026930672914726952) (lf 18143619751945) (lf 18143619751945)) (node (lf 98530627489893313900199942) (lf 8486529204579442917448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 747685506053357600) (lf 57731273498665) (lf 57731273498665)) (lf 3506559)) (node (node (lf 14966841503) (lf 123156845822006) (lf 14966841503) (lf 14966841503)) (node (lf 12248998395249496195084) (lf 9150666050922397696102) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194321) (lf 114360350015526) (lf 16175194321) (lf 16175194321)) (lf 8456159243))) (node (node (node (lf 4630814725) (lf 12483493912) (lf 4630814725) (lf 4630814725)) (node (lf 792728653582860428) (lf 13691240524) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681647124) (lf 7305586270103599759372) (lf 186922681647124) (lf 186922681647124)) (node (lf 3277079) (lf 999903577860980798) (lf 3277079) (lf 3277079))) (node (node (lf 11879456905) (lf 1409064) (lf 11879456905) (lf 11879456905)) (node (lf 8523341855) (lf 1117004865827602486) (lf 8523341855) (lf 8523341855)) (node (lf 53332689952801) (lf 6493974572352735019030) (lf 53332689952801) (lf 53332689952801)) (lf 3408225)) (node (node (lf 828750302635262088) (lf 116556688949288) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1646665) (lf 8043744303011894837332) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 7674737335355692335136) (lf 66527500509225) (lf 66527500509225)) (lf 116558702215179)) (node (node (lf 1008894837821472912) (lf 112161729790028) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449747535) (lf 7674512142180183867400) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 8191264189316566958122) (lf 8523817079) (lf 8523817079)) (lf 109960223506504))) (node (node (node (lf 83572548509830) (lf 8265105198911463276568) (lf 83572548509830) (lf 83572548509830)) (node (lf 11879702695) (lf 136353804124246) (lf 11879702695) (lf 11879702695)) (node (lf 118211661586583) (lf 8191120057635816423436) (lf 118211661586583) (lf 118211661586583)) (node (lf 3309867) (lf 122059079008326) (lf 3309867) (lf 3309867))) (node (node (lf 12013756563) (lf 14362001448) (lf 12013756563) (lf 12013756563)) (node (lf 14161584323) (lf 125352782102582) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264581) (lf 8191246163922941165590) (lf 57731139264581) (lf 57731139264581)) (lf 3391851)) (node (node (lf 981886983952629915) (lf 1053967664244621352) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 114912455598217) (lf 8855446079352376918102) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929895) (lf 8191102056431446442020) (lf 62129856929895) (lf 62129856929895)) (lf 1523723)) (node (node (lf 125905692565667) (lf 1080989266438127716) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 720650714149552136) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161192) (lf 108863462883376) (lf 206716307161192) (lf 206716307161192)) (lf 981902375571374166))) (node (node (node (lf 112711552868493) (lf 112161730035788) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409680) (lf 128658162139236) (lf 97318457409680) (lf 97318457409680)) (node (lf 1558295504352788506) (lf 7674755338759085572108) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293511) (lf 1071971067906293840) (lf 3293511) (lf 3293511))) (node (node (lf 47832447000599) (lf 128649974431784) (lf 47832447000599) (lf 47832447000599)) (node (lf 117111747289283) (lf 1117012566838542426) (lf 117111747289283) (lf 117111747289283)) (node (lf 65427854647335) (lf 7674701303260138422298) (lf 65427854647335) (lf 65427854647335)) (lf 3252619)) (node (node (lf 6375612447) (lf 13423181896) (lf 6375612447) (lf 6375612447)) (node (lf 129206375243971) (lf 1035947769519194202) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 96768163708966) (lf 131407411994799) (lf 131407411994799)) (lf 16643981319)) (node (node (lf 1035923583015338118) (lf 16643981366) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724066449) (lf 828759097586614280) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227907) (lf 891820490707484740) (lf 3227907) (lf 3227907)) (lf 1026943867054456843)))) (node (node (node (node (lf 1335443) (lf 981870490875019288) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 131954818023496) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698586323) (lf 7674755336560062316552) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 7674728344649111994430) (lf 3211535) (lf 3211535))) (node (node (lf 5435957261) (lf 136351925371000) (lf 5435957261) (lf 5435957261)) (node (lf 16644513944) (lf 125356808634422) (lf 16644513944) (lf 16644513944)) (node (lf 123710025195727) (lf 882786897804951572) (lf 123710025195727) (lf 123710025195727)) (lf 3359063)) (node (node (lf 101715094462613) (lf 109959619084328) (lf 101715094462613) (lf 101715094462613)) (node (lf 113812943986883) (lf 8855473093253559795784) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500755017) (lf 96767761055776) (lf 66527500755017) (lf 66527500755017)) (lf 85772108619800)) (node (node (lf 53328528744465) (lf 126456320852070) (lf 53328528744465) (lf 53328528744465)) (node (lf 114912724082885) (lf 1080992561886003306) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124760752) (lf 122056931524646) (lf 132507124760752) (lf 132507124760752)) (lf 125356808634379))) (node (node (node (lf 319495) (lf 117657945423896) (lf 319495) (lf 319495)) (node (lf 96768634421388) (lf 125358553464916) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295908548) (lf 7231817308207136849932) (lf 14295908548) (lf 14295908548)) (node (lf 3195163) (lf 8781541999571487998020) (lf 3195163) (lf 3195163))) (node (node (lf 14027202705) (lf 117659287601192) (lf 14027202705) (lf 14027202705)) (node (lf 12819218590) (lf 116556688949302) (lf 12819218590) (lf 12819218590)) (node (lf 1585320401457250336) (lf 828753600967917590) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3514795)) (node (node (lf 87421711769747) (lf 1035945568885194792) (lf 87421711769747) (lf 87421711769747)) (node (lf 57729796874311) (lf 9150548947436481200212) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076604459) (lf 111061412429856) (lf 61030076604459) (lf 61030076604459)) (lf 1105960)) (node (node (lf 2886000675) (lf 116559776301140) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 82472499068936) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 999892582744703018) (lf 8523800679) (lf 8523800679)) (lf 1053954470104891403))) (node (node (node (lf 900803498022609030) (lf 1008889887871205400) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (node (lf 135804116066455) (lf 96766418878476) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244337) (lf 8781650087062056714310) (lf 3244337) (lf 3244337))) (node (node (lf 1243006692703223812) (lf 15435874344) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 945866985711370435) (lf 918844287629230152) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1603336999258325028) (lf 8191291199919214952470) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 88521223397517) (lf 1053968763756265512) (lf 88521223397517) (lf 88521223397517)) (node (lf 110514207752328) (lf 1026938371241181270) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826572574767) (lf 792723701350400036) (lf 69826572574767) (lf 69826572574767)) (lf 14228185172)) (node (node (lf 1368103) (lf 136350985601144) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 7674584199774221926408) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712122552) (lf 936845486496284720) (lf 16712122552) (lf 16712122552)) (lf 1053959967663112203))) (node (node (node (lf 112161729937549) (lf 1278006) (lf 112161729937549) (lf 112161729937549)) (node (lf 131953275011216) (lf 128658296356966) (lf 131953275011216) (lf 131953275011216)) (node (lf 120410684874907) (lf 122055186694156) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162443) (lf 1071978764487688286) (lf 3162443) (lf 3162443))) (node (node (lf 87421443301523) (lf 116560715481128) (lf 87421443301523) (lf 87421443301523)) (node (lf 125907840344261) (lf 1035953271103864932) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941383) (lf 882790196339834906) (lf 135805726941383) (lf 135805726941383)) (lf 3449251)) (node (node (lf 4228112407) (lf 14631141466) (lf 4228112407) (lf 4228112407)) (node (lf 129207314800843) (lf 1026943868799320160) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317913600174) (lf 891813892429758502) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1032203)) (node (node (lf 26940786663433) (lf 14228602964) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353737) (lf 8191147077034557440008) (lf 132506252353737) (lf 132506252353737)) (node (lf 3318163) (lf 999906881764573252) (lf 3318163) (lf 3318163)) (lf 1117015861950873696))))))
set_option maxRecDepth 524288 in
private def p29668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199c37146b38cce1b4a349c6670d251ac635986e08c8f1b7c35845fb8e12191a2d5c6f10b55005e2fd80168bef17dc00b45f38be6005a7cdc1711f353e7e0568f3e9ec3011c7b04121808604820f7c04703dd07ce02381f283e3011c0f841f5808e07d2198c04906610416022810482170114085410d808a043202fc04300bd04260228108820f0114083433380920cca197c049065d197608f865c9d8f0b6476341f7808e07da7cec045030e048c082464d830e011408d864c9f37018c062813a8c97028c3254f6982f600fc1468f689d8313147604f99821e0a5219ac04906693e5e25784b10cab109424346438caa190a009c17f0025270624a89c08c9f0fd41d345fd802e17f43274f958186044407c4f93838a076a7c8c10308cd3e3e19484669f1b09842c1405b8086016a7c5c3d30a1d188e28d8eee8103188c0404f89817e3e1e1e4809691370ad444d4057823a015a7c2c0df0c5f1b7c3174f838ce218327a7cf4f02b51a0633987090d013cd612a80968c3b00ec040861d0e0e183402980071e693e0613a80969e9302047a480fa92cf25844b3856112dd3dfe0238257012d3df614680129e9b022413e45f981460efc27985f88d1b1a341f446278c4e0202758c4b71d6117e61058343007617e279dc61d01013cd679a81e88de71c2c37985aa8cbf00ec0fd802b009d18e6308865e8c27045405081ff048a004e01d86130d66193c0f38013000e3cea309c03b0c2618e47a646418c6a19027bdc09508153de60ed8f77838e08ea32ec0c90cb919e633386789eeb08cc7b9c1c703b1187e30f80809d6302041f58eb10c393dc605882769edf04a414f4f6d8076026403580511ed7184430c4f69818e03e27b3c419091a11ca7b2c48d16fd3cb60238f2c8caf104c21a420f80ca083a32ac6df0ca9186e32b86b30c353d8e058823504ed17f635985fc9ec3095c0f74f5f810a022c02b4f2388263c8a303c6070d393cb612b8f2c881b103425d4f5d8b6e175a7adc7110d531c2c3544f5989763d5e20685d88dfb1bfc37e46258c4a020234bc70b0d2d3d562e084950bcd3d460c782c09e8b144c74e470d815e3d1233bc70f0e1a3c6a090c0b50242015a33ac3d7095d197602281930209184637b86108c9700fc0ff864a8cb70b541d646538ca61974138464b8052013a30bc7090c2d192632d82708c033a3c360421180ca00fc0df8f510422192c2ffc7090ca517d633c80810c02189a004c6490c9e17d42ff860d0cee0022310c621010117e6040861d0c4217d42fc860d0cea002600480529ea71bdc33a4f51837e07a27a7c01f04593d36027800501f11976384865c9e970f1404b4f479e8e020231ac6f70c693d2631a86f70c413d1e3118ecd01f1002600483189e8b058c03d46318e0e18c27a1c6df0c85241e2b089069e733ce43244f418e0e192279fc04300ad19c638386708c7f020431f87090c3d3cf604282768c9b032408246378c6e1b7c3264f3b81f2013c3188f398e0e1832315c7090c553cde38886d78e161b5a79ac64f010217fc3124f3381a2056a32dc0810cb61c1c30e4f31810a021c1604f2f808e098c796c1c503dd0176021805c8dd71c542c886058c0a1baa795ce910ba93ca601181d89d2b0f641d342bb8b6e3a5215cc2bb01220ae2793c09305793bae1f385311dd5199617e843e8c1318243324f25839a16ca661c1e119853c8e21b8f218d3a1764303c6070e05182e305870c9e3f01d41d64f1d8b72147c2ea4f1b8b6e179a305c60b0df2176278cc09509613c5e2db85d89e2b3b240124f138976104435c8f118d3210da4ebc26d13ad3c3e2e185e68cc31c3c3304f0d89721a5c38586b69e1706ac7834f0983363c1e07481669e0b1074781c0e908813c0620984369cab156c18a8e548deb1bd42d546998dfe1a6231ec6070c793bfe34a86a78e1e1a9a77ec6a70e1e1be277dc0bb04ed180e301866305213be622786950d3f1c3c34f4ef785560ab414382269deb1724779c0f708a13bc612e82269ddf178c2c78eed8e1a1c3c3724eeb8baa3ba625c840d8dfa1bfc35c4403880602242064ee78b860ad41474ee5882210d2771c02106093b860e481c7055d3b7e15582af038e3b7612f82269db7010c05b80569d5b0b647564ed9879a0b641c54ed7984a0cfc60d4ed5803e076a000c007000209140f48ed384e21924383865a9da3021404484ae9d9f012419885cf065d016602180b5024e0162766c6df0c6d3b2e04780249d9307242d944638b9e118c02483cd06613b1e02483cd065d3b161e7838a9d870f5c04b4ec18792062c2554ebf8b96177a75ec02101dd06e605a8043025a015a0d9c1b9010a06ca75dc3c908153ae613e8eb7812206d275ac043016e016a759c0bb04f93ac6383868c9d5f096c2c04ead879a0e0a234c4690b5a118a755c3c9081602142574ea988ca118c2e784ac9d430b5475044ad878e01241a882d3066112a6256809309513a9e02180b906ae016a752c18b098a0f242574ea380860f1c1aa83309d430e7c1e283829d3f11540984e9d8bae137474dc6fb0d871c2c3614e9986ce11da74bc0cf01b2059a74ac5d71d271794748c6f91d1f1c3c3864e8d8b761762745c0d902a93a262d6850d0a0e09940f74e878a6e176a742c5bd0bb13a0e2108423004907de0e5825d03ed3a06246841908e1) (ReplayFast.packedGroup 6 0x44061bc83aaa1ff1a2c36450fda092138a87dc2190a9943e61b983a8a1ef156487ac4cf209e1502879c49108e143c62ab84d30a8143be03c823aa1db0bd401250eb8d7e1ba2874c1e11b053ce679c8052a1cf0f842c750e59d1e1792871c69d08694386076816aa1bf15542f24f8f8a5a3a72312c5cf1f1d15a62b486b10c49437626784dca1b714cc2eb50d986ce11c2304c41f090d0a462de82908c07180c3894291852217643048704a1af1a743818e84a1ab124423950d38d9e1c4a868c2572191073e0e785b2a19f0a1c2d950cd9d02123435486b70975432e03282430c4943260e281f086db0ee4168831d0d020db2863c0bf08114316831838aa187019c1dd867ea18302c4118807ea17f16fc2f250bd817642ee0c48096a17302ec85bc18b012d42d612a822f2167071c11250b1816a3cfa58fc52b0a4a2c7a857c5190a3e144c58c46778cee1be2856c51f1cfa368427a8e58a157104c23950a98a4a1384853ce9b0bad3e0e0228f82a14b109481150a3899e137a84dd09b053942862c8909f8c0a1c0284dc189213542767ad8472a13717b40db4f83809211a218dc3b306823e0c18d50998cce196284bc50303e1425612c82bea1273dac0354fc58132009c2628fc50809424612f8096a11f098c0f7508d83120afa845c0d702b53d2601e8f48827705e409d864101f5422603b823aa10f022402d5085831a03440865051879a4142841c4b90d6e1ae434b86fd087610dc19d85a30ba942062a1907f85620834154427f8d5e1c5c35686d50ab215042d085e284f309fc0438278a0fb01e40b6507ba0f641f4472852914f541f6299852511b941ee54688e30a5a29e283cc07d047541de12c82c0a0eb0ae450889e1056a17746f750739d1e178a838c4cd09b941be2088436a0d31044834506d892a3d5425d906b8d7a1c5a834cf55086e419e34c8712a0cb14b42ea4f238b6e3c8a831c425090541860658152a0bf15642f2505d85fa111a82dc41f0cc9416612f82bea0af107c21f505587ae1602829c0b30811414616c8330a09f136c35f86d8a09b02cc03f504b8746412616a8304a08f124425d5045883e11027f4c3791fd1410e34b86c309b6169421a504185da0e6a81fc41f0889406e03c901aa07b01e481dc14902d540ae815902ca0730c0422350378916178a81ac6d50a8d40ce27182d7060940c620e8440a05f087c157502d8ab21512815c6d30d0940a634b8495204f1adc25c502585c210fa811c1490905408624884749e23104c78886aaa03f097c15e501d886e10d406e82e1203705b41d6819b07b2130280cc41f09013e061398f80a02f06bc0d48096a02b087c2a650138d121ab2808c1c7044d403e03380610731403603380652009402e37e86d887330f8c1cc50099ece401e35586fd0bb140162678546a007104c23b500184be0a947a84fff80ce0ef433f4ffd815e025a32dc3870cb60e2a7dfc0bd1f7d3fee30b867298bb029404c80a318b93fe610582d106863fde18c8f839f06014a7c3c18b017a3e1a016c02d0146082c1a480529bab375c19e8dd49feb12947f9c42509013fc60c680d102a53fbe23d8e8a9fdb047c0824feb82fe0a3407c4fe9884a12742404fe7826e04120abc15302ae03642404fe58042033406783351fc713fc2d94fe18b3609f27efcf9f02c90b6e16d85b29e733ce40f44fdd878e0cc27edc41d087d3f6636786ab08e13f5e20984709e7b3b840ed465f81223cf20f3c1bd0cbe3ce40f34fd587a60cd27e9c0450326025a7e8c25904ed3f3e26281b69f9b3dac0364fcb8192047c0754fc9832a04127cac0b71f293f1e2ce827c9f8b0e340364fc38bde09f27e0c09508093efe26281b49d87065c7614fbd8aa215fa7ddc41d0cc90c5e16783169f7315b404b4fb781920432760c46d1d813b0e1338ec28c5b18b430c4fb58992101230dc0270132186a7d9c6a70d6a12e27d8c12b05293ebe01181da9f5b0f1c19746379d92076a0f5c63703d53b3676680169f570f1c2024fa98c1a192a7d3c2d306093e9601183069da73b4c0f4468d8cfe1a327d1c2670b013e8677081d89f2b04ac79f4f6d85a60cd2321c13b0c86084a79dc3d505a60cc275cc2cf06311c3e1e383348e17032408246538486194c109470981660e9403f470785a60c2230dc06b0c36084a37fc2d70b651bde13382be8deb02d40938f3e8de31af425c46ed817a1012371c41305ce10d22fcc2450bf10026020800888c7118c23246e180c23db236fc0bb1d711b6e0b98f948c2705cc309421184920842029c03b00a5013e01d804e80a300ec028413b80c604ea0f3c03f03cd01c60308070827b018c09e431980820c62035c06100d50dae033836a862f010418b431d80820c7218dc041063507ae01f81ea83d300fc0f440fb807a03ea07ec03d01f903e601e80f886d3019c1b4406d80c201b2037c06100dd084e032821286db019c1b64057808a015a367c6ff0de91b1637f86ce8d471bfc351467b8dfe19ea331c6ff0cc51afe37f86c48d0f1c2c34345f78dee17da316c6f70c5919fe3838f3a8be71c1c2f9466f8e0e19fa336c66f0cd91af635f86bc8d5f1afc35746a58d7e1a9234ec6bf0d391a2e35f868a8dab1bb436d46d18dda1b42344c6ed0d1119f6376867c8d8f1bb436345ab8e1e16aa369c70f0da91b2e38786ca8ccf)) (q (ReplayFast.packedGroup 6 0xd241018e3b0d06013a308c251022e028402480391c9e37647ff8fa884f738fc1a48e60834b45141b481a50c8a3f1c3088049008e364408b804301ba0cdc0478083008a192c097871f04f637562f7840684f70234041804920fa0fe41d2827b1ba93f1e8a28369022e0374022804302da04bc38f41a5896a45141b4811701420692036c09b00d93df67c187e2996b0c0c2714bbb8b9e1432309c28d0c252ece5d984f5177532ce2ad84f8995b156c15a90be993f16c4402c5af08d51d16303843486d30da41dfc3bf193d14f61468ca718210efe27b80490d010da60228805195a0d0c67183690a7a20143a28cad068632cc2458f831bc60efc26481151a9532ce0238da0995b01240238d910092011466a853d0092375c1b4853d100a1d140248cad022a132469c4cad848a20140ff80a306d206047be80491c46329e046808b057d0efe1df80390302113438d8005814607fc122867f1e921834002804e8e8b122c7c18047008a329c1a18de31b421d146714ca7866e023c0418405071a012402380450072375c66a8d911942028c0c08245073e0e947268c6f2186009c30a806c8e8b11340ff8744900b0da40248043183601145df844d008e2fbc29e8bfd09163e0c61682010e8914f602480430a7a20143ffc4f7193d14f604680831f8d13de1a083431cdd0da61b484f70a79079e0fd81e689ef17bc3ff8ca7009213dc6eb4ca78bde0d041a18e79098613dc6ed47ff808e1ffc1a08343194e39e4046808b008a131c2618d4119ba184c14682bf1c59329e6cf84c31b2d1ffe0248e030bda0a5a3fcc049008a335229ec53d193d1d1e33b8f5c8a7b0da4261914089ef0234041827c86d31d1c29e836906820d0c27b8c910ff113de02384f71b410da61b4853d0e821ffc0218ca70ff2147c6164ca7811e022c64984b1228113de3a087ff09ee13d42ea86f920e620021b4c7470086329c1b487c9982e0cec61643698a7a1d043ff87c90086329c6158747066e012400e82e1060a0da476b81c30bb50da61c68043073e3084023804317de30b41b484f30ff1329e29e87410ffe1d1c652c337011e020c024804706820d0c6488e6f0ff2102c2cb90ac99470d0c19e8e48994338f41a48e588e8f14f43a087ff009239643a3851f0ff130060248043100b1a0460d47cd8092011c6c846819ca60d2c72c41c3a2761bea0e0c1c3038216aa316c5d50b561be229ec4b50a7a01240218c1b0a7a1a0419b8741011e020c0238043184a30ac5f7862d080a0cec279838d182e0e7c61083691016420c40283030f9918b629e862c900b147c295880497e730045f94c9f8d02010c61246839ffe183229ec6810a7a1a0c64887469927173c8a14c91866e023c041833d1c9239bc73c8405071a0e7c1b48e688d07011c024850b066e0d0c3414747811e022c0248e570962173c5de4683811e020c0248e530b2e102a29ec53d22b21a04045808300921a0c8a4874722a234e23a3c0a106920cdc04780830092011c0228cd51b2238f47298115040610141c683a518de009c7e6804e8d071d0419b8343011e020c3408e6f0816011c6d0868309ea165c73e4683a2b6202a29ec681066e1d040478083008e1d1c19e8343195a324c6598c9f081610141cf8585071a329c1dc82d106d2165c65a825109ea1a0c405853d2106176c3e686fb06061b0c26d880486d30b441dc808f011613b425884af089211b41b4831c8e8f1a0419b808f010601240238ca11922328c20582030e8e165c65247478092328c0238c910aaa13c42858746a2b73ba42ed51598092380c1a18e14a2af0cf46fd5155890205528a9c6071dc9454609481b6a29f022c04181b699170454645514d8b9e44d28a5c5b70bc5451e1bc854a8d03451c1a586812293012472c51478d024516021804918353fde03c83ac8d030d0419f862d808630b21b4c68106d1038631680e0802b36946034007802a001c7fb4df7899a136a6d2c341068e37da31cc5cd228509c631c82708e8336943a04bbd811e022c024804509622ef425751438092011420e84668e43352408a80471b3e450c3904741808e367c0228ce12282023404591430e820a3415f8e30a287080c73c5141808630aa72fc0450092397623487629b4b023c0458049008a12c425785cd177b10942334bb7977a04445db4d939cba368c6c984ef1b4939768a08e5d09e2397a8a0c4f309ea39fa378c6f10bcd44fe2f186f18de21c5a600c1f9180144f60a481669a670a346994c89822a045c644513b8d2e10ea7f0c08d01063f8289cc22f04ed2f7e6aa820317bd0ace159828ea26f07ec61451358092011c2865133a20a409a0f4c5490a0d002600481e8a263035c0668166a25f06f412881e8a25b10fc076512b815a017a221ce83088544a67658330a24f0f5419851258746448e16a838288f711ec0ad51219e4a07ba341c36b0ace1ac4341511f8106447616a80248ccf0d84183465982c2418230fc0ad00b509be02084f500ce14fc0df8211042619642ff86670c3e09bc2b3511b82d205b4065815aa2331b5435651178df61b0c26d51158b721752387c35f0e1e0d8a889c44722231084183510f85d6443626784daa2170ba429584daa20f062484845a58922441c2d285a32213150479b85e2a20f124413f90f2a20b149c881c2eb208510ce2d2843309bd) (ReplayFast.packedGroup 6 0x392c1758886a2bb0fe432d503590f60e2c09c82d506ca08cc2749034a29f400c77e85d6a2931a9c8015035841a224c443888b111e400c7f0c4cf206a1ab243dcfe106ea0dc403c914922ba050c0a3914f22be456c03c823f10f63cd28aec16b02d2120c216916122b602ec79a81a701d9453e8a7914906e20dd40a3847f028601e48ae9161a2be08fa8aed15d0be1457e0e3913aa2bb456c12a8f35045a02ec05b81cf20fa03b42ee85cd0afb15f409a515b8036023411651518ef21d8c3a890d720dd453e1b8837522a2452403c816b02d2120c067914ea2b302440db514fa27603b40d3914ea2a30dd41b8914900f2051c0a1913b229f006c0e38f81047d452603c8217029205a424185b1211a0aaa33bc6770bb13f867f28fe0a28b071c2744fe19fc222028a1c69d0e063d7289dc22d011a009288bce8f212d43a617f84e89fc3120c216821b1fc1430e2ac82ba8c1716dc3058f54a17b40b42ac90af8daa1c542f24fbf899e3efc74250ad8dfa3d727e3c5c3056a3f1a84bc55b217d424e0c28096a10713cc39250738df63d723acc06d0eb1402e10d815100493ffe80591149d3b16dc74e4fe59fca22027fcc25504f93fbe37d85d48f5301b43d44fe5843605447f0c3750e6200927e6c1cb04ba08b27e3c1e10c3139565458a87143a29fc52983e71ca93f16130857e9f873a144fc4fbfa016151a137c24304dd3ed61dc8ff8834b144c0d24cb38b7e32ca7d6c52121d10c6e052831a99470f547f24ca1994632822d2c5590b492c7e2898b1e9f53096485e413b818e04ea370c0270dc1192e0c8864a9ed714448384f4784ca425a795c2b51e1d3bc60cb86f69daf062c7df46db807a1b6a23dc19108f5397e0c88fee99af335c03f422b870e0e1401182dd204608aa71fc227012a0e12003c4f5000d38ee0a484849bab052466cc4830b620aba66bc0870112089c011838499a70f5c130809699830f8c25c47df80ce1f7c74087ec994b16bc15446078c0e3a32649c1490e5132460e281ee98eb3a3c342468b8d161bba639c25703e931b60e281f298d70e0c2a84c5b8b2a427c2ed4c378146001a2bec10b1f6e04da004c3d104c215242be4007800e0022617c197095d30867068e1b0a7e36aa600c2ed214521ee05f80bb09951f6629387d890f3149c28d8531171921de43b85190a66246243bc91d0a3a2c8227bc4f71dad202e05b827c8fff0abc1178ede8d0330b427bc4f70d011fe63ec8b1b0a66245a3ecc5350a62256a3e6c5110a4e149459047c9963642bc58b404f804e013a3a2c4e121d6164223dc0d908f51ce6056807c8e5721dc43d82ed10f11ca620f84828e4f064483047258b6e3cac2f1471f85a63eb238cc2af058102660e58ef0809f0264849804e8d07036423f815a8c970f3c23e84ae8c8b0ddc2a5464181763f0c0db463581923fb22bdc193057d15e62bc80950af518ae10f82388c33156c2f287130cc61b1414785a709f514f6320813c834b16e426691170bad01b602281a500da14f41a18ce28a7b01140218bbe898b057c03e44ab8d6e13021dfc60b0bc50da623684aa862715ac28541e383b213a2038c4130e8901b60d287ff00e20da40368113034a010c06e8045062604bc1df84c303c50efe245844d1f061ca2189c4c900e1078e0d283431cf101c60d280710916113472f4071834a01c403681e30ffd0c46315860e83c71d0419b83430682023c0418047081636846488597101613d473e4071834a01c40f18ca500d9078e245844d1f061f62038c337011e020c1df8405071a0694036836902260d0c1a080dd008e00e42ed87030d7a328c6d0871f0c2239a464083b905a2078c260406d86d2030c0d280dd066e0114021861900e22f4c0978173098a0ecc189831107723094395872901f6308464986330e3e1c9c30b8c1705ce00d4392806d07422eba262c61900860da406e804500e204bc5e9804717de069429e871902e6010c0618337007213147a380a90136309431a8bae898b011c0218bef048a09445fe8c2f1fc21ffa038c1a50ffe0cdc047808306d2069430c84c5080a0e3402180c30c8a2ebc017864b0c66185c038464b8086011c5f7808d01163fac15f8c108c5718ac06f464580860cdc31ac6110f91131602184c51f0630ac2268729035a1ce230cc04306d2043c0888bd3077e13248a741e3805e0184061817300da026c30c86150c6a17dc33f81e301f118460478083074a3754202427b8302113407d41a5834a451402486111bae19140d28369228a192c0248337011e020c13d8fb50d01192e3fc80dd066e01243408c6f0e3e044c051808f0106012402380391b223934122864b0c1a183c30b8fc50d06395a38fc01d073e3a8482283048d0706048614645a28a0124650461180920cdc340808f010613242ce840a84f71a041d28ca0834b06940248d38834b30040d28173008a01240bb8cd7228a0da426180450092011c6608117014200a419b808f010610141c68cd90692080c669804f074a183c61b861700d906968a28369066e023c04181a5080a102c3e6827b071a045c0508029009200e42ce85970c220d24101804f0c1a183c30b806d18b631d46358245073e3ffc6364611822e00a46398dd900da3dac325427b811e020c19b840b080a0e941d08117014200a402480390b3a165c13d82510c22))) (q (q (ReplayFast.packedGroup 6 0x2d2a43dc41f06ea0dc4241887b22b63f9403c814702863c8c89d81c7042a073c11f80971d9e02dc05f90cd89ee27ea805c6d90d7e44327f2c41f1fca120a791d15b05fa3fdc1fb8097042a44ea77fc3e7098121ee1ba81490e62402a3dac06d0f6d0fee03687b4852321ec76c829100f20fec79190e1235e056c0b58169033603b40d6811b08d23bfc1b28a3d1476433451c51b18ba617c28d7c01f004208b48b9c09507154386048809322e5407605c805a9dff08341b28eff235e282c501901d142240b48df501d80f20d9436e901d0d5e024404a900322360e2c09c81ad004243828d7ceff0bda283a8d4c02101d946462f68a88a2e346c42ed4effa35208341b28eff23961b743578a11238e45bc5024f2387f627fc43d829107f63c8a8a1c56116e13c8e03c83651e46280c8a18a10a2bb44545424f238bde3c8c1068365140628448ae91a91e9d457680286dd22e228127a7c5eb14f53c8e03c836514c22a2c2f58eff15124574791809501263d3a8c7c01f02b50fee148887b07f5450e2db9142a3070bfc7fb517f87ee025a8bac01d2369453e2138024a287104c8de4f118826124487986ab0d521a6435b8545897610dc0cd80dd20f90fee10d8217041a0d9478891b70a8a0fec8a1914f148a292481685590daa1c548e189e6a29f01e41b28413203a151c2d0914f237e40b48cf8a230a6246ec2ea514f951a40b4548514394c6299c81685590daa1c548e189ea87f701e41b28a610ee6290c5438a8b1dfe2a2420991431fee3c8c1e283fb235d15168db91911db20d948bb85ed22fe460c8a7901d0a8a151c34084d31509453e2f691b700f20d943b38a6314ce296c8d9902d0ab23fdc36b83d922ea1b9c13685929e23085c10683651e22453c8c791c923961b5c80e86e7147e29145248a470a4a47128e5c547099e29f48168a78a39329745328a6314ce149481691c50da61b928c7c3650bda45fc8e3901d0a8e133c534918f14f14076209807906ca1b6436e86990d5e400c09c816b01ba10e41708ff7078a0e2c00e80212039471e52e8a6314ce296c81686d70dce47142949174a38b156487b858f05c20f647fb51c38b860ad42f2514f80f20d9453b8a6114862a1c54591c3151216dc2928f230272453a8e1d1911db20d942f691772305419615385b2a03b05ac0b480ed017a3f860d380969e2308341b28f111fc228fc51d8a49099e151c36a8715203a17bc51e501d89223cac4f34fe18bde17ac03c836520ca104c7f0901d203629a426785470dba1abc80181391e4705ac06e8f22a03b29f453984cf0a8e1b6436e869920393f8653d8a911fc229c2832c5eb06ca29745328a67099e16dc2a386d90dfa419446c4f1194c23c4452151c1835603b28dfc41300f22a3c2db91bd8bb246ee37d86970d5210dc80180dd027205aa8dcc5a10ba9450e17082ff143a14c48a18434a36f01e42f784e305f246cc8dac08f07153bfe5308eff148546ce17c838b004a0224049814502d605a407181b6a3631bec3818697203b1af480e501b882645bc35586a90d321adc80e4f1186ca17bc77fca8b14da3bfc8b78f1105c21aa406e86b7203546be0a0809685230a4444051ad8b9e1182316c4d30b7218b28d5c69d0d9146a68ce822d012a0e2c8d3c2d509c546760e384e4a2e708b4011838a852321ec1068365052245cc8ce8886a2ff28ec8bf8a42a33b467444a51a58b6e468e803916ea33b224c44c902d0db21a6444584132339468628c90ada30242b4389519f85fe138a8cec43523370b842715199831a03440aa5197856a27ca775ceeb1439465605e840aa2e745cc148820d06ca224c44a8899205a156436a86d70e2a1b9c44b85b70bca0b0c44791938a4a16428c8c3d10afd45fe8bf8a48a31f29742d28a7c9fc33f848b7518d8df6176a8b9c29110f645ca8c5c2b102720aaa8b9c5ed06ca45cc4494f119e2245ba8c4c6d7230f1b9c2c7518587ce163a8c1ca6d150e2a2c5218a6114fe12448b78f5b230316fc2ad85e2a2ff29142d28a3ca2fb3dac2c881f909f545ee2e68460a2f302fc13e5173911a45cc44c51778b96141a8bac8e30b4a23628b9c88b0b4a225259bc491092a2cda340c5590ac22a02148c87b0d020a428b8c6af22df104c879516d886a113c19c84b8a2d700941449035885216ca340c3d106de0fbc04785ef0b3e0d9481a8680a2bf3a3c7aa5035845e17ac27290350562223444c888b112e223c8af8868a06b221c14482ab027240d277fca6114da2a2c20990f31dfe10d2340c21b004913de27b868096ab12645aa5167a0861bea81ac8991116225c4478869200616dc8b3429190f60a441c582d5046216741d6429190f60e2c16a84e30436076c1b2887b1db20e2c00e82dd206a17ac11f821700ee025c2f78290a2d33a3c7954efd88263a1477e90f2852308fc03b82910336441c0c382ab0b5e11ac446888b219a2222148c29103320ac4150820d22d216cc2da888f099e151c36c889710d21bf4832516994c229b44708a7715122a2c8afc4910a5a1d1a148c0f303260aac1408899112e21fc15a8290a06b21ec1c582d5206a08c4117915d09d217ac16a83ad07ea457a8b3cefd20c945964708a7f13e63eb4544503590f60e2c16a821b206a08fc8b1c4e303b5458635386b4a2bf222c4468897111e226444184910a56) (ReplayFast.packedGroup 6 0x8c1c583d10126025476c83ad23fa483c2d6920b1309483e22281610d7d47d68fa8982a41b474c04c850a942b133c50a8513209d482e28780991ffd47f61b28f370562111c0b08ef6a3eb008c1c583ef050e0c0c8b983ad23bf0abc0b08446a2bf0a4421c917523920a4421c917523be3a0c8dd91f509aa457c21f51f5911e45d474191c6a3bf0a4421c9175239221ca76ec2af1dba0aaa1b7d1750606078c8b9836f071547761ef84b8a2e7078c8b99144a3a70a1c7ff51a389322d4a8afc2d507460e2c11e809501263b548af518b8606406c0f183ad0716022403d4fe58a5a21c27dfc41f087e3e3e16a8306887310e47c78291192621cc148841f1926120c332837106ea053c8f98fe50eb2474a7c7c4390522324c43991f309ca075c8ef487b8b9e16ca21cc4390522324c439443988720a446498896887310e4148841f0906053c649887b06e21cc444788991f02133c2db823903a63e3c4344f1b878a27661e8859e88730a4464988970522324c44c841f0906479c0a78365111e133c21c887f11223c6c8fe91dd055216bc14389d922e13c6e1b2820d1f7d3a6e8c58f1a85233a6c1488a429e6f158450a8f37217d0a462f58290a28b4514113510f8b5e143280dcea109c53ffe15f82a886df0254049836f004a0afc14482a89dfb429c88642918bde0a4221cca150a263ffa148c4391d3628ec51e8ed906ca29242488291221e406c0f1838b07de3bf2887ced906ca0e1c1e28efd87a238fc8718a4085233a6c51e8a49148e16dc51f84cf221e25ec74d8efd052201e411e88d503a63e3a887c4391d3628ec5248491070e02540498a4913ce0afc15a82971be1438e50a8f3723451b26175910f21c61b228e6c2dd08c146de8e685d4a2e307bc2874e9b8bd617bc21c8e9b06ca2a2c5308a89234a29b274dc5eb0bde10e474d91711db2078c1c583d107120fbc71f898d06ca25fc4c0916f092246943578a830e2e468e2b085bf0bc545c674d843922ea406c1c48023004247d280dcefd087246dc148807903ae08f2788c2ed20853a6e74d843906ca26344bf8981234a262a4a1c52d12853a6e8b8843906ca3a6c77e901b14ca3c44538501b8b6e10e41b28efd052201e411e81d32416406c53491a311b5482e52e88d92347133c7c74e9b86ca3a6c53d8a352416299274dce9b14d228ac9058a5a9d3716dc90684cf234628a41768e9b0a5a2362906c5b723462972905c413241545c621c8365113229f45338a9114e6104c9058a3700f2239c2969170a4170bb421a869b0d8e1a2436a8c01073640140e98069041a08f2904c6a722dd480e2e685b2a2db0a04157515f82aa0afc1564f45892a178a27cc3150a3e176438086d109f1329626685b91e8927662aa85411e6e470a352c6bd0d4a1a742e08411092a45b221ccca5087227644398f4fa3e60dc40a48dd5090616c476f82ab09d2097c1d1822702d2470400d910693b317bc8af8ca51e9e17ac4ec4f4fa2be32941b28f4f10e605248528dd50bd6120c10685b1200a0aac36a82b10e2a29c452b8f551521457e65285ef131a21cc4b992031302429415a86f922be25f2903c0b10b3d470603a8169238205aa902c5cf06521182901ce8512e54806295910ea3ff109423050ff873643fc26f4439994a10e46ea8872a3f70b742d94e3f89ca335e2858f2d0b3d285626985610a8108ae1158149012a024c35fc2bf1ded10e621c8ca51c7e47ec66b820d23ce0d945128a43110e28fc115814902d2133c802837b078a17ac0b586d90616291c07681270d7e442c1ad8a148873329471f91fb19ae08341b28987130625e443982ed200a05240b586d90906037434c840f087138fe00f80211c7d47ee8fd81e380460b540f151fb870a467476551e1808a11aa652c5eb194947768fe82bea22b144c88a4ca5a3f647748f085ef111920164028461057e32928fdd1dd23c2224c8ee91e123ce47ea8fec08704e641e28fdc897113216dc2ec86f91d1e21fc15a91c31eaa15542b0888923da22428fcc0b300f93a6e26d8e9b1eb941ce8219072a3ef43b427151df89c60b548ef51f589c643b487e51f3885a05442414433886610d28f8c3c5070947be1768ee4a3db173c2835197a32e2a2a8f5ca7723d314b447051e785b20f341c251e58b620aaa8f1c8df11ce23842b090bea3c305242418cd9085a0b7410d91df9d960e128eec2911baa3bf28edd1a700493bf62f78efd110d20168ed818f0326201415751db85520ab42d7818d08d542260c2818905593bf684485eb06ca223444c889711163bf443f51d983b608e2316c4130c59475e15791d58552063c0aa51d39f0200940eb8238a3a30e842ce823aa1130a441ba837119b2053c0a887311f0242240128239047607241d082a904ce167a844cf812112025a8e7d1cb1fed473637d86a91d01472e1e2840aa36b14dc28f895490f721ec76c91cd08420e2c04483c5239646d28e6c87b1db2199421f839f05aa0e2c04491b580b646d28e5c2fd06b146ee43d9175043646ec8e4ce83087e110416a80e70049471e181843ea38b126423851bf8a4a14ac50f51bb843621ec8ba8e83237546f61c583c5075946ee10d887b22ea3b64332843f08820e7c16a838b004a0224072805f236b13dc44151b381260afa89dc4410196009416a843ea1c300841c54f23892a)) (q (ReplayFast.packedGroup 6 0x41641554f1d8b6210b478e46cb8d961b92461c26d118546ee0e2850ca1031b9c37286d71d1e178c2f485a1210110be31c9209085e0524113d2492376089c2d8848703c649661e78384844f0abc155825f044d495e1738ee4a493138c92482f50b620a1c1448ecb070a121a8ddc14923761212904c97f085e18e44c0898712f626348cd865712f21a541b39208a43b263490e8978a04f173c8135255a3da494e13281eea4a30ca41b05241865247b28b6c20d22d9409e194850c8d37104c17383df0d36195c1b386972482409a923c413248d1a6e17383df0d35491e17383df06ce1a6e21a83950d121a6a91ec5bd1e42195a774cee90bb145160b3816b015e01fa113d145044e48ee0118304a34b0d9c8d250d588264352894d1290a3e14844884a5f9c12385c1de8a5ea45f138c27282f91dc248ba894cb110a6e24ca287c5cf095e114c1eb850e994f0a1c15446198b861862217c4e305f210bc89484e51dbe16c42d782f9194d478e8528425094e45942d79059055d45962d98bbd245544a615582ad050e48ea653c5b3194e48aa78ec0ed247110be2f8814902823c7414b842e9e3b192c257809507920f5c27283a91ec6167a217c42f0be2138c17c925102820bfc31c829123c63c7489485af05520afc37b82b104c6459290bca211506148c47251e38be218e4148842f09c60be492881410b5a16c427282a905623e0c91781c523c60ea42cb850922c9478e2f88075074a3f4437b859ea2cb4594610898b0eb6176437c8e8f23c647862908984a2530514867912923c248ba217c42f0c723d3c0a48ef7096245441b88487085a023c17c80250b62491a8a8c3c906e20e9a7a7cf4f1c751d7e1e784b0885f485c06e84a90c7217c414884e30ebe48f4217475fa2a21d7a90bc4e305fe1d6427182ff05f2485c2175251a33a48ea927ce6f1a9612dc73c524da4560aa291dd23b245d10be31c84e305fe0be4915922f003e10bc07685b324721744272919d0282071415491d30dee0254925c32f0a1548f617f82f9242e48bc14b82f9050e4674272923d055e492c8428134a42f48ac2728edf210a0a5c90b524b9dbe058475383a8a47b069c38681ab02ba0ea491882af07de424290bc1332452016a8a6c0bd1e3d3f0e6658d811816371464d8def0027093c14681130146004a731cccb1b02302c6e28d290c2637ba52fce131c2e332c7018d811b8a36a4704818104dd1d6e2db85bd0b722b6a31cc4e30eb60bec52f841d0c721734867922e94bf138c18183010eb617ac2018a5f095248f4731923f142639b23adc4e30eb6297e20f8c930292121c1e7922094270f8c1f38a128eb7138c18082fb06061d6c20e8f051e3a260452f89769e3b13948a685cf1d9248ba52fc97907be297c5448a9114ca2a0c248921694bf492c25c86b90dfa3f0c78e8a5ea4972634248897ea4832a2c2488a608eb7138c17d8303071212a44c09241247e48ac73387670ee60d9c3ad4f0b81d23c2c03f816aa483138c18083031302490409c92499dba491e8ce82aea48348fc4bc897707be491c5258a5306ce4902923c97f248b3d9c2468fb2a48716f42dd89e8a48312e48b08474a3a314c428d8a829cc748fc9208e630b963b648e84e639466298c5438a1f06ce398a91fd23f14ce123452c524194aa28cc5318a87151e2a042469216a47f12542488a4aa47b296c5268a2b14da29cc537920d86ce483291dc08d044d48e691282ab246f06240b35235a46a14c429988d0a46b238c29b8a1ea46714cc2908a80a2bb3d748ae5231a4560aaa917d22b004a051476e522d9a6238b425b8e30a4570a1c1448024a45306ac0b680ad025d489e1638de0a44b059c0b580af036d46f68de83aaa44702cc20552218606487e16a8384a43b0d9c2d2521b8a62176a90cc48d1f663a0289fc5c1227d398e1ef8e62a42f0d9c871468b8d16163a90ac4992295484e8508f5ca4231434284920f87aa0cba77bc091032e3bda906c419093209fc238520b8602138a8f5cec903b1477e09c8476a3a345dc28683d104ca15fa8e2c419238947262e58dd506e202647e28508a37737547a7822aa317433c01251758d561a8c77a4e7f85aa0e226dfc41d22f50dbe2f7836e990b17ac544436f86de482c1c4802322ea10e414891c911250dbe905843905220dbc5308a6d130e46ec545849111260a4421c898723a2482c2f58a8922ea01e48778ff7047a166413a82fd239247ac02d81bb038a32146d18dbf186239fc128861aa03703a4223436fa416406c148830308720dbc8b9cff711250dbe181901b075a462c8b9836f050e477a905c2911926224c21cc5eb08713c8e2488f22942b0ad47aa44398bde10e4905838905aa008c1c383d1012a285476c836514ca29c4548849121c62a0c271917114f627dc2d785cf14ae3a0435686af0daa1c5c802907f1e1d482e50a843914ca29c414891751db20d945488491241646ec44b807921de08f42cc91c9038a438c2858a82a41728544c551fd95960ad45bd51f589223caa5acc49909222d628afca7d1e6e29d252fc5b714d6297c423849103423d6250ac291087228541c48fff85aa0b7421f4a158872457c0118287071602540498a1504363ffa50ac43922be008c1c583d107de024c04a82911db20d9443991f5131a47f41708a15241a26128fec287131a) (ReplayFast.packedGroup 6 0x23401281470906127426391c98ba244c42d9516583c2278266cc21f0a9a45940a48cd91de20ab28b2d165043e15342a883d12383469c1c1518794660f7c50f5185856a09aa8b6ca8d04da23928b2c21f0aa2153403c90ef06ee08f412d859903ae09f404180bb004a05140b44477883211da8afc2af0552050437b50e5858e34a2861c07304752cfe2ac8eee92a700242f7898712a62cfc4c450af85860aea851c525056a0aea7add05b1eb542762e785089f93119c7e48460a1033cfc1b04439a4ce10e2803c4cf22153d6e17e83f30cca111c21083ad074e058c76284ca9def083477b4f098292121a74cc5ad087d26664cc8e989def0d942a34ef5810e021415f4ef385a60cca76eca8d0a4e288274dc4cf0a81327628a8b96961b12645864b4f882610445a74c0181ee332a59fc525131a430c1619212961b1064779467785da19da562c6c3230d00166e68cd11822362c64e803d0302044c00249538d7e262a3a5c5c10b862b12379c61700dd1afe2f680088d23170424c8419213a178a259c089096519de1758b0c85df104c20c8b3e82370ad42a14009a4ea00244c040179d1e47d2004c0171802002408d897f131a25cc15a8491091d046e33b811a802f3004348801705de25fa00bc0170d2300242d892848cef3c1414482870b62324c0a48487094e1afc0468087004a06dc1ba807f02d1193e17e864e8c5f05241554009801226022fbc52d12a5124e17b844485cb16dc2ec86fb0df21aa47478e9b08e500260048c0105ca124c7828833034226342db84911eb1124e0048c01131a16dc248897b091e0ac41558139200d123e2db867685cb002460082ef05c910de09c900885df25f44b9848d08323a1480486f90e0604e434f86bd1dea12ec784883285cb00242368017980226344bd8edd002d0026004897f050b052417290a480130a144bf80090292416477b8485052217c2142c28512fd0b962539058850b107c942422780d20e6a08dc1490b6216bc14492852046121c25386bf011a021c113916523ce046c8a2426b892243547ad8f0e802f25fc4c3874d0e9625cc20984cf0b7a3a1437d87030e0a1b0c34b86f30d7a19b49008657086e0a0c14282ed05ca0bbc2fb80170d2218bc06f81a1059612ec2608493091e02ac1f4826b0c413006004898a8cdf0bb460091ab0cad18563378614a00f401c855500b8a5a23aa802d00b0d313a56289852d129d2c2e24692451d2a1aaa4ccd22f21451a6e17682eb1615191e87286e489370204323849a8a87170420c8499213a179a113c1b70d3500264c09269044e002490e8986844f089c4c19269130e263400484910e8226642678559200a104c84090af0d521b5c86a85430272083415789730502170c37950af8dce1c442c882c30bd140162ac897b1f763f6c8028976801300244bf4f1d84da3c72840c529116d401617b900524564202802c52723093c76294859093333c7409c85eb001226344c489c112fe25f42e08f670d5e1c5c79585e30ab226627afc491092a2d3a78ed27500123c744c649c18922270278ed23f0bd63c744c34f378b82170c4f44f1d899e25fc4b9898912fa170c795855908321c4436b86f322da1a6242ac491092a215276ec2b512e539568578699899e150a115cf5f06b500260a48009045617348528425094e129424385b323ce0e1414482d50d7e45147ed808701da046e03f81690236119a004c14925063c740a482272502107c215830900123bdc8a884b08013052494085b11dba107c21691c105560ac4157820d0036103c78e8227090a0d9414891c906e20024205910702ce39548af8149090a03741b290050db21a6421b8f369cab3b1c72a4f1d82923c7411585cd214a1094252848723ce0e14233802105aa4514896811d02360d6c82681688457052494285b1055e08ac77b9058845705241158484a50b052481184871dee1d7a78ec1491e3a4a0e2e690a5084a129c5de848720b245961ba922a9e3b3c742f5917f02924a042d685b1055e0aac82c809904be0ac404981a71dee15fc0b384850a1203741b28f37131a41a44be4f379492290c79b8a409e3b052478e848720464a041ba85cd22c93c7620f8f1ca5030524243902306e23bdc258527f85d6195a899c3e7226519ae2c8866b059549f68829186a4f706ac060527989a6171c2ab927783c213ea8bfc2fd20350fb61f6917ea23344642a046ab8d5642aa93ac227130518260a48608a4e7052491c5175883212348ba8f66a45f1a9c3604f4f87c20e5234dc0ed02cd18e613291208637113418d442f811212c2113c69b029218e421782271e9e122c3a0922e844f1a6c0a48639044d3a4e74985d88cd7181433550098b76402274ac2e11d2949c6049840498b714cc1368c5a8ddf1bbc25c526f809a3092936c0bd036e49ae0498408a413109c19082de8d37261c4bf869b13013ece7d984708d371a6c8cf9209243a49a62f58988a4cf0f3c1c3469b8d364822932c3c5070d484e2ac92128d37260431c897b0d36138c170897f082610d434a86a7131a124486a8741027248ba34dc9790c721a6a814d0291dc91a6e4c0897f12f61a6c4bb526385ce0f7c930cf0d0cad1aae35586990cad497e24a91808ddf1af43774f1d82923c72460c26d1181497620c848d1de9496e2ac91c2a4933cac5585059855e)))) (q (q (q (ReplayFast.packedGroup 6 0x36ac199826f1e060a7c5518045008e0234047858314bd304e6e88c1303fe363201dcc0d1c0a371c70c8e111b0600ec1a081ff0562247415d891e9af338346bc820b17e13836100820317fd36ae55184410116023c7c181611f2d34b613281f0807730347068dab1b8e37cc6c1803b0146019c1dd8243030634b20bec4e5046a17bc11981d700e601e4819817c9d0f16dc7494ccda47e2862137c4a9090e050c25883d70792167a0bec30505a63b8c63a8405012a024c1d783cb079207c4240815b052e33d46d48e091b8a380c6c08e131c2e05f41374c75860a0b4c30f90cc96a30f5c7cb80910b050efe2db83be966f107c243816120892b968b69224945f0f7c2604857892a2d42400cb3710ad1fce14f885a8c9312a42588143034e059a1b5c261056f4674116400b86d615b42b582110a92087410c8cd90a762b9427290b5046617ac005401190021fcc24687e48017138c3aa90ed199a0a7c74384e303e228bc63a875521da333414f8585072e3ed4256806f1c1e31946e28e091b020ae40058011013e0ec41228def056e19227dacccd053e31946e28e091b02380c605809d09e6009c7da4c7583e231d48768ccd053e239c1cb8e879d4e01bc70482d106a6380a696c1ff0c913336640809700aa100493d4a2f945e138a640c13f01c6069c0b24a2f9c2a28bc14f804300aa04ac0dc90ed012e04fc0b24a2f9c2a0a7c19b810f145d2b961b585eb15c92bde57b85e291e323bc24888f096ef34b46068ccd1be6371c3098d8295cb084410e8ae515f7138c17d875915473a0c551802495cb0dac2f7856d0ad608442a4821d0432336429d84e309ca08cc0f8830505a60b3485a8ee305c2161457d8b4115ca101404280bd203e0a5c42d4ae596ee01bc14f8b39025613dc5724b778b6e070c037cc651b8a3824707809d07220ec403741c3853e070c06e8b3896832d044b88b270a462e6a5a0d1290d3a195c4a5852116ed1a7634e870314463a1c4734b3982da05ac0d3815a95f736846408de31cb239a401f824500c202741dc806f072239bc7538405185a021405e81ff203e352c32481751c65070e2ec81c322512bde8e18a9d09222a6a355cafb15ee12443554199834e0662038c5db14ce01c45244acb80f20ea255ecc0b009e319254cc2b5153121764208499107d216e6f790e51b890dae1b584e490af2ce424c8b4090ab215442d849910ad216642e848d10b12ade14586fe9547039c220473f856a2a8a345cacb156e2af4556926315a50dae1b5821104661a2c7f085cb0e7d41d606680cf0b653f8610882190b021a2c1b582331fc2032c07185ed239205a27f0c21106d608cc7f09074a3a3034c2d9507584223364345836b046605ac06b90750b651d2e2db874a8d171a2c66c921ca393022404981b68d170dac70a821117ee08cc2ee829501c61a2c7f0c0d902d51a2e14a80e30d1616ca5fbc2971c291cfe5fb873e8357016c0d5805c97ef0364067816a90ef062c258473f8b660334345c0d702d518560d58fe086d7084466c90b5043a21dc1b580250086011c0459135203e172c14b868b0e7e0e5e1cb8d6f04062fda1b5ccd9042208642a490b5046621dc2ba84e30a76007417a82f905ae0dac30a8501224145b60c581668c2b0be417a82d3059a14342e582970c2a446e7018d811b8a31947048e0f067e08041c8890e8c2b38347028dc718ce38441dc809d072201ba1b5d11b0806130c240406f86d61854037511b8806101c042924490ef08441198cd90a92087410c858103e20f2c1eb8ecb07aa138c17a82f905ae0bec24088769f8f13dc517cc2d0dc2320243bc28b0b66022402d809302b628bc7e3810f20ea0a5c8e4911b22da474443b51c99c0a30347088c6706821b8288dca91150a27e47d688e69f8f024c04480ed036e0592517c15b223605ac0d680ec842333642a883d109c6139416a81d7042215ac2b785eb145e0e0c2cc823b0eaa01cc0128097028e10b424184a70316472263ac8170e9214844064a2f8b3243ba345c0451be6360c666828d0f0112f60f08ee6842313940eb84e30aa20b5410883d124d231d42f884bd0b9615dc89a85b3004a033489880d702d6120c0c58ffc897b08442a884e309ca075c93485f105aa31d41bc83d106ca155466c85811d5e0234048823b004a01a40a38483091612c42e685b32262066c502868b1f8e283493a84bd07c6234c28e8a2ea4eb1adc35a86871d1e0e648e189e49f8f2a14473851d151d1a2e93a8a0d0d1627944698fc7145d49d651b868b151d49a616a83d107064494877825b04fa020c05d802520fa032c0b451f581a6119a345c3e30d160e628b6ca6314de287c5228a330922498a108c55119b217bc8b691f50421491680b809700e6446a917c42d090547d603c90ef06f2096c13e8085035e446a8b6c23d047201cc12d827c8423336415c85ef0bda15441e8853b03ae0a5c27182d5070631d48fa82110aee07bc8b6921d941a283c29988cea2db360c6d58df31b8e06fc12782351016319c30d8c0c98eb0f442d6842d004a023489a8580842309a411d80690aa20f4466c85ed03ae138c16a838305c217bc1b285550a7647d4276857703de08421cbc20104162f9a108c29722da084450685330b1a233446988e7072e31d48e142119b0636ac506826d042147d62f783d10b02) (ReplayFast.packedGroup 6 0x1674910878315951ed601d807119b217bc11e823f03ee09d42ce805b1596358c3c1c2910c962bda32ac4e300e200ec27281d719b2043c17c836b0476085c0fb8297243a47f402187b500da1e0c8b6436b8bde08bc2ce8acb05223b1432591e30559070e08780710076489c27281d7003a17bc005826f04763ad42ce922109c640cc1708ee3060a43f41698fc709ee288c2db8f170df23a3c0e184810916178c4ea890684df42d41168087012a098432a400ba066084487e90b5001609bc240401d8bde00ec0389227003a13940eb810f06d608ec917c29724410dae85a822d06d6021c04a8655880a167a00ec4e50a76084410c84e321fa42d4182800b0a9619547fa801d059a165c0a18615012e05b4060812b00dd44c621280250c2a051c07181012262036a913c10f00e200ec66c84e5052e488411d8dc503ee360470a8201157a016c4e680b90b3d488675a90d11c2a302c55e82031b01013e0ff804ea43b400415f818902d145b68b68df2a40f0ad44f051fd804a0514918518f8202036a8b6cc611afa300c101804e9ac7302c6b18abd03f636028afc23d047e09cc116400b8016152a89ac2f909c544a60c49058a24f1274831490980b604ba038c5ef00e1241e4838908a1cb03a482250cd86060eb2038c0711319078e2b5854c80e33e0c4c58071196a13947b981e30a9a15541df8e87091637547e150358b9e40d284ec1891e6206da038c0711315407e8c782249fcf12bc3258fe1832e0aaa4ecc3ef13b13f0e15a898e80e301c47c14f6f8caa121463ac3c909612bde0b48f6f02d501c663a8f0b09ca138c87e8b7705c20e7c1bc8f730b3e15542b58fc305620aa457b8b4100e12bde78b85b70df23a3c57b4fc39d0e26327dac12b053d31d663a8f83801225d27abc50b213a3b1a78dc59d075135e60a3922e991f42749254bb9812a2ee2645c25504b6153263ac59909ca3dcc2a64c0789ca15ac85a854c97a702149384aa59e2e44a437d86f90d2e3a3c32b91c3154a14dc4774783856a1e0a0f1cf7303c52ee6044827696ef07240ec4b51831a03440824b49803e076259bc6a720412b862db8f5695a70e2416a84e892d325a46478c8b1771078e2a685510ada078c1c1496992d22efc08b8cba92d304440898bd2926b097c116417d926a05f44b44a5f85ba0e0a4efce83087d1a2e8fe82b515a6124434549bb981637140ff8d8089670214259497184c607c24a5c75f090d2526133858292570f4c198491f816227342cf491b856a178454d90ab152d24561ba83a692270e042a549119a92489c718490f8676306a47bcfdd224e167a01dc03b09c522e66f78e130bc2385a3f9c42d028e1fcc402d259090d1fce2408483070a051c76547258b5e16c4230469d812e18b625386118286120a16bca2316f628dc5a48b89248e2e820bec949123a491c495403b82fa17bc01d830305f60b5c27f861100121c2403f856b240d184627285ef00e6075c119823522be2d4227fc5af226a48aa16bc03b05f60c0c0be85ef05ae002403f8083010a022491584ff07063c2a27fc14920b10b5e0be8cd900e600ec17d83030bde13940eb8233046a13fc2cf82d7080913fe8af828915c248aa16bc08f154500ee0be85ef209600ec27282d7046600241cbc56b0a950b5e272904b0bde1544004807900e6075c11a830516a20b4c2b9915f03de443a01dc17d0bde00ec004904b1e1500ee0be8079060a0b5c82585ef00e6139411a8233052e0b4c0118ee3007610142cb8333012a024c0f88805021a297a01dc17d00f20c142f784e5046a08cc14b802319b216142cf85551a5a457c18282d720963c24169861f050213dc01d839712222454489891f123a246c8d2890e807730347088d831c0a371c01d81ff0682122c27f891d0e8e1c9415a88f50ac223da27fc97112ca24dc4a5862d12d505f62f7817d16ee1c2427f830305f601fc0418085011202bc0588f311546167c00f856b24422cdc3f944ff96ee1c240be84e503b2008c18280750c2209dc27f461189ca071401180950ae638fc84e832e89ff076401181c50e120b8430f859f0aaa13fc20785ad0a1a484422984250d3a22e446486111af239e245cc5b70bb226ec1df469d93be26fc34e843489ff1c242cf855503b207140e48f752096187c2c285b310f613fc13788b896ef05f4272861f00f201cc0eb823516a215c42028b7705f62a8c02490cc96ef05f4272823500e601e40eb8b510ae2101463a4b518b3e101404a83c703de142a570cecb011a160a4eac52115c123a615a88e89177195c4a5417d82fa1c2445d80b100fe09dc17c80950662187c4ea49a1867e0d2c60348bb82fa1c242cf8b5120960e8c1e8912509ca107c03f8087010a0af405781d9003e0714764861f13420a5c2e88f05020a2ddc1cb88bb0a3e231a5a8c17d0e1217bc2cf85550c3e161478589cd00fe0be489382b9052e13940ec8f7318da2d4445cc29700760e5c45c4b51803e2d440af816103223f9c5bb83971f853c2e2a88e939ee61392706c495077d275627b89768fe7056c78587f293771bec34b899d092210d44dd49cd810e02242c1461193aa12444e6417d89ca08cc11a817d2096084478d9220842308442a64333879210120bec4e50466154411a81d702fa0bec19984231d063b2c04686111b57160c2cf43338bde)) (q (ReplayFast.packedGroup 6 0x13c470244fd848a30da24bc5c30c063c3a225c221042e0022146c185017a3d2a0f5c18502a5079e0b0815483830cd401181f281f3097404b408f8a923f12041cd211a36113465b406d87ce49f201cc1e109f900666c0828d1bdd00460d084ba800b0064047808b09621dac0248047008a004400285b71e2e1be47478763092a3d548a08e571b3e33846578911049e112c42b80c302fe044c07c81c103d500160088019011e022c258876b00721f8c3a084970bd61c6c046808b0106011c022804304fa0afc3c4800480731dac0248047008a010c01c84950b821d048a08e571b3e3384657871d0052112c08980c30e5a04bc0cd806d0fa241143f884bb0d6e1ad43548e8f03823a047b38f5505a23b347b4406d8896170424a84bb0d6e1ad434b8e8f03823b947aa82cf1d9a3faa008c019011a020c024804500861f940f3812f0336004440b87410bd609f43a4881304da33142268dd6802301b43db87e50ed601240218e8d0df61c0c34b86bd09760044822873d0fa5079e0458083008a010c39781b712d1006600c877c814305248f2401981ba023c04584b10ed6011c022801900361c84076810f0ec612548a087411b3e3384709812900da352405087231222093c30981e71bc235ac0ec82350dc231fa391c495091e41a43e847218ec61c84008808f011612c48a085c10e821dac022877919c21cc40748723022a3d62390c08f011612c420f84830eaa4504398804519c23c0c0ae87208eab1dac24a87628e6b1cd43aa87410ef11d661db81a30d191d5639a876b011a022c024804709161d547be85cb0b9a0afc3ac87dd0fca0ad47118d8b09e638ca3aac7550e6a1dac22487aa8eab1dac24a85cb0eaa1e523b3ce0309e636023aac495101a011c02287ad0f691cf677287d709811cd639a877d09161dac0248045092a397239ac76b011e022c39a8449096216bc2d6877d0e62123c158875520460aac21b87668837030c20d84508e6b022c3b185b50bb21be474785af011e0124022873d0e6a11a425782850f011cf6047808b00920114795873d0f4a11a414284ae8f130ad43c44911808e01146cf828d19c1243e2a48384920f1044227485789ea420a3ebc2e107b20d6a008c76b0022125424887d68f6b330c3a447ad8092011c24a844d101a1d240f08d908f57205c24a87e28eb31e2424a87948d57427c2eb468b8d32074c10682388cab454c78b4641899a1c4438987150d861b14302917c8c37166411f450180f20eaa1fdcc9b1816044c665436b89223c3a16bc091012615fa166cca1182e243c61642bd88ce24ac23242918b5a16bc06d426fa456009407181450852463a124c0ad00fd070e17d84e280e314042d9406f832e0af2027c481090e3fd40c88096801701c427281d715f6002a01dc41f0846056a00ec1d709c9002e038803b0016138c27281d7009e0be40e1801d047601bc2cf83ef073e323c1cb8fcc80df15ac2b9822c803b070c00584e3009e0be42728071007609cc6038f1b003a06ac03780930c810076272827303ae00740248ec7065a44c476c41c38016138c02782f900e213940eb803b0bde33640e1823b042e13fc12483a907de165c0f78c8e8493138c148839f0c96167c77882aa838701c466c804f0016138c17c84e50b3a00741b58ec71595013e00590fd072e138c03884e5060a0b4c0eb803b009e17bc137801d0475013e27184e5060a0b4c87e81d7052e007411d821703de142c2cb911b1c2900762ce85991c7d002e038803b0016007402784e5035617bc0eb91c900de08ec0e1823b09c61d642cb839f0a9501be0eb8273045e19042ce82110116062c5658ff7223a0be46bc838a809f01c401d85ef09ca06ac027823b0eb20ff40db8141031205ac15580cd01d9013e139822f2112190200ec00b053e01c401d804f09ca075c0d585ef003a08ec03781c3845a021c8ac406f8076002c14f84e5035617bc8e4801d0dda14ec27190fd060a0b34037417d830a056a00ec07100ba00ec00e404f80160a7c038803b0bde3364272804f0476085c0be81ab82da05a406580ec82fb47243768daa809f017400ec22f21a2166487e8da91c1236046328c0b1c2e09240df853f0c35002e2f784e300e200ec0e183fb0016195427281d705c20be401280e302d604e40a38b090d56291a005c07100761eb411d823f038e013c2f7801d04de01c42f7800a809f01c401d87ad047607dc0e1810f0bde33640be87ab02920a9416b84a90f5e37846cf8c7f1222013c0d58c2a82fb01c401d87ad0476085c66c85ef047e071c0fb81c307f60a5c90e91fd084e05f40a48f0906f618540b4417d85ae29c4345817d1b8235f41008df28f5f2d6442b8b6e8f5b138c0e1810f00763ad418282d30b3a485c7e347a9831205923c1c29702651d66565859f13b215247c641c389c6070c32a84e500e2075c3ac803b0f5208ec116808700b6097c8ad81f7021e0b8417c802501c605ac14b8139028e45b43c18d8318ce371c0278c0c8f5300ec272810f245d1e0e3ad85d90df61aa45a0891b15491d6603881d70076084410c84e305f21d6401280e320fa18541f790f88cab043c038803b0bde336432a87b503ae1e0c11d81f70f5644d43d447ab82d605a457b805913762af23d4c13902920514254802506de1ea403687ab0f5e2c2c3d647838bde) (ReplayFast.packedGroup 6 0x118423381951fd9463e1708fda8b43168486fd0df0a993de67bc81dca2eb1bac2f4516185b60cba8a7c0232287139418446998ab21a62067c0cf229d128e25184cb078e11a289bc21f1ab233648eb51259f1a25241545083819605526d1c0cb030a05526b6c0af00f91de63bc81b31a51355e25d916108e1327642789f914e629648ba8a6697e3154411e83d122492e263d78b8897232e44288851b122d2e4648c852712a921e628a852312b11f263e48879172214ac28f8b8a972321e45f88b90894312843084bf189aa21e464e4be188b63fca5efced92106078a5e5c21f04792dce5ba914316e52f266b68bcb17922f8425b8bde97c3355c1018be097972f2c10481fd17e212dc5f64d6d9b46343c6b684b71ad1368e89b918f03f6345c25b8da2a31f2f5c25b8c30a26f44dc6cd41e9872e078c75681e8a31315ac80a4fb98ade3ee28bec2ed09b518f62db8a668233176c08c863d0e0545b601080eaa16f0f3c85b4b7987e60eb25b2c48d16c92dae5a6849516d52db65b68f5f16f134b6696854c98373dac1a38c1a88eb0d9c13f84748e3b1444266871ca2b729fc28c8a8696c3011c5b04813902634a28a9c41d238d0b968a98a730b5a16bc2e78a050ebe296c24c841905c945660a282af046605928a9c5cf1499450611191f6a2630b841b28500a2370b8432a475fa0463c245b7875ea23314ac27045f78bee2dfa882c197096142ee10f8550963f0de42a84853875602cc03d485184ce42ea0f3c0cb03cd1f3642882b510a51ea60c787a88f931f2458f87cd164943ae2bc858107a2154286dc3730a9543660978294a1a7021c0f74b61838a2d82868c53f0425429e1cf8406a13f095489c509984ba3cb411e4ef99e4a07c2168c2d11df13ae61d983391d7108b6155822c9d6314142d9417782ee3ac284bc339062d000e10182510005420e2a4850898cf1534633507387aa0cd2829c19302190c6616883189d630ed47584fef808602dc04b4f3980ca092c3104b618dfe00923ebc17f0be9014e05280528427093410990990acd001e055825103fe0d04003400f873e1f5a001c4f116c2000c0078f388c3b019c1d8861c9f87110478190609ed73dac60b83411c893dae19c833d18492a7e15a8a9e95430ad455049a39f86268a584c45308b23c92329c0ab0ca51cfe39f8b089b073a1456b4d5388323daa6a8c02309ca0c2a5b0c2510406187249fcb610a5a24fa699cb6f06dd34362b5850897bb2f746b28d8303f630325eecd0d040607f45ee4d0d9aa608245f34cbd98e609740f1486d855e063c154481990da20625f2cbcb179334341018bc897b732f46998d16979708240fe8bca953b0ad454e486d834221b25ecc0d702a526f64de8be51aa22f644de8be51aa22f6a549c2b515252f964de8207041207f45f24bd984022f627f5c3451ca53f8601183089f8f107443d4f8986a2138a7bfc3e309813df61808fda9ed70d9c88c84709ed307bc2844f358b5e141a6a8c203041608246a84ef99ea60c62771c6790c4d3b3621284889cbb008c010828a9b5708f411f915b1e6935ee1188259055e063c04b4d6f875a0ea4170836521ed35ae33282fd084246f26b1c0e920f9357e6ad821b2499356e012815124613566010821f051240542a882af07a205441c14d49843e18ac690c23d016201f267cc2ed22193386133854c99870f447d14cb7996e291a255d105095532de1768a34995f3dfc28440fd818603f2650c35f06c2216442fc3a500f9216605980ad06c1215642a885910bd171e2e3927698ff469c1c244dd84d21372633c2dd08f20e2a61bd0431fdd301e10d82ae97e70de471d4be385ce14ac8394b6f83223f825acc42514bd26f64de8bf317c526f64de81ff03f6357a4decd59040a35ea45ec8bd04da26f200dc01b24992d06248914a9617429c9004afb9dca104477c4af78832436240bc5bd21b517ee1eb881683ab17ec0ea4abd8196033c2414ab78a222a962ad85bf1ddd27660b8817702ea33e21e0cde909e635f2003c3c1000d189e0ba80a90c4d2756130822c92d3246c6b28dc703f2360a48dc91b040e07f46b7491b9ab608046a9491185d2136a457c50d0b01215e457885712b625b428889628d571aac2ca48af915e24444ac851912a92446289852512c122be290852d0a662e2a42bc857172214745c648578a2e14a45cb48298a5e2e4240bc2670afd204e60581151995203600f80ea81f7031c07d47f1a0ea03aa3f2cc8b1f1108960e7822482af063c15281568fc711b40aa47dd86a21c7a06ac0d502191f5e1e2921e8fa701940318c3a8fa3008418347b78046008455b47b5908620fc24a884e84bb072c12e81ee8f5b32440438f3e8f5702dc12b827c8f4b48943cac18702cd1e2605a81b68d67042c042805e8ca30f3416c83348a7313c489786510d6614e23c0c55b212e14743bec26d0dd51de645781a110511dae12d8f4d1d5d1d8e16a925887870f0c1db84b8852700f401f829282130324084475584ca07d23a4c19302151d06051827100a51cf63038ee48e5f17342ef472da1a6179a391c3cf07051c862d885af08c91c762c790eb09b51b4636887148e370e0424046c78852119a345d0970c023daa26ec4cf0d8e1b5434584dc8dc346242a0464981d23c1432443a18742414a309c04524620344012460389ea))) (q (q (ReplayFast.packedGroup 6 0x176a206c01124e10d3e0088a890d620d3c529840d0bf62122206c34f14a60044544866914da06842ed87030d7a3dfc5188fbb1dfe28721a7c011151219a453685bb0baa1c0438186050d7a0d3c51883e309820b242ca434f80222a242dd889300222a242ea87030d7a19a4536834f0982261c0cd81a120fa03a4424434f8cd229b41ec83e70cf628720eac26907b216520d1c4cd23de14448d5917c8023068c53f8a0b112619a45368a8b0b7e075452985eb150e15e42ad8011091612448528a608023004473d41d5834629fc54585bf0cd229b424a80110bd62a1c2bc855b1cf5068e0d185eb150d068e50588930cd229b454581d51486068c50e83e7083629840a4840d14620b9c8148a53214a122c1a78010881b19a453683e71126261c03c840d02d229dc0cd84aa883719a44c38a6d092244cc9318a77081a28c20eac8930cd2261c53681d507c60f9c5188a1d00f20f0e82d8d6a83ab2a2c1e181d50cd229b420d84b88787282c449866914da122c2488c9314c107566678a1d0786075453b441ba4d21aea206ca8b0bd62a1c2068a7f0af2146c2ad8e7c881b17ac543866914da0f9c54587730b96138c00e82e106060be4521902914a645ac50543c38bd62a1c0d18c1a851f125437840398a4600e208cc663051d03de07b8118869f170c4f942cf881a3a32159c5c309221bc2141c52b22064632129c4950922294c0f2ca611126429450541a38cd229b454589f3232e170c4c388930346294c24a906d20d21bc40cd80dd07c641f451841a391c209b454589f30b86465c3348a6d0652067c53b8529034615548f641a38b2645d425b866a833f172c0cf419d833a13920cfc4e522ee14340cec2651921065624a8a8a81bf0f6417084fa806b290c52984110b7619a453687710eea17647ac86fb0df21c0c0d081a3033a1a5c330869f0d7a41bc7728451089e106c25c8035059e037c1d986290ce218c42f9867f1d721b6c0f28283056504f603980c081eb122c54585b7002100de1b18f6d06c1004601b8011150e32143348a6d1516465c3054011802200dc1298a1d0cd229b41f3858510921124254846d15161dc43ba834f096202140b7818b032a064416b8ebb1a8233746818e71033e03d409e855d0abe18fa1a7ca1d0cd229b41f388490792238402e926e8023094c3348037089212a45458a6d00222a1c1a78a890786290c20f905720b60c041798a3114ee49641f18487156e064453f84b107ae0f4c8bb4011806e094c4248c850cd229b474687030d7a004233dc2fd09f73fdc4c343c3882219a45368849078612e435b86b90d6a1a5c3518e8f20de113c92f8f4501ba0c3c53f855511263cd49398a0a878719a453683e31462261c44981a114163c4c06e903c869f19a45368e8d0e061af425c866914da3a3437c869f077e157c2ad855d0c161dc43ba83e31462416c52184110caa3d6422786270cf23ae2129c253150e19a401b8449095229b41a787110e2e1a5c35e84fb07c628c43348a6d0786290c83784bb01ba066c449907d130d13ee33484b914d90f0e8728892869f2a2c3348a6d232e3d52129c10f0cd200dc22484a914da2a2c3b887750bd62a243058e8d077e1bec37c870304a6224c34b869f0d7a439452184110caa3d6483784b9078611440ba80c3006a02a47c28080806f00dc2f58a891516465c247403794a600dc53b84fb15122a1c545834f14fe456c856434f89f62a242e7867b0a1a0d3c283467b950e19a453683291dd513ee5438a8b0ee6173447091970f02261c53f801d141613ec195916a89f714348bb834f84ca2e7201bca87006e075629488e0806f294c543803714fe23840ea8a4309f628743348a6d07ce10742fd8849009a12e435c867b204a0d3a2fdcf05112513ee19485cf083a119c0ca88931e0a1c2c22041d589aa19a43b981d505ae17ec1eb8b9d0cea3f1412d89870472282c0ed80231abd07563348a6d150e44cc50e84fb03a919ce82182e122e513ee1ec83291cfa142c1b0858b07bb1eac6f141d58cd229b425c86bb0c0a09b42ca40378cd229b454585112302156c32084cd156e4884388871307ba1b0c362907109b613ec01b9097037a075433940398b920c5401c46418ab619048c05191835a059a7dbc0d51f6e1102334c669232149d6179843e8cd319a454550a1a142175a334c5ef150e1ac43344c1ba416290a5cec3d70afd19a6334848b232e1d1a334c5ef150e2e748cb8a8b0bda2a242db85ef24ea0b2c33486fd1836175a93ac19b0bda2a242f78a8709960f6462d4eed8336132a2c9c5e51dda164a938c6b1151149a63028b9d0b29316e62d88e09a5f13342e34ccf8a6a238260dca870d6314cc47045678d62159a5d1cf1715152e7613688e0972f306c729497192e207dc1544b95972a2e5c2b08b9c972b15642ad8b9497372e6c5d185571741303e6978ccf022a303a925c37505f20eaa922c5cf08cd1a76096805e809f013c1bf869ca45f17345ac85b2a44f034c1455225a33e002a910c4cd23021b446594ac58ab22b14886521f8aa2152c13085808c8f191c2c7521d8ab61c7290bcb4901dd397605d81b685b7397416d520188ce03247e451e384c60aa2689c51d24f132fe15c8dee97cf344c65f811517cd445e88b86c0a3af09b46e351c7899a45f27f6c41d206210fc183802105a6) (ReplayFast.packedGroup 6 0x1fe4294891c824f0f345ac8ec68087010c00f8a9e808704ac02d8089017202dc042861f025a00f40218025039a3ac40e58237065e140c21284530a9a132c093823710e5049e0b2800902b5047601e835305a6047402d805d011204ac3d6832e823b00f41a982d3024e450c22f86b3065e047404980d50881117e1a9812708be0b4c01e8043065a14143d6805f010a1c2a22fc35305a63bcc198845f08ae025477c412786a60b4c01e8eb50fae1fcc0fb8ef312560cc475190511e7623dc04a809303e2007c0e6914f0976154c20e84650e3217341559031024e128c4b583030f9238646f98e1b18421784583496b9f4a00744ce89a324591fce3eb8353007a010c843850585a6450c282832f083a1eb40728f2500491f5e1a9805c8f5b40c48a1403d838a00f454f433b86763faa379ce491cb20ce4737469380c2019c62143eb8a960faa347c53323ad189e13689da8beb38c42268e228acf155c4b543b1876233721f5cfcd04750ec625b8cba863316cc168c42d08560092121ce170b16371201ec03d038a458a0bac6f30d1d00f63d6803d18d9048632a8a8e807b07140ed8353024207140218e89248a07bc1328241012a02447978f2d04ba13b45ce833705fe43b45d185070fe6090c168858702ea06e437a829102f205fc6e28ccb007a37ba0bfc06500ce36d201ec17f007a02ac3468c6507223822168c2431c6a33946de8e5b1cd637940bf803d00ca0c6405585f484870ecc1db83b11ca105d60ba8d4d1a7e34c468f8d3919760edc0338319015601043eb417582ea0edc1218cdb19a23354033831900823b8a121c3b7015200f40b982431bae39346d890cb0a7e159a121c173007a02a41f58dcd1c5236b4168824287d700f41f58bd91b690fae0b9803d0152019479c81770c4e3d4c349831907d6399c25a84b082eb02a471a8ce51b7a396c7358175007a01941d985f506311fce0908055038a1fcc07181d900fa30da3f9ca7f052104860908f2f0fe63cb442d4a7f8f5a07140ed8a7f06a63a9c60d81b91c1d30de12e8f2d0475306e636819f10f129fe0e2804301a229fa5ecc0671dc60c625d1c2d505fe15341c24b9d973a352c0dc8e14973b3cb47978de3172b0b1c7194a7fa1da076a3f9c1250f591cc68bc809514fd198e4398881043e226443f82b50b8640542aa85e50e26198c5ca886d05021cc48c48891097a21a2398c88110e6087c5ca886d050e0a2485d8731112a1fcc8ed888e972b22044399015172a42ec10f8731057e0aa41568289050e05541c08d5a972b15dc2b78b9511292e6e85d83d120292e5e13982be972b16144488b950a3a21a23f9c88110e6405444c855510fe470c38a86050fe614a443447f38fe616425cac8731102225480a855510d209b42c886e51d1e22648e1887e96ff08742a64b7b843e08ea487c3d1121d1d060a880db885a036a138c18f05462f62000c245014600043a0402d8146082c138802c8c3b080c1a5861c91430214049840a9137226c4504b0d94e612645264ae7a3462dfa570ce851d22470a56ec36f20312a7e869805a952710942324a8b8f923852544c18903692a1e15c922b20b11886178891484870194121862094ff02fc2054a77972a2e6a393c47b0e4e1102536c5af0a11298603c91bc92231454266891094a7108c0754a43843a0742518c5bf0922179a50ec123036501b6293806c94170f8c2ca49f385a610fa4c3ca9315cd238605a805a8b7316e429085d691673f944594879852e04c242fc3d10705212675e812e8fe709b443447d3803a47da3d5d1bf1db91dd63ba8d1d0b12351a3bac58d0b0e34923b9c1f71a591dc62d784668e3f2a7c58146db81a6414a358c4190932113a33fc74b0b922b7233dc7af16f519ce07280248ce3146c43c466b8b823d12334c18b1f9d18fe00f87f280570d2c01543a1878a0e82047c3d1011d03e602380f88c6305746d1462980c21f4a0c6c18d1e6517ee059885e8a1f109428745f3879e3f9a2eac2d9239913e62dd84f88ad3172c284455f8b822c322aec52b236913ee763871f075113161a88faa89771074782915482f302bc26240fb82f203ea1d1c2d507460c1a029c3c5214d00ae015820900a512ae23e8ec484a7060c2f0856883cb0fc42b883271c7d06567b58b971c79005600a8e0081eb098c0fa40df85da30da01ad1dd0d6e1ae436186fd2372442a008c011151219a45368a8b01ea094c54580350cd229b425d801115c22a2201ac03514ee004454491e903ca28740ca8a43006a29dc44980df150e0044544841b05c20bb451883f509f511467bc823e83cb0654521803514ee00441418a88832b0044544866914da068442488931e0a294c5458495058a123a01ac66914da224c0d0884901be2a1c0088035148603a481c800a806b0794529866914da00445448431032a00d20f2c4ab14fe114437c8e8f0cd229b40088a89151603d44f9919706d60792255c66914da068442488931e0a290c255869701be2a1c0088a8909c6173c07a800b05c20ca421a840f08c112ae0088a890df62e8a228c011151210362dc85d8869f10340088a890cd229b422883d907c628c42ed86fb130e29dc206834f0ce6290a06fc0111512037c62d44518022316c54440df8cd229b4449840d00222a241a78a4307c60f9c5188a1d233e29dc06f841ba2ce)) (q (ReplayFast.packedGroup 6 0x45bc23790d491e323e4478914a9e6736d4799920b09c6139417081d9038a409c4c6897b0caa25f2799c9830a5a219a4a7c3f505fa193c82d894e9573402c55c4f15815e08ea273c2fb09cd380608e914a972f336c5cb823a922b0bdc1d3891509520dba4d0c9a118120d0c7004f13883a2674788c673206136f62db85e49b6b48d46da85d3001636f277fc8e90bc936d66da8ef98a5614b44684db59b6a2372775c2fb154507c60fb81f09dc7143416992108a3348cc28c4ebb90d214cc44a40db81c6036a6f4cb8d1bd124e632b8ee51271253e76c83588a33237c28c88e2928f008c75d492792ca257c4938947129e46944994ebb80423b720f8cebb03e122d60438095081121c6438852111693b7662d84e28adb15b48914ec5a3c222da75cceb902613b0e2ec86fb0d2e3b945004ebb84ae08e275cc5d90df61a5c06e8eb8923f247c03e4eb98876221a75bc65708763b9406e874114953ac61a9803d0a19392e72583629937302c64d81171a513a8e0d98d291122148440c4b7796ee13925c1c48d17053a4609988e102613a261fe83ef012d3a0e0448093036926a682289a920ad2af61798aa283d741143948abd1fe207ac09a4aff9cfa24142908afe96e314845b84e7d8a2639ae29688de971f2e3c48c849516b92e3e74a8495127d2df65be8ee91d292df67748918962f2c5c5be4919923225325b4c5130a5a3a5458b8aaf128d2d7649e852116b9147e28f8b8e95cf2b9c5b44b7d92ba14845c74b178a2614b44b2493f8ba6144c49f49198a422df2316c4250c5915762ae89190aba2c5c48b4e5ba03a04d2217c085085d394660182091ac12d2e5a08b4a9c9b107c2d94b53927614b45a9494392862da2725cf9f0759389e71383d907fe0efc77485f69c870fc4200809696972d2c2968938968b24dc2968b448c3b343c439424f849e1872400c80122950d767cf80770cce0d7271fc3270a0d38e683a80ec9c6b3a1c5084e2982da21ca713c5b70b7625065af852d128138665c68441087e0bdc3394df1895212c40c884869bd319cc22049f3884227ca6f2c2d1090136f6441853710d136d6296853714352abe2db84911dd12ab62b883270a152aae1e391609553065c04b4aa781d205b24d4c2f30ce5036e0a380da9323174c83d487b884e21ea3d5c491192626a2121c2431c1d0d3e50d8a23132227ec3d58a1f1eba1be474791c30aaa0ad42de905f12ee40541a74991954e2ab455589fb155e16dc4c88aa9215e4282554c5550ab24054554446388d2118c19590509b5b01e40b44da384ba3d5a6c7c55909b933262ba8577012d2c5e2908b1699332e34220431b9992300c6f88ded193237a4014831a9af7021c75b4d6ba08a1104211817d82fa05aa6afcfbf0c1107560ea8ff6967301e459c4d5b843a15426a6c19308d5351e11c823d1a7f02c413e47a596a21e92251c18f246d001600284a2888700142214cd3800a334a69cc00521250c66002831885a3001416844e7800a139a698c0051e2919ce0028672950f001454347d3800a1f4a027c005009d34b600291409a4b001485b40cf800a033a68fc0051f7134760028f4a90a300144284d17800a35ea687c0051abd33fe0028d5a99cb00148b547e5800a1f924efc00513bd336e002924c851b00141464cd5800a47f2137c00504dd1856002861499a3001488e4aa3800a2a8a1f6c00507d9333e002922a997700149184c85800a462a632c0052275316e00290ec988700148834c37800a42e2610c0052121306e0028fa897cb00147c04bd9800a3ff25dec005202d2e8e0028f86973b00147614097800a025a012c00500492e360028e8296b3001474446cd8dae1b32592c48d059d181e30391ee9643121421591f09637001403c907d1fee1404146816a963314945784b1380f214040b5836523bd2c3603c823c89bb181426e8590955b2aac2928aac923314b42898918960f0d9c87a4af19e224632571ce4b1c8611bc67f4adf883e2b7a050c0a11e112b7e00281491e120e049184a9f8b623c2253fc3d71f2d19de589867716351c6e00282d10e3600920d8c0051baa408c10d82d082fb05f40b6415d830a05740d849db800a03bc0128e83133b0bdc21f496d800a01e411e804504e609d483e816b21260fbc5658373079e0dc44b5836f22bd25ae00f821b02f9258e05d8ff888e3380c6c084f51c2d0e3e1c784708c33078428e8618923b2f946878bd703f6345a317c2b10c5d23de23683829053068425f47f9877213f239ace391b1e13cc71340498aae0042023c2e107b24872002c047052e17b4002404580f208fa002c735009201140028bbd08d11d4615a906c811b1134662408ba1ae10ea023c08d0116011c0228751057e006600c8cca8fe7396c2268ce48beb17d466847d781d204ba3e4c4cd0a22136a3d6c223055d1c6610f82ad032e1bdc80a46cb883e3a2a28ac5150d962e342978b208d97148c28b8b1a8a2b24744ad851512c509862d785b10a1a18e479a42258a96154413082248d670d9474045538aa62b7c1f18ae28aa70f7c1f38af08a0b344c365859089cf433c8b544a3a0ea10f478a43cd838a1392021c043203a140c75a859e823b48fc5868a5a808700f408e84e700863afc1e68e1488bf3b1c2a543cd879a46fc3fc8b190a6e25621e6c3cd164a20a44b643cd8fb2) (q (ReplayFast.packedGroup 6 0x1c405185d3052e2c120bfcb031421028e010814b028a0a2454382af031208cc0b44071931e00740f980a91b6a1f4c010863f07fe13ac48d84ad124e380c2778e16808300741ff833709da138c2728f891d4e09845ac85b30b6a0b94020859b00e226ec7018e09181637143fc8d8080833a9c27683d90b0a142c2ce825d1e5e07bc1208e031c12302c70b8ee91b8a05fc6f780410772028c129402d8b3a00b2123c9190eb62c5c5be8491171e18b45b48b71048d09467c6894906aa329c8ec402d9b6a0ffc016891907e20f644c780a90eb62c5c5be849109162e3c30881d303b6008c1c28ff316d22dcc12846118ba60a5c11c825d1236091c0d88afe848f2da44a2402d8b3a263c6da83f1080202a401685550ae6025c123862d0c22122c71344ff93aa47621aac89d1c69091e2e98297131e36d40168247197d00060008c02848f36d420083f10ae6025c2aa898f07fe05dc08e8e2682ef0ca45ae8f56805b16142e98297048e32fc0bb83f1080216147bc81db0466008c143830b10da025c6e28c0b1bfa09040164247847209742858329048d09463ad85d90df23a3c1aa801115c209421aacacf159a2d045648513158d09465338a49146e19bc53e417786aa00f428540a9931e36d4054840104ea17bc0448087010a167c2c18555057e05dc3e9801d09c607bc170902711323c5c37d86f90d2e3a3c3588021003a13fc68786131d6e20020bbc0a9131e36d420082750b3e155443588b281e30d841b18323061502a66da80a9233e39ac0788093012a36d415f8571064e2ab479a825d05522202054c5ef0ba6263c6da80f1052e1de43a4807d0bee3a8c4c78db507e2174c74182970fa6008404a81f501260afc2c28337103208bc66d88990ba60a5c5818e87091e349c6308d7d1bda02a4030803f04a205da40cc7d3004200748af8d0f1976184c84181308ef336d44c787490fa601f4010801d01e202542fb809307e20afc2f7859f047615541eb83d5056e47cc309846910e21d6c2ec86f91d1e38023a4c98f1b6a03c42fb8e6a8e830fc43ad8b170bb21be474786fb0d5217bc2cf89190aaa0f447068ae1127e2ae47fa88f08bef0fc42b88aad0b3e01f484c414f829e17dc24285b116dd17de0a7848681e33a544c78db50ba617dc40c87d3053a3cfc07888b102960a2415887490e8217bc3bc83fb10aa123a458c8191d2a22c240cc5f70bde2062435ce87056a21aa40cc5d3053a06cc40c8d288fff2f94117886c8bef3a54921898f1b6a17dc3e987ff0bde250c0a582b1220a22646da898f0bb21be474785d3052e1f4c0108335003a07cc74385e723e62d5427884ef1afd052e0108cdb1976085c0a58096928722649218db5131e17bc2ec86f91d1e174c14b82b90fa6008419a801d03e62c0c74385e7078215542458b5505a2250c2cf83f523e212024a1c7d3003a0b44010827317ca250c0a6838509112c0e550852111d1250e1fa90e905fe3d4a3ffc5f709ca138c1708db5131e1f4c010919f00fa174c14b8e95248622c427f87ff0476097410b8b03012e03fc0a582ab10a23ae23ffcbe502961ffa458c4e305c21ac21f5c8b10ae60fac58148b1856e08ea358d2431d86221a2fbce95248622c42f78db5131e22042fb8be5012e15cc10b859f04760fd403e45f79d2a22cc6da88812486174c2ec86f91d1e0a5c2fb8b4b0aaa17948a582b109161ac41b78b53242a3d644a14b4b8b0a3ce42cf82478fba0d5470b8dc51bfa302c123802c8d63452c2458f7f169517de74a8db51102490c2e985d90df21a7c14b810f0b323ce41878323199617dc5a98f810d6244140c78ec51285332e2e9829711323e04158818f0326182c67a813b19953e0600d819111713dfe1b78f59829e47942444ec586de121200dc01b14da0aaa00dc25d00363d8274fcb6f20b13a564c78db51d3e17bc74a85d305363b147514e959b6a263c74f87d302023b142e98f5905123a540da9059019621e274ac289020210a4048814b16de160c74a859f0ffe13927acc98f0ba60a5c7ac8be5036a3dae15c885a9eb336d44c785d3052e3a7c00e8ec503e602442c18b05857236046f78e1709e22a865508b049ea73d8c1d64ec5803a409c8cf825d1ec241e274fc98f1b6a3a7c73583291ea617bc7628f5784c2173c5b7886d04362d64235819316a20aaa79ccf350a1609744364ec58366174c14d889d0572349c40cc8190a5a223a74fcdb50ba60a5c74f8e6b8eb622c658b85d90df23a3c45885210a263b1447948b19cd622c265fc89d197d3a7e1948f531e72040c2148469031603bc74f4f53812e15cc8f64b5d86523ce42d8810316de11a249fc93f16b92dae32f8fee96ab2dac2488b5495b7479c007835e959f2b5c2898ada959b2b3c2898acc9d8b470c2b08010918f144c29688c69d2b3aa4271498f931e3b1248cce9512313d167828b218b9e0ca420e9201206118467218143164218424c7c5ef131d3cce2138fc8931f3ccc0048db51e8a3d4c2728f2d204e490c2ec86f91d1e263c5088981142a25f27a9cf33001236d47a284e503b20f345818555131e2b845084f4b832e064c2344b4b892a2d2a7a2c8b70a5a260a79cc5cf06523e42581c50b1f12167a44ec89d11d214b438f489d921a14b4581486b90d614b444e48f9a3762d62478c8f10a5a2b5c5638acd2296) (ReplayFast.packedGroup 6 0x14b458042539e06406c2d683530a1909461708b12849f00044c8424d8ab219aa123d02724a64902122c879210a059a115c80f201a201a109c0011d75079e8fa85b283cb109424e920482ef2d3c21a416f8b7616f4561409f90da1b2c157402d84ba0aa2015c329003a4954813401b826e032409a4003879615fa000cdb5005a000c9058001131e2bfc9058b170bde006c7ed903105e62a8c667821b050a21b415781e7172d000e0168db5129e00b46da920b1102000458b898f0ba60a5c0168db50bde000c13a801b00fa3a8c01581db045e008c143886d172d00ae03e841d047a086c0bf401b923224fc5c7860b058a0b3a001c001131e00b40018db505be247c11f4003849e2202000c98f000200b46da920b09da174c14b80030ae6006c44e82b9013d006e001802d131e36d4905802b0b32076c00d8ee100e3063c37b401b9ef2076c1198ca6800700ac0168071131e00042e982971b6a482c00d889d0572000a015c02d00e2263c00085d3052e36d490584ed02de227415c802b0ae6027e2cc809e8057263c0008db5005a01c40b782b90ba60a5c905889d1ac237b42768585066e37d40bb850b1afa07f429c912f09b23d046f3860d06a600ac6014177931e00046da802d00e205bc15c85d3052e482c44e8ded1bea0edc2cf827504e63d14276858504ba07bc84c8b0d1b4e007c01181bb04a6084c04983270a7e04342838deb0b5a0e2492c8f0309063cfc32c8e51063505be00d85710ae6166430d823900e6086c04b8aa3171a0c8c1798f030455006e2cf827302ea05bc556850b17ca0c8c00d416f88a209748e981ee813f37b42c28dc107e213fc0558d7d0376091412840039bda161419b859f19ae37d413982751ec608bc7968327076e025c6308da71afa05bc030809f049a00fc001868d18060e341c9839106a6479c70e40a985fa0eb2038c881048e16644c7824704e600b42f780011b6a05d40548fbb0c9e245403840a98002263c016824704e605d413a85ef0ba60a5c6da920b0bee094c5f2850b02ee21b45b791e704362b740f28b8d029605fc60d8fd301523cfc4094247931e00b46da920b048e253c16fced503ca3de4011821b00fa3bd466d4247931e00042cf85730ae200b42f78db5241608fc11c821b05be3eec3278077048e025a16fc07d03ca2e3401082891fc605fc1ae41758b6216bc8908a6c800336d44c7802d00023d14905859d0b2e05d41f8825d03da47620bac50b0a121f7474c40018b3a00b46da920b07ea10040ba800084a30804769417580fa3de2000c175131e0ae40168db5241622742e982971b820fd420084ed0b0a0cdc6b082071b8241e411f825d0e7200046be41759b6a00b44c7920b049e3d142ce859702ea076c7bc8ee1038a058428587dd088d05d62cb859d0472085c10d81751c85093e4c78db5005a167420083f5241641e410d81db08020fd403e823e848f0dbc48a8ccf16dd07965c6817f01d60094179844282ff110493a867282eb2a8c5c6832305e60b7c79a8d3281532154705881d103e0d9c411402d805a36d4054898f07ea3fdc17891831596028c2e98297197d028e667807186de12ac74f40419e462b9a016c0a9131e16146da83370ba600b414b804101461f4c00e80210c7e0e240f2809501260ebc15f8cd500e2091c7b1817f1bda37ac6308391013e05d41f44247812a024c15f84eb05c21d6c2ec86fb0d2e37bc5818aa115e6148445d4071931e00b402080a3015236d43e9802103ca025404982bf003a33543ad81f30ba601c20f2c98f015200b402080a31b6a1f4c0f2801d03e6174c14b82470b322c12123c98f1b6a174c3ad80a90fa6079400e81f300e30a5c2cf855500e20ae42908aa11afa08046e041e5804217bc0a2828919760abc225858320b23bd42cf81891a2e05a2051c0410ba6263c0168297014609a413981e501260afc3ad8b170bde24642ec87050cda091c15a88cd0a5a27ba123c24f1bd907960208aff008202a44c7802d014617bc48c8be5028231cc13a82690eb62c5c12385d90e0a19b40f282ad0562093e16584b7091d079613485d3052e427c118816902d6066c37a82cb17ba04fe15a88cc8147263c6da859f0aaa1d0412840418ba6263c0168297015236d427682e50fa6079400e84e5004218fc1c280a304e609d45f28f611ec601040b78c8105723cfc6058e091b02383c6f780a5049d028e2728db5131e1f4c00e81e50ba60a5c05485ef0b3e15542b981ef204e490c25480a305720fac0398097027e3cfc4dd8070827f04fc07f81988147008466a8ef501450b961aa859905c9114612e81ef039a21b21aac2e50ae615c42aa898f015236d422885b506a9114604b807308a116d60bb81412486176437d86970b6a0aac1308323199d16d615884a31d0e03745a2906f12810fc612e81ef0773071411c42e5931e174c0168297015236d42cf827305ca024c1938aad057e098466b825d03de0aa444e8d511ac2379c26c8a0685cb263c2cf8db517ca094c536850b064632fc00dc86d028208c400d8c1b02d1094e2cf898f17ca09cc276858504ba07bc0e68023037621b41c2889d057237b46f58df51b4e0edc868402d8b2e00b2038c5d90df23a3c77f8a10805b1674016404185121ffa016c98f005a00746da80a90fa600841f883850ba60a5c02081f30802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc48bf877885e346c42e982f107e61de68df8bf685e346c431684d5170e0ddc17883a9069e187c3bc4b87968a18b48d881ad099609e42e9829717e62e1c5db4bf3835a3daa5f8c21d16192f9e111886c976f2da47788b72975f051415749439286152a5cbc37700492e5603c8539161a011483e8169043208748bc80cb04fa0ea488f83ac971f087c5bd882f1836336a21dcb8716e510ce176843308751c6e6bc871a87ef0fdc78f4b898ba6135483d4b87828a038c0b34b85a1c2056a47cc32311f12df67d78d3096eb02e478f4b738c8a1534111802496e333244ccc54d0a96112c4cc4a7f86f2451c5f98149029e29fa5b6cb0b02fa08cc2a8854d07a2297a5b4cb5919a92d1e5a8810505120aaa59acb4716692d9671284f51b192d8e5c6817e963b087c3158bcb105e333c66d891f163913e626684f896bb087c4364b598446336a5aac2230c152d4e2aa9014955b2d0455690f2969f0de485d4b4b843e40542bb886c968f2bc45a34b458cc618b25a1c53312092cce272888e965f12646a94b278ab62c8a379d05714b5147e2e986f30a56147a591c5171a5d124e2248492933b10844ce428f8b820a3a58ec0b11a2d2c2e85d8b9b070525be4b78b0a957f16f455f491196de12c21b6c91106d92c4e2ad90e696172e4c299895c86db47741ef82e9200e124424a839506da0d32582c2ed09c12c0e7538b018256111a57fc37f06dd2bf6782887295eb33446f24af3a1ce2ab47a7456d8aa215b42a64ae785f610fa3b1c4870ec6120a56ec2f519a92b3e1118aa2959b0dbc7664ac987c2284c50c43af843e0eba18ac90b130e0c545504ac78c5a21cc6a488809587173c6724aad86ca2ab255ccead0a952ab62aa854a953b44945f2859e9533096413e4a778ad6078c1cb825d1d5a142a4b7c52d0a4a25ba4eac2031aed26ce042926a919308741d746278c4e23224d0c8b522f126661b9809693231944839854e8d9b0d9c366498f84ba1532366d0f10d9a344a494c929228919de882885a85cf0b9c33b48a587ce0f84452495199122eda4a7c2ed1331001e6418c5f175e31f463780071899252e68f854c92933d4403784829227244c012494387ae487a4a0ca9d15f924fe2b59240915b068445640a987ea02a249ccb5120b2064c15549378aaa4422497d01110db0aa443682be829b0534241492d9d064652495d1cb075522c615c88b0925305f403f808502b50bc6178837707e60e9a493c14908560e04243492383121e2248fc0952365246e2139202923313c42778d86922b021c044858092172a6457a41198b86179408c87128de72c8c593851316390cee379833b1c8a0cfc71e48f985b20c7c90f48bb9a4208e2173c8bb05ce2d0a478caf3056a2a5a475c3e720510b9e17382eb166522ee17482eb165d22ce39f8dee91631f3425488551c6122a65c2849516c522767b28b7490f716bc2d881971a991ebe25487ae90f3252c24147af9c2619ee3d78b890cf612345b348719bbe366c0fc8d688ef31de43ca44bf87ce12fa435cf3b09ed20be1bb85508e1724ac198870b08c9208e19582608ef31de4184482184ae448240fc46f1845207681a887b00492066891921e8e17024c385481380420c22402c80507be0f9c494480592a20f8449147958f2a20141a283471859201661283491cdd20062b583971b46078a2c9c5590b251ffe607860317cd1fe6875854c8f2b3924722834b182d1de616984f68e93000470a40278052009c619474187ce19ba377c5ad11f11ac67308e4f0a7e36ca346c9a10d61005600a868d22ae3022364c30308051ac66068e1106823812349c69316ae2e1c24c8b6c8d273d7c5b28b6c8d1b369419c8c048cff0254793466f8dde1652334c0bd081119667038d8509e6386a275ca7709d512ce25984ca8bef03a42fb45d5883e175416a84868caf051c012464f808a43bc7fb8acb038e0b546688cd51af246ba128c4131e02195c06e82508c83473c28044d389a615842e3463f8fa6002a316c0010c37174c5fb44d18fa61342308c0e90ce61836143821b0c170abc43690828bef06b483e91131e05175620f88050e5116d61768b068b47075c27445738436336a2b8c00b07ea460a2aec079035514e602289631619146614e8e148a2b3fdc6688aca83ab075402244ff87ce26ca27ec3e1073913ae2bc8e16821701cc04b4109821642140848794822f32c461681171a9513660d088aa89a33e0c439434f8ba60d3a255c55d0a29124e2dd867e872716fc1c940358a5600d2228c3cf18cd0fc605e866887d7008431f43e980c61a4a1dbc42109250ebe5f8854c809f109402743938a5219021c8c28922b10d7601d8fc286ab07fc27e431b8b9a1752172cb0d1dee1402171c2e309a2136a16fc821034222a2127cb0b0b461b22122c5cf065210747e442138b661bfc21e830482ef0ad46f9416f972a352a090ce8b20b100ae010832b1e65000612780011b6a174c09082df2416084c28c919f0056138c3e982e105ea18fc071824505ca29140b78176848b06b412242e5a33e14cc46988db07c6490c08e8ee88243093c0008db505be007410985192416138c8cf802b05c20bd462d863f05ca29140908a5485cb490c29985d90df61be434b869f127223ac417892d126e157c49742df8002262429988b682ef3c840bb42cf9216) (ReplayFast.packedGroup 6 0x334414b81bb1b82369c6be8ded1be60804329407f842218540be816919a201fc1248859006e323483143c5983641e43e9829700aa006a14cc299062737bc70a8d811b8a0804474427781f206642cf91a70bde192c4878cdb04ee35e4440427789ca0c644ba419989ca06642f7864b234e09dc6bc8149216a0c645dc831307090c660eb802484ef469c13b8d0f110109de272819904ee197c5a4815284ef09dc0cc85ef0c9647cc1b790fd1a5a0c4e2cc854c84ef066423f85ef0c96469c13b90230c3909de27290b5234e16642a6838504ee075c5dc4277833211fc632419989ca16648d384e3197642d40cc854d012a02241e785d5090643f421687d304ed06661c2854d197642d207cc5ef001e138c3768351078a448c20280f923fe0f1400784e322460b5407c8199210a139465d840106260c62200c1c9244d0666376800f09c603e42f584e5080a0f14891840124160d5c0cc82d108ba120a0ccc4e309ca06640e281c70a9a166c3c1829b003226ec1fd882c83330b5483a80251a6203bc07681c708fe06644a5414d9b1630447118e311c6617e46e640f98dda100400784e309ca0f1489184050b5a03e40a68313838e24a20a6c351062616b41e2912319a2120c06884690ba103e60e2877319a2078c0a680f88ddb003c27184e5078a448c2029049083e1ca437681c518c924a62cb854c8ddb003c27182d5078a13948919049083e1014394845d1d9e0c4c37685d18bd617423f2c7e5125230741008bea9253082c0ff8d948fcb37645fd82031ae51bb600784e3078a13948919049083e1014394845d0b5e2f4c2e6800b0dda007c0e382a902a51bb600784e3078a448c824841f080a3194394445d8b663b2406b8cd0801f003c2714405878a2d7c2f784050172138c27283c522460b5449485ef18ea2d7c6199049208a00142d78fc7219217bc1e284e322462d7c824904505aa139400285eb12521f943768c7508ba165c2a6919d0ce60a647314b5f925213942008e431a3e252c87d8f7292530f14271912308fa062c2cb892895bf304c4b0c9610416080c6b8496197f208045f449298122138c27282d50a9a32ec859823302d22202489c58909e208044b043bd88ce11a42128ed085433ac427141e9877a000429581e3122634340e582a1015207a2150ce4d07f227ec1508ade92270ef4000856b0bde078c2d685af0b9e24a40738b5f0ebe244c10e897496bf0ef400080a914ed24a62d68440877b0ef4316489da08a110421189288453002411443bd8ba602a453b90e50a310d5673d8e671b3e395c6f08c2b077a13d41aa4041913a01045af42cd8f2a3f74166416f82de348c1628dd08c0318048c04ac585da14a456244e7883a139a65ed015043e20bc66d8ccf04ce2d7265cc0e9035a05b2658c45508ba3b22646c651191311642298ec8955b1bec37c86a91d1e2ab2641c5ad0bbd3206151908a913b010444e490d8122021413e48e991d2243263ec79515560b324efc9df117d2fd65fa8db1067a36ba637c0951e99319e8e486ec98c339740488eb298bf08045fe4c4da2520aaa61bd1fb070530ce0438fc093bf09b44e249b5991a2f440898cb889ff13fc1ef83e113a513fe27f89b493af0f2c2c048c587ae3e2a3bac9d71189162e3ba8d451a9e162c691485390a6100a2d1c5a313bd308e1e784ae967308f44b1823e9157008403c924b1671229600e80249147228c45288aa98373c5483c4c1789223c3478049a9a0b626a420f8a5f9d92297a573cde9171a2b9a606c4951819303e77984e2981b12e483591808c47156c3114c09838a1dca602c05b17b9300e64587f889f70bf47fb850107b213ea370cac522621b825fbd17f0c892fce1748af2925724ac2014bdfa2da0eda5dbd1fb07112e860af823a971f0bac5124b87a22e1f225b6c3770a012af64ce8aa289f70d9490c43ab9d8e13ec1d546018c021f2252fc1cf1175294e20f8878915322a45d049998f6a210c660883a92df332428448c999921532340c6810021231e2a6855107a2214245cc21d0e351de610d8ca68c8b03a480d90e51e060bcc2118b8d16da232230dc54d0aa215d452f43fd8122024c2c143f9957a277a12ac66514a641720bec14701c64512054c62d168a05f412a807901522dec1b9c599202902a65a2825502fa1354054859d077d02a65a2862d02fa095426a85d3077e32f413a8acb06ee0de41b98297015227ec02d868d06623b3c5ef40a98ba60a5c12a817d168a18b426a83bf0b322dfc565837317ca09cc65e8275057201e4054851503b6320479f855d17ba30dc45c890c877f01e47bc804484ab05f431685d309aa09541fa83bf100212aa1dfcb450c5a05f412a83f90ba60fd41fe897514fe0f642ce8597077e0a7402f8c0d1b8e174c14e84d503ba35944c0820511ce2abc46c43bf87f20ff421d81a7133109560be85ef0c5a05f430d8b4504aa231c0f1856b089619142cf865f057e2da212ac62d168a39f40f1856b0b3e451c32f82551ee23bec80f816885e3333c567886c82fb46c43168b450ba613541788079172a0efc14e877907e62de456590f905fa3b541bc81ab01da05f21dfc62d168a0bc48d88b950ba613540d6829703b61de45bf83f3099638542aa848b077e25ba0becb8f02f91de68df8e1485e3174c178829d17123852178cb450ba6)) (q (ReplayFast.packedGroup 6 0xa5c01e8d810c0619641eb858307fa3e3412d85ef0cea2d2406d9078829700f46c08e1509e2385c778814b1165076631684ea8373156c2ac895e81a31cbc2e680d103721b8436341b981a206e41e684e5007a316c1af41b9a4161cbc0ec832109c61f4c0dc82ff049238a2190c12b01d9076606885cd24161cbc2f585ed06be0d8417f832108d20e140ec811f01d90e16091926c83b303442f585ed0b9a0764190c35f05fe0d841e48409077a316c22a8ec909c907660688361204e17ac2f6835f05fe22d44eb917b08d213943e985b1084a4134750816d0a96466476f80d106c20d7c17f904d02da21d2068c5cd064207641c28a9320c6109427280d1063247aa200cbef18be30b21c2c1d906520c942e685eb0bda0e14200846508521342200c6a508ae480c20084e48dc3040414a46a58e5e0a5427185eb064a0ca41c281d90b9a1a9422b8101219e316a352c5cd0bda1194390842909ca1f4c76f8f73001247521c2c4e3233e20620ecc321064a17342f6845b08a61394644867903b212bc6178191070a34c465d80e311010e160c58385025d07662728c8903b20e161a9916283b3114c2e6867909ca322422d8321064a3e241b182ff18b607642d98ce520ea035c0978487070a1a940b588808d4b35b47ba82108cf30a54397463b810e096c65743b3854a24d218bc46d071509ee19c83b304f6113431d8679062d196e66782ae8caf11b4750464f9dae04d22b8c5eb143d14e626780791ade0f6437044d9884a48121fdc149043e1a9217cca7f00110b76284850d07aa3f1215bc8b9047106be7fb82e10e8906a626c8824819b1394066907d1b5a032c06cd13506310336066821109c6036406682b720ea208c07181a923921e0c32d8295045e42c400f81af19b20bfc1cf8ecf0be2172c3b984f7137623ea15bc1af06322fc401241af85f22db206cc1a9019a208c66c80d911560b7206cc1a9104603642f841a9819a01e4264821121f208645de40d980f205ac066882319b217b48cf882901a203640a380d711c216cc2e685dd02660fec45840cd80f203340d381a91fee0ea417c81af02d60adc0eb8319028a051c32b91af012a43bc4118eb2856f25b429c41af819a06a47fb82f901c622920d4d135114a033489a81a900f2038c0b580d1028e298417f85eb035e3a420d4d1350ae206bc0d48ea709c506be06681ad00f204a40b585390632051c0a28a6105fe46543988095056e43ba0d4d135019a01e445280e302d6034409940cd819a06a40118021099214520d4c0cd099201e41d480cd035e0f3c04a81a9104631bc15f864e8cb7208c29c41af835e06a432d84c71af206c418c8daa85bb47243c1802105f20b748a681b7012244b458d40cd904617c441191c90f0644d40664783959602f43c140cd904620a48e480cd071520a618c8538819b472403c8147085a35e40b58877019a480a411c5eb0ae1195e5c2924b0cad1e0e565850105fe102a35acc8b20f11a9638c8dd48adb48942b684e28d2b085c11d4587922a3abc83c43ed87da14522a2c3ed159513ee905800a897f21bc4ac894d127a12fc35a8e8f0d2912fe4ac894d127a12542e084bf1982256c49284fb049a19ac4ab85550a960d941bc894508323ecc2c391b689f7256c49e87130dfa3a3225fc959129a24f424a84bf1982249225fc94d127a257424a84fb122e151449885eb12b20f9c34a87170d7a20a425f88310336358a34ac24d0cd6208c4ab454589f6245c4ae86950d4a255c38b824d0f0513ee27d89310d2a15143c1c5eb12b11a564ae84950f061a54747866b1047155480a890489f7416c27d89448f0701e4208906f1dca0374170907d220214040cd894506ca355a2a2c95d092a01e44ab83c3049a24c4388871708221a5c35e854480a70e7c0298fa50fa2447a385c73f01521c7a34ec0b50d39118638584608e4721ac3ca470b88d210a47ce46f79b2e376c0ff8c248ddb125489f465f88fa1c8a329c3c915511876422884f243a212a2fcc847034229aa2eac46d0951174600082ba8a77208c40e445f832e3082202c21f202a42ec4178cdb199e2d2c66143c59f5e0e0a1d7ccd9043e13a41d78b1f1a910bc620e85cd1fb6110417d870b24010b5e2e5921119220254132832f22ed0a660008e9c84ef0004909419988be45da0c2cef5153105562268ce2824304846b58880824306642f68423083e16c40908277189a06140aa901b05320254436821b1c320b5c2d68e3e85af05f488842998c2a15a422591e284ef09dc09085ed0b6200246bd8569013221b213bc12104ee107c55c917684ef108c5b941218bda17ac210841f0b622e3413b82d70dee048482c8cdb12d6002213bc57717cd06ee30a88728333108c2d885ad0bda47240d984470bd635ac0b58141036e3974043819908420bc20ccc57f001215a45b0823e82fb10842d6841d2416484421185b1088e2d8427240f9974a2ea40fc8ba680ff03e48d3807f07120e0c27184e5012a02241e8856d2272167a03fd1a701f206642cf83d1070a13942b58c0901f206642f5859f09c601fc180800b234e243c66d888080ff09dc8d380f90332167c48784e509c6336c1e883850ade15ac2f58305053201fc1e289a301f206642cf84e507a2469c487838509c615ac2b78277060a16142f5853b19b60a6403f83c51692) (ReplayFast.packedGroup 6 0x12441c9866f108e0f6481383dd24a10fbe42781b910960044419853910350f06426831302ae21120dcc5eb03710e162f6824c83730e1442785ef049a06e41e0881a870b0e142f5884d0626482c42243c1909a002c1898844870b0fbc422881b0bd6002a0dcc5eb109a0c4c42281b91efa20f20dcc5eb109a0c4c42285b7070a17640dc84e30df61be442382e10d2e198421a85a9106a12f4415424d907a09342f5883f109a0c4c422919b0ca9093612688451096055c269424d90961ed441e8843226620e442584d3107a20fc2e087b510861684189884d10560e4c423824d0d421c44483866b061e15548bb424d8a521aa4126801109ba15548a383c10a9513763be866a849b14a42ac824d1066137438a45a1a33e2112269c83d107e20ec4cc86b70d2e47bc772919b10890ff62458491214a21021f7c31307f906662f683ef107e210c269883b10720f7c42786ed0aaa15640cc801089a720e441f8cb509c620f417085ed108617ac42588eb109d0916122849d8bda210a122c4d3108210742488ab7108e206c22080e7048a17b441c84d50b9a16147ed849d08063fb418382d300ba1a32269d0450b9a13542c284d320ea03ac24e8d5f106d134e82b82e10c3a2c84423449d89aa10742c2899d087e0b8430e88471f8e333c41b43138ba60e1442785d310660c4c41b43858c5a2132189c84d070a02a441d8313108e144c0d28ca50e8e0bb40e9848b107a2b1c649849c8627087c8c4854d10961554189449d909a144c0d2874705c20bb442e8fdb10790aee426838505750a4624e82911095127641588450a5209b424e80110ab2484c2c8884d0dce1b942f686c31d1e210c8868cf9049a134a24ec82b108a14a413685850b42282c2c888430aaa17b424e45a18dce1ba437286c30dfa3a3c7ae884d0bda210c419821f070a16847aa917d09b6134e41f918f1079129e6458d3e85230a441fe43ef8bd6212a099c13310720c042d1883282eb04cc41c8175109d0d5657b801082eb15542ad88472482482c271883f223620f2099d21b0e02181441d83e10a6204cc2ca415790360334419414f84ba3cbc11c4117883e40ca06cc9fb13fe27f492b8a008193158426986d1238501de7948f7318d500662f7801905f221ca00cc0c9029e05d40a8835500322f9411c80d906aa03242f78675029e055c00c8be5047201e40ba8e5f1be201dc2e7863681b73c4c5ef40778bd617bc5a78355019219d40a78157003218b45418be5047201e40ba8e5f1be20a5c0ed8c6d1b020724644912501b500662f780c90cea129c11a817502ae45441e98ff507de02541aa80791cbe053c03b85eb09ca06d415f908510da0a5c68785af04c2188417b8ebd10423ad42558c05022e0062253c15707ae0fbc2cf4355819219d40ab814f00ee085c1188cd31d12167a0bac4870b62301c16840c986e2055c23e83790bd60d542cc827317ca065c5b784a7055a05d414b825d0c5a19440648d8086ab0d541ba815708fa174477080248ba308e410d802486ab055c1ba847d003e0a2467f8b6f150d055e5a7836f1c76121424085b10856343c0ab83550b2f09cc43643559c7612042158d0f05622d3c2f583550b3e155444b85d111310d56240842b23e619d40128e3b090a343c0ab8239038a075c2f784250b6216b40a78b4f0bd60fd41f785970bf62aac30f8c8f18fa0d542558a170c5a035445481550d6119d60a783a91e361a5474445ab8292156434c8e9b041a0d9454f82ae8a73156429c44d78b56135c21a465fa02a004232cccc92029189e23f8e8a8c0727d40f088e28b0742ec5cd84052381155e85d81d71ab20e04012451988262ab2282c01100023bf2275ca8f13ea18b44c48a0d16a62b82268c5550a99127680a810088ab032c0b080ea87fb17ac42643c18d6621021c2c2b510690c4e42690a310690a460dc80010ba61462124c07f085a25220dcc837231220ca0c8cfe9106e29fc40d413384da20aa00cc019026620b20a5c1b912cd051e2ab826d0a0904064c4810104da22da080c27920f6378a064c0db150500f627281010192138c1a98edd233e051c01e902701a2071c0e4829702963b8403882a882970ae403f814b0aa218b20a3c101019200f481380d10fa63b742718023038e0d5c1a9854d0b3e02dc7e88cdb0c5a0a5c0a5410189c60bd4064803d204e034462d8319028e071c1a9854d007a04020a3c03d09c60bd4064831918b6071c1a9902701a204040a38f0a82972a0c39f8248828f0a5c1e88fa304f2336c189410184f218b414b8a830c4e36046e384f31b85032601e902701a2138c1a982ff0192051c0808f3f053a2454238410181a200f481384e305fe03240a38353020211a40a589430af20a5c238414b879e448c24e85f0828f0d4c0108a830c5a051c08084691286197c1e79123224e17c20a3cf3f1db642c414e8ef510b5036e30186588193138c1a982ff0042007c01e902701a2036c79f8085011217bc14e8ef500fe051c23480c90c261e94448889b0491051e14e84af1f2e051c0a8889104920e1439f40db89c60d4c18082ff004200f481380d10202015423486c70b5e036c0c882910256038c90b8d59057201fc2a583d702960e145508dee870b0ae412488e90a423852124c3c11be5052e0a58a828323064432f8d1f0a95036e080862d1506))) (q (q (ReplayFast.packedGroup 6 0xc047828fbb03b6071c19280550e72015c23492590582096411d42c18582025c7fa8610864b05fc1928f051f760d8456d84bb0c9e11a225dc30103b603940bf8f4b05e632c425d432582fe3c1420e90311f961dc420e85b30b9a0a5a0bfc2f31f76479c1a985c5064a3eec8f382f302fe007c64484bb89762a1a0bfc41d02fd0c967dd8f05064a172411b8b631f763c142e8c21b117508de798907700fa308411b45c99f760d4c8f382f30b8b06240cb8193203204bc30882b881d7002c07545bf8a9a217c2a845a3915a209a2d0c0cd110116463bc80088b1f173c01544938e96124c5b345778aee145c28e88628aef218429488648acf309c6cc81ff1bb915060fa8095038114ee12e8c73047114860438f7a8a0b17142e488f489ef459450444dd8c062a02269c4251d1501ee11c807a83cf10a40f344bf81a640d225ec4f71de61e52259c01f19c9127676a80ec87270e4c3e843fd9ca639c427a8d9687df12fc4ae43dd8a4a2a0a1e0cd5d1aea07f443840ab8a9a1fe448a86b4813b3174055809d17590e4e00f8e1910250e3e4178cdb00e215321c2c26d1415051e28e814685e3482c17843558832126455b91810e221b0c354838f0f910be620f86092046052417c82d524b21c648a24339967205b217cd03d05f10a8615084e485eb16ec8db42e5879e2bfa164c9471f5d09fe2758a8c84ef063c64042278aea436a0d7c01d0a762b0a0ccd0bb19a232f46ac403991b600e453481990022091c53781af0a520d5201cc199035e091c537801114e622344c088db04da09dc538803901a21f4c1f58226807300e4535824714de066400888db04da29cc13b8a710b9615640d78a2b14322b2420185351bbe39dc4868c6f0c7615fa113c199002206bc5158a5b06ce29cc1238a6f149a047413f8af68333223450281af1456066451e82c914d20bb44c0824714de405485d855506ca236c294826d0b221d1437381d30d0e089c5e542c9872626020ccc98103320e4c5344199835e28ac0cc8a1905d2091c537852709aa29cc0d78247080629bc5158ac9130227b42e182b50c8e155480a854b05723e3c70f41998332091c2f84199930206bc3228039033229aa0d7c1af11b50a6692d91c304a32d4c008424f8d2e1aa412841af835e091c53785350a5228648cf8a6883ab1bac8e141af94e6091c5378981035e004444680cd0a7229a20d7c03914d607542aa8577048e29bc4c0888d140a033403c8b95043e29a446d823b03a609b48bc81ae848f260401c8a6b048e4624502424983c608642b58b7f072e462427190fd18b6092453b42478022091c50c85eb14e2000414c8a3d049e22340058a68853317ac14c8a6909f6223214cc5eb14e200e453581e91119091e008824714d2133c4c0803914d629cc2f58a710b6e00047ae82990a0a1bec0e982e10d861b5c1648a2b05ca2232164c38d22fa2b1c0f48a3c848f00e45358981003a0b241238a4c8593482c51e84e305c229cc32a8384807300e41648a7111b614742f58a6e8593148446d403989da29cc01c8a7122ba1be474789ed238615545028981202a18b20eaca05202a260201cca730bd629bc01c8cad13d900e638a8605007228f42f58a6f14e626044f681d514d20b2450c8b131456033444642c994e617ac5378039147a27b40ea8a690e2a18142ad84ed1302007427182f518b616444468a0505922b740a28ccf123e3e8c6268d4e83ab0ad438a86050e221b0c4c0868b0f92471c0e982e1111a0754515403994e617ac53789ed195a1c4c36280391432482c5348b2711b500e638a86050e261b142ad8339162629a45159153149a00e446d4339899a156c38887130e2a1b0c36286050f9232cc19c858e8727336450243858bd629c21aaca2b070a0d5444643858ab229ca1aac355099e236c13685910dce1b0c36b84db0a820b841b386f286ab28f467c82ed0d822c1c3698a5b140a16ac539431384e61a52183ce5f20c90aee2ab83ae85230bf47dd83f3087e0eb420f807b0e1a12ca126c9670296159a122d135114906e60e7823c832310fc22385b108422d54339415794ca055c52b404980922a320abc355146904ce3db830680db06e4425806d02ae2134189884502660f040abc49d02ae1734036841d0372212c427819110760f8c1228845241620e40cc88470b7e188c24584911b7e1194420905117c1066614a8ebe832301b40ab81b91096213c7dd9153107221141f3824482af01b40dc884b02ae0f642f6884307ce0f8c41c883b05fa392a0abc84f107e01b40dc884b02ae211490585ed0332210c606884682af20ac03681b91096213c0ab88470726487442e817585c2415a0abc1b9109620ac294884f107e17042e585ed0f6a3bbc2aa8b3f0022263c284406d82ae2114189884d0bda055c422883d00da20ec17681b91096213c42183e3243a211c148883682af064441c81751056055c427824d108606e4425883704da206c1fe874082af17b40ab41918322055a0bac1570372212c0ba88390323213c068838482eb14d441541578372212c42681570a6620aa0abc06d109a06e4425884f02ea0aea036c3c100da0e14427406d878220f40ab8845032220e424e81b91096213c03691330aaa15642488011228e21020c8c1b91096055c42283c1109e20ac29483ef0bda210c13681911082) (ReplayFast.packedGroup 6 0x2a431684d5013610fc3e88fa5021203dc4fd410999a242ea07bc5d3002e00c405484d5009a18b404d843f1f4a1f44668854b0aaa2bac27c8aef006700c45a285d30065026e211841f084207ac012403383d217c2018c0a9006228f400b869b0c5a13540d2803313560d3c58a918913f500c600b803101363be4578409b8062005c054862d09aa026c1a78b0f13f626948c4817a81370a0c018408b93fa25e41fd8a28806302a4512808b0a5600c2045c0170c5a13541a789fb134e022c8c48b10806300d417483df0bb606940de86fb0e021c0c22486c30d0e19f435e82e322320e541ce834d145e0eec04d803100d63fec18e40338a56106a00bc033002e27a400b8b450c5a0bd407b856f12e600e45a2862d015219144f58b25034201b200bc039168a0bd407b862d082a005c01980a9144e03dc5a28139002e18b417a856f015240245144017968a18b417a80f70ade00cc0548017082e191410f810902723a3437c8e8f142a327220bc0171d1a1be47478a15168a18b417a80f70ade105409c9009139d1056084822307f10426157828707f1005e2de80f705ea00cc00b8109138a14941f189df0d5504265a2862d03d2270c4e384bb0a260ad44e08746802f2d1407b80330c5a0fec2de85d90df2292c00b8a5881ef00cc50089e1140a2d1417a8033015218b407b8109168a13542e9899f03d20402084c5d30c8a0a7441b8109180103de74686f91d1e285434f8b450a260694170901b106e068492e80f701ba40fc57c42f5806602a420a852d05ea24845a280a912f21494289862d082e087c1fd84331d1a1bec34b84110df216ec26b8281055e28a421b803888672cac8c48b2c882f02a429688fc85eb1494296851305ea105c30388fe882f240417ac2f505da105c3168b4507f6181c176843311da48f45a644178e7a22fa17ac62d147a105c74686f91d1e24cc21982f5137d10ce316918909d5105e59d8b3d231226e220ac03303790bd64ca8a15137106f6054862d168a00e425581bd13fa289c1fd8a2905ea0a4e1b290ba837b490c2eb86f91d1e2bc451c89e7142a2922019c62d09b214640458033127e06f41498f5d0df23a3c57884eb12f627fc14c89e68527136428c862d011600cc49f8b88837b2a3c58c8a48811706941768a49147a445437c8e8f0c5a2d144f382b506d625ec51d83fb13fd00ce28c84d900660bb45204033815213540198b17166900ce0198abb15e214b447a40338ede1d6c5208af1011614b478b8ae10df61be436186970cc210cc21a80330b52105c20a8ee7052644bc0de85fc8a332d1400a8fdb1e8a0b840d2898489b302a45a284d9002a25e226cc039066e02a426c8a37168a02a428c862d02f62cac5588513056a1d1c2488b2907f62ba20bdc0a90c5a2d1478b86fb0df21c0c3548e8f0d7a161c55a87850f0e17145598491168243545579047146246842b2817b0eb117161fd8a948b0f3c5c37c8e8f168a02a431682b506d628a41fd89fc8a3326dc4c982b5091e122c24889b1084a408c4cd44d9815225e4316893f007202a451b8b891eba1be474784d90922146492444d993ca0ad478791c30916155426c901515d915be4938149159e196a25dc41f124e333c3af42f985f240fa255c97b15e225e21d3cb97074d116615c89871bdd04ce83a802480bf07ac0ed404d864a005681880491e0a0054015805f02660a7422c89870f9a302c02688e888b30ae414e8dee8267107421f80e7002a3c1402b82d31f9216bc1558f4b20b1017e02c805f015a05a2015cfdb1e0a40c420e85cd24020b4c07380150092009402b8d31039e2c342728132802b3c1420e8b512062039c0b080150b9a3f6c23382d3004a34c40dc4015a0620584073841d002a173c7e3802b051607240dc429b8c5a283a015c5cf1e0a00ac6674015802a3f6a13ac0bf1255005613a801500922a2c00e8eea84eb3c1414d4015a06205840738f050092107422c827504e6426402f82950bd6002c2f78599095618b42a6821d0a96334400a44ab852a23945ee822f03b62df40e485cf10da12ac15c873f1be5005601282d9043e2e5c1c089fb02b602145e9805f002911668188161047e039c02780250bd6012478280eb1f5d0b0604a912111890a164a889b483b32e040f08ad080ab0e8c11e404980aa2c84024404f9eee08fa024c0490bde0b0402a829d03b20c942f790311fb60bcc02a8fbb07f208745bf817f0aa20f44757912708aa08ea024cfdb00920b0402a82f3083a013c142844107f2039c5078ccf0436015c436845506250a161608049112e013e7dd8b450c5a0fe410e8b7f0ade07ac2cc90c3009d01261608fdb05e60c041708fbb083a0c9422080e7004a00e40248a0714f6333c316828503d5012613f8459141e2a0c51a8ccf07c60a1438e817f0091116631681a503d60fec5044325968a225a160c0550cf1096615a922c80ab01547ed41eb804605fa02ac05505e63c147dd82590bd63c4410e8b7f0b7e22ec2b785991352072411d8b5d052e1ce4650845903d509661798f1100aa0bcc7828fbb043a2dfc2a885bf06fe26a42e78586846f076c0bfc21d0b7d015602a82f302fe15cc782888082ff0bcc7884057804a333c60340559e0a3eec0bf8f4b00aa015c33f823680af015481882f31e0a3eec2e8867280ab40c40bf8f4b05e6)) (q (ReplayFast.packedGroup 6 0x1bc01880f70f5204541c3909516f50456018811481ef00c4037810702863ab4030807301da0e241c383d123921dfc18d816502f60a9c5db85cb0ede07dc08e80f682f701840328c5918ae1784628414380c6018403292670c96087c61d4107806201cc0838115a39205b2083c03100c2019c1f4806518a60a946348141043e01bc2f5811480e701bc018806700c201940398c5307d20a9410f814118d217ac083811580c2019c0328c531f8a12bc63d8c790bc200d440a410780620fa4033806100de019462982a5028a050410d82a701123354033806107d218c4625891b020e12a461c8c7910aa045479f8baa80e701bc018807302860f3c0bd8389063605a403785eb02130e74084831c82f72f2c66c837d046d050e1c380ed979607ac66c81da80e7018c03080650c62472461d821f070d01be018875702920fec037814907d2018c03280611876086c10b80ed207605241f4816900c601940308c3b0436085c1f581432352496403941438c2a0dec76540ed829205a41b883750c2a01bc039887703162e8c04b85cd1e3e12cc88f4073a07635e4076406f805600ce0b487290316294a018c5eb00f200c40378035006628140338061037a1a140f4403580c6019c40187f50f8600d4807802b0d0a45243ea4033806600c4037807300f200e40318065023642ec10f83a10a9a33ac15688c7173a339c25b8cec8237019c0c687bb0b4a1efa037c06300ce1ff440a87ef2042124435787171e561e4a018c03300f2046c0a180310f8220540bd8a1f07be01bc0d8c2b50f2505ee019811b00f2050c01887a3006601e41fd83eb00ae10ac0bd848680df01e40a1807300c6019c0328d0119d633dc119823104be01bc0d883cf155101be1a6806f056d00c603c803100f207c41f1879883e3018c03380651a0233ac118808f19e234242c48d0682870e844d98f6e80630fec0d8848b0efe019c03280310f7e1e1c2e182b5217900c680780310d0a45a43c8411b80ce01943fe8803140a0fec1ca87fa806717ac019811b029228140a181f1029201e41b641f180e6152c2a8821d19a61c6a08dc5eb00f2019c030811b140a06f434287a303d30e643cc41bd8f3a1a9c031806720421dfa08dc0330bd601e403381412176046c24584af07ae12a40158131063a05fc0c6880f0fde1f3c92390e305ea49043b7418d80c6019c030839900621a1459b87ec82ff018c0338061102a1fd43ea8399202642aa098c0630f7a1fec3fe880308ea1fa208dc0330bd6018c033806502361fec3fe88030fd240b42ac86dd0d221abc3ed9003005628f208dc07900c6019c030831d02121734015811b102a1fd43ea83992026400a08dc11b0fda00c43f7411b80c6019c032902109221ab46db86890daa08cc15382a50436403c1158cd50dfe13a201ac06300ce018440a87f50fce0e648098f66806717ac03c864b00660e7418e803507120c6c084c77f0212019c030839900621a1435387de8213018c3f7879302361f8201ac31d02920d32019c0330466192c2f583a102be05840398079042200d40848149028611fc38d838106fe15340e48ec9199248bc2ee876f1322421492781310ce2420422c4109806a00cc119821103a6192c2f5815f02c201cc03c817f0efe192c0c681090f3d06360c68ead0b9a327c2358c3701261a0a084c18d03d63ab4119864b0bd60e8403281090ede172c30d845d06b224240f4410983a63264084879882ff01e40f5816100e605040a2865919a200943b7844306361dfc0bf81090eb905fe031878f0f9646143f5410980ce018426690ff05da1f3c3e283550f8d00d601982330422192c2f5807300f21ef43fe88030fee00d43f481eb140a05040a28659004a1dbc18d83550fb500d60a48a04806717ac01980d7006a281206bc0730282087c3158659180500d6019864b0bd60e8403c80d7006a17ac1d088f90211035e01984e50c9617ac1d0815f0746035c011802107020b640ad817f011e45dc30f81f1032a0b8a0bfc5eb121a08e206bc0330c9617ac1d08079006b00d411c80d70e3631bc1c140d780e601e40bf8b7f02860dfc6648eae806b057c10e8231043200947a88e9701ae16cc2e585dd03ee25a4474922c8067192c2f5816100f20e7418e834d063a019c03081491cfe0e2456981bd063600cc342900f07362914176880680671a9c3698033006a1f7a1cec06700ca1fec3fe8803072b40b436a871524b61e321b6c31d069b1e8c3d080310efd0c7603387c10f861efc2d287bb02921e6217ac7b10f721e9c3d98031143d0b8e5e488d083d344ac5fa8ccd1b7506f6222903f08420e220bdd1e70742042616a835881ef313c64384f518e100d680687ea8067018c03390031d021f12018c06700c201948158398802f13545a2862d0152005c01880f7006a026c21f82e10fa23e940d2810913f614ac0bd83df0bb61bec38186870d7a0e742608069033605b401980e90bf105ee26a80170c5a00d401880a9013610fc7d287d10212281201ac0f7168a00c400b80a9006a265c4d585bd0a560ba42eb81a50e02274430281e913a613fc4618594806b03dc018801712e62d1426a85bd02f600d41a789af03d20ad44d685130e8d05ee2458b4502f627ec3d589ae82f714ac2eb86fb0e021c0c36186870cfa1af41b6898c81ef02a44bc8031002e) (ReplayFast.packedGroup 6 0x42842aa901514ca005c31e85d70e0a19b437c8e8f0d560f6454d82b51e560b2c2458eec84eb336450140778aa216fc16a837d00ee13a2137c2eb036109461b08363006e0c7c18542499182272a11bc29120b908ce00f8223050e05ec58f91d4845714e44a940ed818603b210bc51107b908462818f4700460cc20f8cad70ab62b520d8c1b10bda07c20e1c491038507c651188d113c6170c15a81b112ee27ec44181f1143615c4107c2990a521c543028d8f04a23c720f8c1b10bd6033466c8a1f012e00440f0c26d0b2500c666c80308387104c39641bd8bfe083a0d8c883037a25dc4fd8cd9144206c41a741bd8c5a288204bc097007106d611182a88057087c015403d803a00f40cc84e28363286c0c0c5ef002d05ee14387ac829b201446841379cd239e42378d0a826b3a4c2b641178bea2944075c14d0e69016e0c49094807b003c14d401b9102003e00d803d001e16c42d7828909c609143e984e71f4e3f22007c1b116de00f400d85ef00b60f241f884af084a003c24385eb02a20a7c3e980eb00ba326c036405b803a06c401e81af12e22dbc00d8a9d07a6045a01ec01b0bde06c40f8805b026a00f4488811787ae17ac14f84710e922a0a01ec1b10bde12a400e828909c618b40338cd1014206f200dc1b1007a07c400d403d8bd600f4752817b1dad00f608b85eb031617bc09b8ed1095e06d41e9800b007a0d8209bc117031617bc252817b17ca06d42cf81af1399045e0c585ef085e12a40da85eb02f5006e0d885ef003612a408b87d3051210b40a88b6f10f104d6887850b07ae244208bc1b10bde006c2548019085e0ccc08b813505ca0f5c784859f090e3ad40a884e50632070c8428848826b17bc254811718fe37c202dc5ef07a624442d782890fa6138c7718c0e803706c42f5801b007a187c75a805b04760a5c1e9845b035e3e3472d859e80b72eec2f5803d0c5a0a5c02d8a83139a11c200dc1810bd6007414b89bb003604d409b82730422070c31f8ebc830317ac31688e481db060407641b183c200740d881af03e508462bd8612836307840d785eb036107c600e81f309c60074847825d0552336c169826083c3138c00e81e103d347cc57a41e18bd617bc31682970f5d06f62f5889683630a5c3168d81150627dc0f088e4831b00642f9836e82ff35ec7418d39189905ee41183eb0c7d05ae6ac821f0aa21f4c87e41658e2a181478e414d92322d9201ac0350801050e2718131800a139208dc5ef020104562d089748213174c08040018002053207bc001093503b60008f488103000404040c18aa62812055c9dd04da232a04bca13230d01ce636853a80df1734213846680cf247c882406585d22e3a031c59119a901863988de2806b00d40ff820b1b4100d64ea8de280570dcc877400d8bde052400489271d26196a000c0010e8600ac37d8e850019000601586fb001a3a1401a800d00561bec3cb879300023a343c54035801a00ac37d8533102e3d743cb402b8eae00ac3b0800d168a1d343548108805700d43a6868700de00ac031806107f6155c3ae80650e750186031868700c21e7c032879880c300d4031806700de1d3400685d300c2075c168807301561ccc108871b094208bc10c8233093e131c261809702da05a4060847d1f6a318a055d1b1001901ce218874d00e601bc0068249081a1dba031c0ab0e9900ae3548431005500d6218874d00c602ac01a406380ce018c35490030e9a1a1c037800d158e03b403280f680e71d343ab80730df23a3c037821f001a174c02687650efe16ec86f82b50ea50426037806300ce00541fd876508ee1da2083c2bb226d01ce039874d0d521d74055802a81ef1eec1fd8798815701bc5a7875680e701cc3a6806700c61aa43b09003071a02ac076c06f001a139456387eb07f61e7a055c38d0d5201bc3b6802b0aae1d5a039c68700ca1aa43cd802b00de1d3c1fd873680df18b40064001801a16e43b78f5d00de24fc000406f801a16dc00685d70b720004400876e80cb019c0309040806b1aa4015c06300ce00aa018c21f080a02aa015c76120061da2006c7330ef617b43a6875700de00c400685eb00560194611803480cb17ac015806300c201940428093028230ec6d6816b043e069c1c591a905aa0f0c3204035806201bc00685eb0056018c0308065006a30ec6238dad02d6087c10b808f1db2312462082bf20b2193461e8c9f186a178422687e6806b00c40308065006a0a9462a40358ef2003406680350896076c5864035828a00c4037800d0a2a05141f685eb00560e7c1468d1d16ea09d48778b7b011e0a9c76c8a61063647ec08685cb0bba1dbc0fb87ff0afa01b2015c0cd00ce018403285010752314c1f482e12176086c10b81410766000c2a28c6918f63aac63c85e1102a20443dc8809201a133c293904e801b00c40308067001a0194629821b043e0fa41d98c69028201bc01a848b0bd612bc2548131079200ac18e8c7702fe0f8c0d84035801a019c030803118f20194629821b043e0fa41d98c69054e01cc2f58035123609ba01ac06f0d2600d408d82b50f190036039810f00de00c4006806300c23ab4076821f24ce499473f8389070e0dbc01080930636043407b8c41188e30fc622827b186903de037810881db01bc018862901da499c1c4836f06360422039c10700e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2c54840778016262a02fc00b11c901060058a91051a09fa00bccfb1c6e11bc715400d883e0182005c09b008218b400684e51812174c14b8d81001613da006c017140e002e5a2862d0016017c272800d19b202a403f8f7300ed01fe66c8fa105fe2de47ba838e801b174c5a2862d00be3364006406584ba07cc07a8ca680bf05dc0058b450c5a019402f83fb00562e6c85d901522463ab42cd835880bf087c877862b07f6017a032c5d30082215c00b807301360a5c53a8fad03e22b5470d876b0d1d002e0328b45008218b42e98cd90016041c74987f90a9a099c66d404180fe067408d819d00fe005c020862d020224fc0844101833a01fc0ee807f002e04043168ac70432078c2b58a7704ba343453685ad0ebe281a10cc19d0431040600b807f140e18b41108227033a01fc00b80410136174c0ee82970202078c2b583f504ba167c5b58bdc8443021c048822111910676316819d049e08bc85d424f8c5a06748c4821f049e005c03f8faf16160fec447424f847a18b2117c377199e2d2a10cc07f0211067600b807f140d041e79484e480ff174c14b809b00fe06c429b8e1480ff01fc04d85d3233e251c0838297033a2832083c62d199e041c04d85d3052e26240cec5331c2901fe31684e503c63dcc271839705aa13940f181c7004a15ac10c822f0b3e0e7c750819d00fd07ae16681b082ef005c4c140a982923e82006c00d0be1026e45b862d013621a466c88ce8137005c46e4069897e189200bc069002e02a40bb809b0c59005e03480a902ee1354032862d002e2d1402485ef087e0b841fc924303d608742b7823d03a642a4506423d8472129c11e413587c62832034c0170bde2e2403480a9146e04d4034862d168a05dc0548f5d0df61aa412783fb217601841b28fd72006126409c81ad144d093e034824e826b01a40bb80170c5a17bc0548ab1165a2cc48518555202a2ba2034c1770c5a005c2f78135202a155412a827500d21c0437c86051d1e29148c98a49058636f212ac27515e104d600b85ef09aa095409a8a9684eb005c2f78b8884ab005c2f78b191419093e05489fc847f0bdc5514237890201820f4c72900c105de00b84d50237174c08d4135826a0b3c2928b42826b174c14b82b902ee2842006c00d026901ee03d823e836b44f403041ad8e3242ec8178ead0e4906966ff8df908de33ca0cacf0310e50646095805c82c32f0c2378c1481cf2ecc5da4099832a0d6c0d8407185fa026480d829500e1037e15c811712162504550848d1b2501c60388c830cc9026603886650b5a177c038905d04aa17ac82d8fbb0cca10842d885ad05fa04ac38788810322182c308809905b901c665a807105720a5c3858dee80e3416c06f80e702c20bf41fb8445076e108c22181a500f200245b4817b00e22dca0d2c16d237a2da411188c682c3037c073905b157a0bf40118161237a088c1c7817a82c301e40b0817b0011039e06f82fd20363d6c82e83f316f2039c1d3845502f5037e82d82fd01be417411b843f0c1a108c4ed40dfa0b63eec2548b450cf6037c14e85a3036634aa06fd05d16c6183443e40d9881e11ca045c3ab078e488a034cf5d157e175a032c0410362174c0da806901520c3403282eb03d101960da89e70ba606c40208069049e06d4054830d053a005c15a8065144a379c48f8ef50bde13ac20383e11bf501a60da81b1008201a405480d9011625ca06cc0a912f62f8c4bc4069836a18b40208b45036201a4071852b0152093c7ae86fb0df21a5c7478283238601942aa81a516fe405450480d905162072045c1b10a5616f451b80df149101a600b8b45035a14ac316829120fa05b403482830b7a175c37d8697053609d493f808a8537005c2f7852b0b7a175c37d868700ca289427e8a4485070a0c4f3429192e616f4054897912f609d629580de836b010400b8b450c5a09d407481b484eb0104054827512f209d40d880410a56093c7ae86f90d3e02a45a2862d002a27940368a270abe022a13ac1b1008214ac1278f5d0df61c043028687002e0ba431685ef15e613aa127c041015206c429585db0df61c043438605002e14ac31685ef146e2fcc27541e9853a37f20dacf03197206b480d85f707461c240b385511932132c111847a8083260c44789ef036a18b40d881e90a62281c1fd80410a3e46245c94041856a005424780410bde13aa0f4c1b5002a490c31681e9056a29f20f4c5d70df23a3c5038a4f07f629f403084991e1d06d60d885d30c5a28fc1928983140e0fec0da80610df6093c34b86e3145906d678b8d82833b0b44271894903d205446678e9e830306744c7411d836a33fa030c11d036206042f58a6311b209b429a85ed00720f9c0308e6e823b09d452e818101a2292c4f58a67056a06042f58a63052200e4254811d051e39e4718858d030a378213ac27513d50a462f6818084eb09d44bf428d8ab2004213ac27514c6236453381650aaa156432f8a0282cb05948e1427b9eaa419c8f742758bd60602064c5170191092628d81b0830309240c08a650c5a222c13a8a5c84930604532862d0492222c09a89c8830329940c0824994ca18b4124897f0b06280a124ca6314ba09ec1248a650a4a18f42eb8a670df23a3c13688ef23861554146427b94ca29742928a5d04f60402146d015120509ee5328a670c7a) (ReplayFast.packedGroup 6 0x33a20d8cbc108de2f3a0d2c00b0bda03ac45081a50fc6007c0658c9883532f540ac8d3a834b002c2f680eb11421b2c0298c75046d01a60348c8483470b7c08081a881d717ac005407781d6002e005807681d717ac0d881a3038603ac0a888e302922e2a075c1a3038606940d884ad06ae01c44d988b513ae0afc0db8b8b17260ad40fa80ea836f26cc45a82bf11c645e40fa851712c20ad45cc41a5834606dc2f581a503870c0436441b7836217ac56c41b18362070c18081b6838716140d1810708060c0c5c841ad801a11020d1c1a3060206b40d881b794ea147446e41b18a52144446f41ad87fe29e44718517150106960d2851d0a2e2b520d2c8e30a2223ca0d1c5ed03450546124815111c5068e113824902a217bc4714051866e01420d0c33f0361063619e81b083070d040d84175868e06c20adc34b036105661a181b082a3148c0d841498a5e06c208ec3450361046e1a481b082130f9c0d841078a6a06c2080c527036103de23684ae815311b40ad40a388da0562030c48300c102862428060813b121c030409b86f2018203fc47900c101a60a8806080bf05240304047885a0182020c42500c100f621480688063024431d401b87aa084200cc26901390056091909a801f13b4126400b801609fc080800f002a0402005c1010032041c01880610b0a006c005805f002a026c008804120f616d200cc07f0b0a006c0058101002a006400840318062041c01e8b4f020100f60808011008e00c4083807f0b0a006c00583250456149c0d281b10136028408485c1082200f2050c1e50be1011e018810700fe006c0058227042e011c00885390649011e1bc8b4f044214040238aca806311b41c680a100620402050c10100fe089c2ad801b0016085c083811b00be005404d82190022068c90e8601170e40141f183db07ca060c12580f680bf041c03f85850036002c00a80110082133c0db81b1009204245978061006204741134031820e017c0ba807f0036002c2c28031036e06c402481090b820054008907b0319017e03f801b0016041c04d80150022161401881b7036202840f2803907c62b1402f40a1813604242e08411064a00f626785ab0db21b543678715050218bc82f40318aaa4054020401b80fe006c080803d04fe00c400a801104fe041c00e81af09c60424050920d00c1028616881a10ec500f601e81008063089c08085850062004402f81470151006e066832480330c9483d822a801f0c9403f80190bde00e400d809b01460284030800f055a04e48c280a8801f006405180a100c217bc00d809b0b2200e4008800f0016133c03f844b0152170c15a81c304d60a0409c822c814700642f785910022003c00584cf00fe0d94051836f05b2122c32590e305560ab411385af089602a48b885c3126d005610f801504fe006419290bb202a0ab41e8814117ca430c68f4015864a06b41498014835b1b9c66c800b043e134478e805e802b33640f180610d5201fc8e28109002a026c801813902f606b40ed8b1c83c70fec19241b78a4e01fc87386e51d1e470c05441a580e206c465a87d883430524192418d899e136c87b86c106ca3a3c81b9018823b107c0c682b10a2210fc17082f3199e37dc30086c109161b4c80c836521e20474008418da04a2e1a0aac7f3031a13bc0aa419d9b2629420c6cd9109e239620c4cdc919de11bc6e7415786b20cec0d840db897a06c2041c7230361013669180831a2213cc528402b8e1e07aa00cc019005617bc00d402b803201342f780190056247c77a806701b601f41fd90bb1ffe0e0a06dc019123e06240158313179621b415185510e5200f41e2402b80560c9200cc18d064a0fec0c4818d03c6089c0ab83af0016133411c8273003217bc158855110da4254756887b01b506360c48157047209cc00c85ef0022003c0c6819d08720184436891f212a0a5c13b8c2f10f6333c169920903e206920cec86d212a0a8c0cb8acc831b06240ab823904e617bc0c6886d00ce16c4151836f091106362f781890562003c008800b099e036c0ab85970471036e14080db00fd05ae1ef81b082af00640c485ef0562055c0b5807f03c6089c00581d3099a086401c84df064a1b041fd8e8f146201820abc00f064a055c0a48f3c82af00640e98011001e002c03081570272026c0838413129d055e0c48157055d05de1448bae82af003c14381da81b701840ce8177045e1cb200cc019031217bc06d83251b5a43bc13b859d02ad06260c48231054a036c0b483248313087c007821b03b6053c14b896900bd036e0c490950202036c192416381e2094206dc16304be0c4c11c803d01b5058e2f7818902c63bd40db4163923e18520abc02b031a2b2a06dc15f1e79006e00d83248067008c06d401b802a006c03c8101003212a41b785011e36013c11f401b8202041c00a801b0016091c00884cf021208bc0ab814919260be4872803300ce058c036829d055a068469390c1058634620abc01100c2067420c83671fb20a04030801102ae01fc08386ad0d5e17041b386d50e2e179c83f8546803713ec00d400b801629ea117c00b0925055e0058156844f002c54142218016227a10cc00b196d07c600582e6833b002c33d417780160bba08dc00b0eed04260058a56820f002c51a41018016283a054c00b13ed026e0058a4680ff)) (q (ReplayFast.packedGroup 6 0x316c6518360818b075c45b40a783b6077476a830b038e43bc0774081841601546cd8067801607147c98c6d0b9641d462d405580960d8a01fcf931b2d00b6169920f0066450a00ac01500aa019c01f86bb0c0a002c15a9207027e00b42f589f504da041c2ca402d801617ac068802d13ea27bc4f8855b1e3900fe00580670b9a058401f84b909161244020846480cf3cdc0b0805502620ad44f48495082212e435b86b90d2e1a8c21a8907061e0b840ab402da04e0ca4130802c80c32da42c84055802a38b201fc0151c1e00fc0918187168e07e201fc03f002a031c0b08e0f1c5a04c47cc84b500aa38b490381b51c1e01b40928e6d24c2175422d82e1013101562458491036a481c916403f802a058401f887f0b860ad4378403f891612d47078a1d00a9005606381611c1e019c0c9857b212a098c065801516a2049437b8868802b383c77a8015057215ec13382630482247c0c98c21212a03cc158803f0102018424590590502125c43f40818db60aba030c04100c100fe25a849101ee34146a18cab1bba36646dc8e7502e2029c7cd80c5007e06fc3218f430ac60202065ce0f00ce3bd400a857b04c6247c0c9909505720ac4063816101a604940658167096a04e402f849104d603dc2b388cc8197383c03382b90326034c092857b04c6425437b88d480cf0584063806701f6032c0058139056212d415c891f13ce017c24881b106d6150c3888a390d52173406c84648197063c8008139056212d414780cb021e0ae448f82bf00be09041318491036209ac6558cdf1b3236e407e81bf037a18ca065c4b500da04448e4909d0196017a088c06d1a8205d466e40fb80ce0ac40b0828f001609c40c788890b9a134c2d94067856205840338221051e12d477a8a890572247c08782b110fe340c09d83b1092e337c140845f055d019e15880c702c212d4033806d051e03ec065811115ca0182088c4b50b62010491c8a00819712d424881b1019503ee8e48fdf0509032e6558cdf0222044c6a18923184d019e15880c702c212d4087891f00ce12440d88cdf1a0a0a3c09d4067857212d425190590b620184005891f00ce065c7cb85cd0082119c16c8a86818f07f4707822700da0ae4094865d056203740b0828f040e33746a08173018e340c065805f01dd031e07d80c70a7907f60fe8227821e088614a8e0e840f305c4f38131056507f606e81611c1e01b409481f91c5a04c460b8d41096a0ad41638ddb10fe017c1568169089608c47b8406396d2018a0fdc26b00bd07e69038e2c802738b46ed8d971952309466e86f7002506a670781a91b3608241038bed1f2a0f020d4ce0f03fa07ec0fc8c291f2a377a0bac111195105860d1803882630ad44f3410389161244081411d82a22a0408388de8237002c8bb81f480f701ec098811d02c2046c0d48bc482c339042378cfc823b056c08e8160826304c40ad811d183104c6613811b1c8d01ee0988ae302ea01ea06bc21f1796405431582ad0b32035a10cc14914f201a6005806909c5085e5288ac116ae2d6c30c893a831b3884711818d1821003e0a5800f12c9084613c85f513be06220f8c57911f241ca0f2d22d062a380a0f1c19101b507464fc8a8511ce2a3c3668a368387013c64c409f8b62027a0dcc1051a49035606a91d0836f003411b410581223c62023c047020a469c04e41b1832e03da023c0470fa640ca0d0cb61039607b46a3419587724762045c08b0805062e52884991705050e083810107dd04160d0809c81a724e406981048207017c030407b9a0e39cc2378e64806700cc00540558072096443f4033a06200cc33c4049831603da019c5ed0bd62bf4072841d1e0601240a185cd032a01548d69245020618dc1608fdb00663e5c66883a3037100ce2e6841d1fe20c1c6428033117501560ca80e5083a3c0c2e6832b0362119402a8c850e4d015620e85cd036211940a18afd032a0cac339832d1e06012431b81cf00f63e5c02a8fda80f70214486807a8363107478181b0832b107478180490b9a065401982bd03633f2c39741a9983e11bc61341958092050c2e68fed0e5d012620e8049032a19e20a1c14303520bc20a1c1a90b9a163c0a190308353107478191530b9a3f6c81882fb01ca2bf40d2ca5f0049068e2f6800a834349640304183803e008c01282230a9a15440acc3d111ed04c6618881f178d01de03b8d371a8a05645e8407780ee060c0d08bd680ef2f340ad8d3c80d301a42e582fb0602067c03b8131206101de2e5832f1dc602548904069887a05f2029c00b0bda014c2f581c280a701dc005805300d23c0c33c87dc80ef002c03480770b96141c31c850c80d301dc00585cb083a00342f587dd0cae141c286825d079609947de4053801601dc2e585ed00a601c41a885eb116a01a400685070a1a195c12e83cb1f7901a6029807700160d442f585ed00e222d403485cb16c6098431b9121039e0742034c00b00ee11042e587f080a7068c1e4800b00ee172c2f685eb1142100c02984b101ee0bdc7cb841d206201a483041a3801617b40d187dd0e5e10742f590311d52228431a41a3801617b40d185eb1259068e0d2800b1b7e068c00580770b963a9c2f685eb07260984450810d0b6610f409741a3801617b407581a2834b002c6df8ea70bd6069402981e9035206c40ac8d3508de) (ReplayFast.packedGroup 6 0x29c0d1806d007e0cbc25885af02ae0434184919d10da01ba016c00b016e02e40448085010e008c00f8033034600b40d680dd096202040f4880d02a604ac667800500da3bd40fa801b0ae624bc4b48082810300b40d680e900ba002a03bc1171542242c0aa8d92805b01dc06e800b015a02e401690cd0346025c002406f9e6207940374077801602b405c802d219a022400081a3010a00cc1b48023065e021c220817d02da01d47078581233a0f3402e809f00ed01d6451816b0212229a016c00b005a064403a4077824a037a03ac00b015a00040b680b7009e21ca016c0890046002c05c802d1f4a02b41d48317034600cc197801f011202141b4808700da16043fc8b730396043406f402d801602e40d180ad088e064470783ad012d006e0118b58801701dc075801d04f2006c075802303d6002c91d8033005a036a005c01f00ee01d400e801b0112021c075858116e6002c27281c500f700d443440778036008c0f58075011202147f08fa50066036c0d180bf01660e7c25881b7009e008c6678085010e007c82c886d0fc6088c114407581d6006c04480870b0201d406d80bf1e62008c1988085003e04340fa81a30962045c47483150fc901d6011801b03d600cc7f081152475019e008920703a100b60d18402803703ac025800101120214043802300da068c00d8f250b66073c76492110a1a14246678fbd09ca00b4019857f00ee019c23180f70136100c04040678346021431a816d016602c403a8067137a053203bc0871a8e09e44de8866803703ac0258077013216c40d18089010a028c02080f70036072c0e3850d0a120b740168a430a9201ea00dc04b014600cc03b806d003e000400d850d08ae03bc86c401b811202140d180a3008203dc01985b101d601dc04c9059010e008c1e68c911fc2351c057801b0a9a0c5c03dc85300f502be77a889b0319028e02580eb00ee02240438023065e4844377825d1a8e21ca04cc04b01120214043802309a6189c19792110a0e09747de40778b62012c075800101120214043802300ee026419792110a0e09747de886d0d05026601180010096007c03b81a301d6021402080a90132100c05f80b3009e0024111838e8133021400f80a9034603ac04c8223071e060a04cc04b01120214043857f001214240859099027901de2d8808902ce05a40598075042602641978453024e01ec0204001815e02ec0448001004601dc02783310a0602d401a88b68107238c08488da81030304033407780460224000832f00663b3c19880bd016a021400f850904ba0f347928b091dea336c2a68fe1008202a4862807a800302d405e80af00ee020c000407780ee0a540364077817a02d404c80af0112021c07580010b02012c03682610b6604a406280cb1fc1000600080330102036a000c0eb01323f848a7923b079a0ea404c82d50102036c0198055014e079c8258cd106323b240e481c704f20104228854d08d20c5c04a829508c215ec436811f00ee05b405189d911360002037c2b9128217d410b400583460012033ce45057238b4478826f0e3d00160028ca91c1e03ac03280670442047c07280cf00de078c06284e305a603ca037c06f09c5033e033800501d639bc0a4810714f101be707819101f601bc23386c7060a0c2407a80ce81f7383c0c882d30e0e3e9c83a802501eb09141e682790ded03ce0f180c722850396707803303c639bc083821880cf383c0328ca9000a019c71c8e0f0066078c737803301d6238c0808069028609e43ba8dda80cf03ac47180051c1e32a4033803301d2078c737810100d221ba06cc3d301a700cc19a8f6d084210fa002cca9000a3ec47074005800a3092005c6bf001501be037800a81a3034400540cb8242002a063c2d7001503160cf800a814f1cbc0054081a2ee002a036cebf001501962ee800a80ab1734005404b8b96002a01fc5df001500160058ca91c1e012c02a803f00ca01b40538081000a17ac90580d118de03bc1b08037194615a2002c00b1f5e3b5407783630bba0012040ce0f1f3208d407580812416075c06280e318b60d8a062c00b0bda31840d540a7835235541018d688103002c075890d1c1e0d8c1b082d30bda1774040803306520c2c56580a7023e04a407190951b5a009432587790d061192053c49d0aee06a46b44081810203a414a4081801631bc01b836106c60b4c2ee85ed121a058c565808118c21572040c12901c642546d680250a121de4018857f0152026a036c03f01d609e2032ce0f052a002c01f804b1952383c1b1836105a617ac2ee827900ce01c407480e5087a069201fc03f1bb5015601f8ca900aa002c0258c731ec2172c00f81cd0bd609e40d0836280ab012c6ef80550016172c12e85eb06c60d841699075004a07340f681a110da25d202ac1df18da03d402a8dcb0412019447440559aaa31cc6ae403f80aa00fc0ff8067802a239a02ace0f1f3232a401f81ff00da03a4434403f80aa482c01f808100aa012c1b1836111ce32a421e82f30066383c03385411eda3f54839891f1b3236742f08d8880cf002c03885cb052a039407481a5116d0156134806700aa02046cb81cb047222da040c2051acd015602a8d9703e6002c654804b0b960d84169813280cf01540058ca9010209a402580671b360b2405385eb01a2238c2c48d9d018a))) (q (q (ReplayFast.packedGroup 6 0x18401d81a3008e1cc4201808b196a38644ce800100b6013c20583a50796142c015400f8ac2156c2aa801100da03ac80a8a0c800f000c019830105e6005c220842301d6014c01e803b004a01545bf802d041a071c10a821b0396258c846800f000e26f447388e90296374a007ca51154226f4473814b12aa257c2828e54800f006400b844101d6014c01d842305e60c04012802d0436072c0e380710066003c0034019802e110407580530076108c1798025005a015410d81cb007e06b4019800306a23b040d180de801f258c01e82e102f235b48c889bd11ce238c4748b8707dd001e00b844101d6014c01d842305e60094016805512c6072c0e38b7f007e00f408780330862000c003833503460ce474140078032003c01380510c1e185c003801900d5003e00c80e7001e00bc0618bbe801f2ec407c800e805f00bc070806a805b00b402a8017088203ac029803b007e16c40d68071060200cc00183511d82068c02d88b510da037a016c2f300e2005c0d6844101d6014c01d8423004a01545bf803d0b62000c01b8003034601cc0168c1b00c6019c01a403781d600cc637803680ab005c220842305e603ac029803b004a06b4038800302b2356c2bc405380a6068c03880eb24da0154042908080ab03ac038926d0f120d82029c2f30066000c029401785e600cc0018029002e014e19a81a32391005e37a80168087078c02140479606010a020c125008500fe0918042807b04b4021403180ca010a014c1290085005e00b807105e6482c3338043025201c407581a324d9005e019800300b2036c0218017087a04a405e839f00a60fc40ae81370139005e0218129002e132463340178066016400180da8013375c0468de0800b087c156400381d6068c00180050dbe3a0c6bd8017006215fc004802880632dec10f908917b100a602181a300c2000c075805b000a1b7c096807a8013012c0044017800a2202004c01d1ed1001602580eb000a31bc0188eb2800b010c0308123025248a400180eb025a068c014815f00f2001402d825d029e06041e68ae7018a138c02382ad23ce07bc2628fa7012a494443b80390012062400b8c110416233a004c8e91216123409b8c2b04163782002c04300c204a4001804b01d6048c014815f00f2069c914812d03460024284850d05ba479c1ea8851055a3e5c0508669000a00cc01c89fd006a23a409a803e806b2b7c4674005809603ac28682dd055a0b6c11c91e70142068c00284e306320c1401e80390082015401a88e880ab062400b8adf0b1a238a020c8cf007f2b7c2b3848d121500160d180eb01e203040024029808601840d3804b024604a4914800301d608ec12e82dd0013012c4b74003808603ac001803b0529000e0d1806f0006472401480410012066c4c689730ea225f2014c1a3007e06ca004c1a31301000e0d18981000603ac004804301d6068c096806f000649441b0830f06c60b8402a832710ee04a4091810f005209040dd40558156277c2e0849515f622f2014c0eb04f2263401484951bc100a601483b517fa331464a80a501d900a65ff8cc7192e029401480c306220142004c01504f202ac6ed400381d6068c05e8003012235ec45a800912e90106194804080132dc40044003808604b40378003064e06ea001c0eb00960d7c02a804b04c21bfc06280eb04ba046c001830b073e1542037c1a301d601bc8ca852107960f1c08d850a80df03ac02182790d3a01bc03a81a313120424461407584f201bc7378c25041622da037cbfd1bb6056c6f1406d81d62622030c295008500ee0d1803a80bb010c1a98b008077260401d8872800301c40008e18807712d4074803b00ba00248a2817b1c310176021803b096a00cc781800d0baa03a480d898913460ae40b3812300ba01840388109131a1244717406181d2227202ec7dd0cae084201dc4b500663c0c00685d501d2406c842805d13460ae401d81a7025e3a9c916405d896a3c0c210800902822da415f900119c1016e12e819504ae3cb46a340558a1622bc2ba800280932e1c46f4043814e068c03680eb0092384c2178105008609f470b8055048601746d4806100b638242a7853f173d01860248e13085e041413e80431c2e016c2a5868080bb37140fb8d811226385202dc42f079e06e433b4055885e041413e86531746216a024c04914a200e424a8a848093385402480551c2e13bc2788e030382360202ac1510eaa07c43b3404982a2025463781f51b8a360448984f31c2e07c47014043820a4152020c05508ce11a40248040807f19343d2402d85723bd448f8c4300b631345d0817e80270ae403b4005800a0374009401ba40e2842000c0eb0001002e0118060800300fc016800b015a02e4044808700460174092801b00020cc42c081f502ae48ec8a781c70a9a3bd40448023034601941d483bd1d920c5c03f80768003006c01f800b00ba3bd400f802d064202e405680b70002022404280870046012c0d1816d009e01bc19780430a1215fc0408039245a143c11285b3191203dc04d8b77229e01d43958e1e810305b444d406f82ae0314184401b807e002c00f802d064202b400080850046333c00d804b0b6605b404c90588037002c77a80230ae6333c01680b90112021c198801b02ae24bc8a7403f805a002c05c8001011202140438023003e) (ReplayFast.packedGroup 5 0xad400381e100960f640d18a6900b60f8c516850900f22c3404783a8804f13943318027004600a450340278002198c00f826d001a14a40138b95034600e401482b913fa006c1f18dd113420052014c62b030a035a013c0010a52198c136800d00c225cc13c8975056a05943c08dd10aaa261477a891f0006068c21d898112f210241f18014804713944c1401f803e139446e401f89aa233c45b800d027e233400c81a30072007c2e188b710d2191c0ea83e304d20efc469401f8002003446685c311aa135446788b70202144446f804b0532016c38986a3204e235c2868411092a0c3c22740198aaa156432f4013856a27c2006c00d00322a3c4738a7d0a5226340d1803904da22640098ef5030a247c0228a3708120f8c6ef401391320034547806111ce006453e8529002600444fc8147150a068c50880030b2205bc7b08e33058a24740208bda801b239c54780130022068c508801914fa14a44c6803903a6437436188990dce00341c28a36803301844738a8f002600444fc8147150a284427284e3018a0b4c4c68017835e0c6400580c68027004c4c684e3003a0664508401394222a3c4738a7d131a27e480a821f0aaa3c7437486c516462a145a5828703b608f2006cfaf00f2076c0318185009d002e025907500060344150812f01fe0352004c00102622922003c8dd0f0229d2000c0eb004e01840008009000e00a42234009800203ac5b180232416016c00b8071034600cc00c8009030a243486385731f6e12c41b0880b04b6142c0094009803200040758b632416016c00b8071034600cc027885900fa10247838f0320362fdc3248361210a003417082530af2004c00582b1003e00c401581a3005e00e4004802d033900c647388e300920fba017c1a3040200e46cf802d8346062c25b83fc8057493c01c401f81d615e40d1858b11c6007c68a81d90402493a00fc04d1a35006600080eb16c6008c03880890126247c6378573009e0d74783807c802f000403880eb0066006406c865101a606dc0448093123e31bc18f802b00c22d8c02e801f009e15cc00b807d0152001c783401981d60064013402b81d6009e01d80608033018400083270646000c038920b006203ac0198b6300ba016c2848019004e021c048807d1f6e1f5a013c00116c601c401880eb0afe2fdc10e8a5f1f7a05640064019802e0004038803101d600cc027890d1f6e2a9c097843d14bd005e0008071034603ac80d8363134247e40274001806203ac019806100760004034801700b627cc9084001800203ac01980610076036c0218eb50c3e070a00bc0eb00c200ec018806900b61432000c0eb0066)) (q (ReplayFast.packedGroup 4 0x3c001813f0012001409c805f21aa124435686af0c0a1c5c8c080130032178c2e18f37035e3c744f7400580060ac425a800f000e00340308015055a0aac00280211f5e44d412e85b10b5e0b743e981030026025c08e8aa480070004006800f000e018400e88cd13ce1e044f880030032007c00a8dad00163eba00fc13900be435424886af0e2e17a200ec001096a003c003800d00c2170c00e8015028a004418c8a3f041e235200acee1002900760078007001a01840108faf226a336400587d30d02025c08e8646802b009466a80e3072205dc77a891f1885003e0008007001a262400784d51daa3ebc4fa8a45056a225450681a30072015c008c13903f5003e4fa8011112a29e403088e3000e003400e800b1502137415a800f217e046438985a705021b142e38a0d02a23b740718391028a3132005c00109c60314169830500160c62008c895019a29e2003c011000e139453c4011800e22544c48a0d0052238c00689f500220324540804b002a01e40228b0d21320b7200ac001000e22544c48a0d0052004400688e313ea032454081a314de0ad426a8a45146609ec52a805b204e025c2018014800f0004006801f004e00442ac80070a523c740b289730dce21fc4f386c30a7233e44f2400796661394011800d004e004400f89ef0b86) (q (ReplayFast.packedGroup 2 0x1c443618009111e14a486e8b0509c2224c44282e10466458a004c00700c2138c06282d3002d0016001887f056a0032001c001096a001c006800312f63ca44ba89731f42018c15880108007003c0068003119e006c3c08a090006001c0308005022a002a002c00300360ae4467800f140e14a47194003801a) (ReplayFast.packedGroup 1 0x7581610002003c00381d3001a000c439888110d2221c43f85c3000a1e0444880190bca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29668 : (runProg 6 (evenMask 217) (s29668,get4 s29668 0) p29668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h66 h69 h84 h90 h91 h96 h108 h113 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s29668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4670 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z977,(R (R (R Z5331 u26 26) u29 29) u90 90),Z977,Z977⟩,⟨Z2075,(R Z6837 u116 116),Z2075,Z2075⟩,⟨Z3328,(R Z7749 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R Z5409 u26 26) u90 90),Z1235,Z1235⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z7032 u44 44) u108 108) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3663⟩,⟨⟨Z523,(R (R Z5106 u29 29) u84 84),Z523,Z523⟩,⟨Z1752,(R Z5574 u29 29),Z1752,Z1752⟩,⟨Z2657,Z7383,Z2657,Z2657⟩,Z3862⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5201 u22 22) u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1914,Z5844,Z1914,Z1914⟩,⟨(R Z2876 u127 127),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4314 u29 29) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4745 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R (R Z5361 u26 26) u90 90),Z1064,Z1064⟩,⟨(R u121 Z2117 121),(R (R Z6870 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,(R (R Z7772 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4978 u14 14) u29 29) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1484,(R (R Z5426 u29 29) u91 91),Z1484,Z1484⟩,⟨Z2431,Z7153,Z2431,Z2431⟩,Z3718⟩,⟨⟨Z577,(R Z5139 u84 84),Z577,Z577⟩,⟨Z1793,Z5700,Z1793,Z1793⟩,⟨Z2675,Z7441,Z2675,Z2675⟩,(R Z3978 u84 84)⟩,⟨⟨(R u32 Z777 32),(R (R Z5233 u22 22) u29 29),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1954,(R Z5871 u127 127),Z1954,Z1954⟩,⟨(R u57 Z2939 57),(R (R (R Z7628 u44 44) u108 108) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4407 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4791 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R (R Z5377 u26 26) u90 90),Z1129,Z1129⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6925,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3445,Z7803,Z3445,Z3445⟩⟩,⟨⟨Z386,(R (R Z5065 u22 22) u84 84),Z386,Z386⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5474 u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7220,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3775⟩,⟨⟨Z628,(R (R Z5164 u84 84) u127 127),Z628,Z628⟩,⟨Z1825,Z5761,Z1825,Z1825⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7479 u44 44) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4130 u84 84) u91 91)⟩,⟨⟨(R u1 Z825 1),(R Z5277 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1996 7),Z6764,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),(R Z7688 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4543⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4889,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5393 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2236 u108 108),(R Z6992 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3572,(R Z7832 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1712,(R Z5527 u29 29),Z1712,Z1712⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7287 u44 44) u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3824⟩,⟨⟨Z683,(R Z5184 u84 84),Z683,Z683⟩,⟨(R (R Z1869 u108 108) u116 116),Z5809,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2836,(R Z7522 u28 28),Z2836,Z2836⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z926,(R (R (R (R Z5313 u26 26) u29 29) u90 90) u91 91),Z926,Z926⟩,⟨Z2042,Z6803,Z2042,Z2042⟩,⟨Z3231,(R (R Z7727 u44 44) u108 108),Z3231,Z3231⟩,Z4611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4691 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z986,(R (R (R Z5335 u26 26) u29 29) u90 90),Z986,Z986⟩,⟨Z2080,(R Z6843 u28 28),Z2080,Z2080⟩,⟨Z3339,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4943 u14 14) u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R (R Z5413 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2347 u125 125),Z7048,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3675⟩,⟨⟨(R Z543 u91 91),(R (R Z5111 u29 29) u84 84),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1762 u66 66),(R (R Z5586 u29 29) u127 127),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R Z2661 u113 113) u116 116),Z7391,(R (R Z2661 u113 113) u116 116),(R (R Z2661 u113 113) u116 116)⟩,Z3868⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5205 u22 22) u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1922 u69 69),(R Z5852 u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2885,Z7600,Z2885,Z2885⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4750 u14 14) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1073 u69 69),(R (R Z5365 u26 26) u90 90),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2125 121),(R Z6876 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3412,(R (R Z7783 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z343 7),(R Z5036 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5450 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2448 u127 127),(R (R Z7163 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3735⟩,⟨⟨Z584,(R Z5145 u84 84),Z584,Z584⟩,⟨Z1799,Z5709,Z1799,Z1799⟩,⟨Z2679,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2679,Z2679⟩,Z4014⟩,⟨⟨Z788,(R Z5250 u22 22),Z788,Z788⟩,⟨(R (R Z1974 u110 110) u118 118),Z6720,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4474⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4795 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,Z6931,Z2189,Z2189⟩,⟨Z3498,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5071 u22 22) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5483 u91 91),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u128 Z2500 128),(R Z7248 u28 28),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3782⟩,⟨⟨Z635,(R Z5170 u84 84),Z635,Z635⟩,⟨Z1834,(R Z5788 u127 127),Z1834,Z1834⟩,⟨Z2761,(R (R Z7483 u44 44) u108 108),Z2761,Z2761⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5286 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2012 71),Z6779,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),Z7699,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4562⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),Z247,Z247⟩,⟨Z1182,(R (R Z5397 u26 26) u90 90),Z1182,Z1182⟩,⟨(R Z2240 u108 108),Z7003,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3616,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z479,(R (R (R Z5088 u29 29) u84 84) u91 91),Z479,Z479⟩,⟨Z1724,(R Z5532 u29 29),Z1724,Z1724⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z7300,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z3828⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5188 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1893,Z5817,Z1893,Z1893⟩,⟨Z2850,(R Z7559 u116 116),Z2850,Z2850⟩,(R (R Z4283 u26 26) u90 90)⟩,⟨⟨Z940,(R (R (R Z5318 u26 26) u90 90) u91 91),Z940,Z940⟩,⟨Z2053,Z6809,Z2053,Z2053⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7734 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4623⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4719 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1046 u22 22),(R (R (R (R Z5339 u26 26) u29 29) u90 90) u127 127),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u57 Z2086 57),(R (R Z6852 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,(R (R Z7761 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4947 u14 14) u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5417 u26 26) u90 90) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2404,Z7100,Z2404,Z2404⟩,Z3691⟩,⟨⟨Z547,(R Z5128 u84 84),Z547,Z547⟩,⟨Z1770,Z5667,Z1770,Z1770⟩,⟨Z2667,Z7412,Z2667,Z2667⟩,Z3882⟩,⟨⟨(R u71 Z746 71),(R (R Z5210 u22 22) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1928,Z5860,Z1928,Z1928⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7614 u44 44) u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4355 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4762 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R (R Z5369 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2136,(R Z6881 u116 116),Z2136,Z2136⟩,⟨Z3422,(R (R Z7791 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z363 71),(R Z5042 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R Z5454 u91 91),Z1553,Z1553⟩,⟨(R Z2452 u127 127),(R (R (R Z7168 u44 44) u108 108) u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3754⟩,⟨⟨(R Z595 u108 108),(R Z5151 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1814,(R Z5716 u127 127),Z1814,Z1814⟩,⟨Z2683,(R (R Z7457 u44 44) u108 108),Z2683,Z2683⟩,(R (R (R Z4058 u14 14) u26 26) u90 90)⟩,⟨⟨(R Z805 u96 96),(R Z5260 u22 22),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u7 Z1981 7),Z6730,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),(R (R Z7669 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4487⟩⟩,⟨⟨⟨Z163,(R (R Z4799 u29 29) u91 91),Z163,Z163⟩,⟨(R u7 Z1148 7),(R (R Z5385 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2212 u44 44),Z6973,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3506,Z7822,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),(R Z5491 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),(R (R Z7261 u44 44) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3789⟩,⟨⟨Z644,(R Z5175 u84 84),Z644,Z644⟩,⟨Z1845,Z5794,Z1845,Z1845⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),Z7490,(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,(R (R (R Z4254 u26 26) u90 90) u91 91)⟩,⟨⟨(R Z859 u113 113),(R Z5293 u22 22),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u71 Z2019 71),Z6788,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z7703 u116 116),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩,Z4582⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R Z4920 u14 14) u84 84) u127 127),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1205 u22 22),(R (R Z5401 u26 26) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7019,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3642,(R (R Z7845 u44 44) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z5095 u84 84) u91 91),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1739,(R Z5539 u29 29),Z1739,Z1739⟩,⟨Z2620,Z7348,Z2620,Z2620⟩,Z3833⟩,⟨⟨(R u7 Z707 7),(R (R Z5192 u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1899,Z5823,Z1899,Z1899⟩,⟨Z2857,Z7579,Z2857,Z2857⟩,(R (R Z4297 u26 26) u90 90)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5322 u26 26) u90 90) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2062,Z6815,Z2062,Z2062⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),(R Z7738 u28 28),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4733 u14 14) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R (R Z5356 u26 26) u90 90),Z1053,Z1053⟩,⟨(R u57 Z2095 57),Z6860,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,(R (R Z7766 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4951 u14 14) u26 26) u90 90) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R Z5422 u29 29) u91 91),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨Z2413,(R Z7128 u28 28),Z2413,Z2413⟩,Z3710⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5133 u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1788,Z5695,Z1788,Z1788⟩,⟨Z2671,(R Z7434 u28 28),Z2671,Z2671⟩,Z3895⟩,⟨⟨Z754,(R (R Z5218 u22 22) u91 91),Z754,Z754⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5867 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u128 Z2913 128),Z7624,(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R Z4379 u29 29)⟩⟩,⟨⟨⟨Z88,(R (R Z4787 u26 26) u90 90),Z88,Z88⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5373 u26 26) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6911,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3428,(R Z7796 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5059 u22 22) u29 29) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5467 u91 91),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7197,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3760⟩,⟨⟨Z599,(R Z5157 u84 84),Z599,Z599⟩,⟨Z1819,Z5754,Z1819,Z1819⟩,⟨Z2689,(R (R Z7470 u44 44) u108 108),Z2689,Z2689⟩,(R Z4086 u14 14)⟩,⟨⟨(R Z810 u96 96),(R Z5268 u22 22),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u7 Z1990 7),(R (R Z6744 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7679,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4511 u127 127)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4875 u127 127),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u71 Z1163 71),(R (R (R Z5389 u26 26) u90 90) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2232,Z6981,Z2232,Z2232⟩,⟨Z3525,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1698 65),(R Z5500 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,(R Z7276 u116 116),Z2576,Z2576⟩,Z3805⟩,⟨⟨(R Z650 u69 69),(R Z5180 u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5800,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2827,(R Z7499 u116 116),Z2827,Z2827⟩,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5308 u22 22),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨Z2030,Z6793,Z2030,Z2030⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7716 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4594⟩⟩,⟨⟨⟨Z293,(R (R Z4927 u14 14) u22 22),Z293,Z293⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5405 u26 26) u90 90),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2332,Z7024,Z2332,Z2332⟩,⟨Z3651,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z514,(R (R (R Z5101 u84 84) u91 91) u127 127),Z514,Z514⟩,⟨Z1744,(R (R Z5565 u29 29) u127 127),Z1744,Z1744⟩,⟨Z2634,Z7367,Z2634,Z2634⟩,Z3858⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5197 u22 22) u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1905,(R Z5836 u127 127),Z1905,Z1905⟩,⟨(R Z2872 u127 127),Z7585,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨Z971,(R (R (R (R Z5326 u26 26) u90 90) u91 91) u127 127),Z971,Z971⟩,⟨Z2070,Z6830,Z2070,Z2070⟩,⟨Z3322,(R Z7742 u28 28),Z3322,Z3322⟩,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4671 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,(R (R (R Z5332 u26 26) u29 29) u90 90),Z980,Z980⟩,⟨Z2077,(R Z6839 u28 28),Z2077,Z2077⟩,⟨Z3333,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4940 u14 14) u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1250 57),(R (R Z5410 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7033 u44 44) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3668⟩,⟨⟨Z526,(R (R Z5107 u29 29) u84 84),Z526,Z526⟩,⟨Z1755,(R (R Z5576 u29 29) u127 127),Z1755,Z1755⟩,⟨Z2658,(R (R Z7388 u44 44) u108 108),Z2658,Z2658⟩,Z3863⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5202 u22 22) u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1919 u69 69),(R Z5846 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2877 u127 127),(R (R Z7595 u28 28) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4747 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,(R (R (R Z5362 u26 26) u90 90) u127 127),Z1067,Z1067⟩,⟨(R u121 Z2119 121),(R Z6872 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,(R (R Z7778 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),(R Z4995 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1485,(R (R Z5429 u29 29) u91 91),Z1485,Z1485⟩,⟨Z2432,(R Z7156 u116 116),Z2432,Z2432⟩,Z3719⟩,⟨⟨Z578,(R Z5141 u84 84),Z578,Z578⟩,⟨Z1794,(R Z5701 u127 127),Z1794,Z1794⟩,⟨Z2676,(R Z7442 u116 116),Z2676,Z2676⟩,(R (R Z3986 u26 26) u90 90)⟩,⟨⟨(R u32 Z778 32),(R (R (R Z5234 u22 22) u29 29) u127 127),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1957,(R Z5872 u127 127),Z1957,Z1957⟩,⟨(R u57 Z2940 57),(R Z7630 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4411 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4792 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5378 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6926,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3446,(R Z7806 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5066 u22 22) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5478 u91 91),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u128 Z2488 128),(R (R Z7223 u44 44) u108 108),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3776⟩,⟨⟨Z629,(R Z5165 u84 84),Z629,Z629⟩,⟨Z1828,Z5777,Z1828,Z1828⟩,⟨(R (R Z2741 u54 54) u61 61),Z7480,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4131 u84 84) u91 91)⟩,⟨⟨(R u1 Z827 1),(R Z5280 u22 22),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1997 7),Z6771,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),(R Z7690 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4891,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5394 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2237 u108 108),(R Z6995 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3575,Z7834,Z3575,Z3575⟩⟩,⟨⟨Z467,(R (R (R Z5085 u26 26) u84 84) u90 90),Z467,Z467⟩,⟨Z1715,(R Z5529 u29 29),Z1715,Z1715⟩,⟨(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R (R (R Z7288 u44 44) u108 108) u116 116),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122)⟩,Z3825⟩,⟨⟨Z689,(R Z5185 u84 84),Z689,Z689⟩,⟨(R (R Z1870 u108 108) u116 116),Z5812,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2839,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2839,Z2839⟩,(R (R Z4278 u26 26) u90 90)⟩,⟨⟨Z928,(R (R (R Z5315 u26 26) u90 90) u91 91),Z928,Z928⟩,⟨Z2044,(R Z6804 u116 116),Z2044,Z2044⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7728 u44 44) u108 108) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4702,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z989,(R (R (R Z5336 u26 26) u29 29) u90 90),Z989,Z989⟩,⟨Z2081,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2081,Z2081⟩,⟨Z3341,(R Z7756 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4944 u14 14) u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5414 u26 26) u90 90) u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2401,(R (R Z7049 u44 44) u108 108),Z2401,Z2401⟩,Z3677⟩,⟨⟨(R Z544 u91 91),(R (R Z5112 u29 29) u84 84),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1763 u66 66),Z5656,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R Z2662 u113 113) u116 116),(R (R (R Z7393 u44 44) u108 108) u116 116),(R (R Z2662 u113 113) u116 116),(R (R Z2662 u113 113) u116 116)⟩,Z3875⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5206 u22 22) u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1923 u69 69),Z5854,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2888,(R (R Z7601 u44 44) u108 108),Z2888,Z2888⟩,(R Z4335 u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u69 69),(R (R Z5366 u26 26) u90 90),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2126 121),(R (R Z6878 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,(R Z7785 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z344 7),(R Z5039 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5451 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2449,Z7164,Z2449,Z2449⟩,Z3737⟩,⟨⟨Z586,(R Z5146 u84 84),Z586,Z586⟩,⟨Z1805,Z5712,Z1805,Z1805⟩,⟨Z2680,(R Z7450 u28 28),Z2680,Z2680⟩,Z4030⟩,⟨⟨Z795,(R Z5251 u22 22),Z795,Z795⟩,⟨(R (R Z1975 u110 110) u118 118),Z6725,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7650 u28 28) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4478⟩⟩,⟨⟨⟨Z141,(R (R Z4796 u26 26) u90 90),Z141,Z141⟩,⟨(R u7 Z1143 7),(R (R Z5382 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,Z6940,Z2204,Z2204⟩,⟨Z3500,(R Z7815 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z5486 u91 91),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3784⟩,⟨⟨Z637,(R (R Z5171 u84 84) u127 127),Z637,Z637⟩,⟨Z1837,Z5790,Z1837,Z1837⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z7484 u44 44) u108 108) u116 116),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,(R (R (R Z4189 u22 22) u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5289 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2013 71),Z6780,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z7700,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4567⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z4906 u14 14) u84 84) u91 91),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u32 Z1191 32),(R (R Z5398 u26 26) u90 90),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2241,Z7009,Z2241,Z2241⟩,⟨Z3617,(R (R Z7839 u44 44) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z5092 u84 84) u91 91),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1726,(R Z5533 u29 29),Z1726,Z1726⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7338,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3829⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5189 u84 84) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1894,Z5818,Z1894,Z1894⟩,⟨Z2852,(R (R Z7561 u44 44) u108 108),Z2852,Z2852⟩,(R (R Z4286 u26 26) u90 90)⟩,⟨⟨Z943,(R (R (R Z5319 u26 26) u90 90) u91 91),Z943,Z943⟩,⟨Z2055,Z6811,Z2055,Z2055⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7735 u28 28),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4726 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1049 u29 29),(R (R Z5352 u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2089 57),(R Z6854 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3357,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4948 u14 14) u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R (R Z5419 u29 29) u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2405,(R Z7105 u116 116),Z2405,Z2405⟩,Z3696⟩,⟨⟨Z548,(R Z5130 u84 84),Z548,Z548⟩,⟨Z1771,Z5670,Z1771,Z1771⟩,⟨Z2668,(R Z7413 u28 28),Z2668,Z2668⟩,Z3883⟩,⟨⟨(R u71 Z748 71),(R (R Z5211 u22 22) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,(R Z5861 u127 127),Z1937,Z1937⟩,⟨(R (R Z2902 u54 54) u64 64),Z7615,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4768 u22 22) u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R (R Z5370 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2145,(R (R Z6897 u44 44) u108 108),Z2145,Z2145⟩,⟨Z3424,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5046 u14 14) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1558 32),(R Z5456 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R Z2453 u127 127),(R Z7170 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3756⟩,⟨⟨(R Z596 u108 108),(R Z5152 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1815,Z5741,Z1815,Z1815⟩,⟨Z2684,(R Z7459 u116 116),Z2684,Z2684⟩,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩,⟨⟨(R Z807 u96 96),(R Z5261 u22 22),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u7 Z1984 7),Z6735,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7671 u116 116),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,Z4499⟩⟩,⟨⟨⟨Z164,(R (R Z4825 u29 29) u127 127),Z164,Z164⟩,⟨(R u7 Z1149 7),(R (R Z5386 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2226,Z6976,Z2226,Z2226⟩,⟨Z3519,(R (R Z7823 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1689 65),(R Z5492 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z7265,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3800⟩,⟨⟨(R Z646 u69 69),(R (R Z5177 u84 84) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1848,Z5796,Z1848,Z1848⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7491 u28 28),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,(R (R (R Z4255 u26 26) u90 90) u91 91)⟩,⟨⟨Z864,(R Z5295 u22 22),Z864,Z864⟩,⟨(R u71 Z2021 71),(R (R Z6789 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z7704,Z3071,Z3071⟩,(R Z4586 u127 127)⟩⟩,⟨⟨⟨Z287,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),Z287,Z287⟩,⟨Z1212,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1212,Z1212⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7020 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3644,(R Z7846 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z493,(R (R Z5096 u84 84) u91 91),Z493,Z493⟩,⟨Z1740,(R (R Z5550 u29 29) u127 127),Z1740,Z1740⟩,⟨Z2623,(R Z7354 u28 28),Z2623,Z2623⟩,Z3835⟩,⟨⟨(R u7 Z710 7),(R (R (R (R Z5193 u22 22) u26 26) u90 90) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1900,Z5824,Z1900,Z1900⟩,⟨Z2858,Z7581,Z2858,Z2858⟩,(R (R Z4298 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5323 u26 26) u90 90) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2067,(R Z6816 u116 116),Z2067,Z2067⟩,⟨Z3317,(R (R Z7739 u28 28) u116 116),Z3317,Z3317⟩,(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4735 u14 14) u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,(R (R Z5357 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u57 Z2099 57),(R (R Z6865 u44 44) u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3378,(R (R Z7768 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4952 u14 14) u29 29) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5423 u29 29) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2423,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2423,Z2423⟩,Z3712⟩,⟨⟨Z573,(R Z5134 u84 84),Z573,Z573⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨Z2672,Z7437,Z2672,Z2672⟩,Z3939⟩,⟨⟨Z758,(R (R Z5224 u22 22) u29 29),Z758,Z758⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5868 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2914,(R Z7625 u116 116),Z2914,Z2914⟩,(R Z4383 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4788 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5374 u26 26) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6920,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3430,Z7797,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5061 u22 22) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R Z5468 u91 91),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7198 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3761⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5158 u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1821,Z5756,Z1821,Z1821⟩,⟨Z2719,Z7471,Z2719,Z2719⟩,(R Z4099 u14 14)⟩,⟨⟨Z811,(R Z5269 u22 22),Z811,Z811⟩,⟨(R u7 Z1992 7),Z6747,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),(R (R Z7682 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4523⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4876,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5390 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2233,Z6985,Z2233,Z2233⟩,⟨Z3545,(R (R Z7829 u44 44) u108 108),Z3545,Z3545⟩⟩,⟨⟨Z436,(R (R (R Z5081 u26 26) u84 84) u90 90),Z436,Z436⟩,⟨(R u65 Z1700 65),(R (R Z5502 u91 91) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7279 u44 44) u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R Z651 u69 69),(R Z5181 u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1866 u108 108),(R Z5801 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2830,(R Z7512 u28 28),Z2830,Z2830⟩,(R (R Z4270 u26 26) u90 90)⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5310 u22 22),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z2033,Z6795,Z2033,Z2033⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7723 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,Z4595⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4931 u14 14) u22 22),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1231 u84 84),(R (R Z5406 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2334,Z7026,Z2334,Z2334⟩,⟨Z3654,(R (R Z7850 u44 44) u108 108),Z3654,Z3654⟩⟩,⟨⟨Z515,(R (R Z5103 u29 29) u84 84),Z515,Z515⟩,⟨Z1746,(R Z5570 u29 29),Z1746,Z1746⟩,⟨Z2635,(R Z7368 u116 116),Z2635,Z2635⟩,Z3859⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5198 u22 22) u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1908,(R Z5837 u127 127),Z1908,Z1908⟩,⟨(R Z2873 u127 127),(R Z7586 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z973,(R (R (R Z5328 u26 26) u29 29) u90 90),Z973,Z973⟩,⟨Z2071,Z6832,Z2071,Z2071⟩,⟨Z3323,(R Z7743 u28 28),Z3323,Z3323⟩,Z4659⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4674,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z982,(R (R (R Z5333 u26 26) u29 29) u90 90),Z982,Z982⟩,⟨Z2078,(R Z6840 u28 28),Z2078,Z2078⟩,⟨Z3335,(R (R Z7752 u28 28) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4941 u14 14) u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1251 57),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7034 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3671⟩,⟨⟨(R Z540 u91 91),(R (R Z5109 u29 29) u84 84),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1760 u66 66),(R (R Z5580 u29 29) u127 127),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2659,Z7389,Z2659,Z2659⟩,Z3864⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5203 u22 22) u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1920 u69 69),Z5848,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2878,(R Z7596 u28 28),Z2878,Z2878⟩,(R Z4325 u91 91)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4748 u14 14),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1070 u69 69),(R (R Z5363 u26 26) u90 90),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2121 121),(R (R Z6874 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3388,(R Z7780 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z341 7),(R Z5005 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1487,(R Z5446 u91 91),Z1487,Z1487⟩,⟨Z2438,Z7157,Z2438,Z2438⟩,Z3722⟩,⟨⟨Z580,(R Z5142 u84 84),Z580,Z580⟩,⟨Z1796,Z5705,Z1796,Z1796⟩,⟨Z2677,Z7443,Z2677,Z2677⟩,Z4006⟩,⟨⟨(R Z780 u14 14),(R Z5247 u22 22),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1963,Z6717,Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z7631,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4418 u29 29) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4793 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5379 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6927,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3471,(R (R Z7808 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5067 u22 22) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5479 u91 91),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2489,(R (R Z7244 u44 44) u108 108),Z2489,Z2489⟩,Z3778⟩,⟨⟨Z631,(R Z5166 u84 84),Z631,Z631⟩,⟨Z1830,(R Z5778 u127 127),Z1830,Z1830⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7481 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5282 u22 22),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),Z6774,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4555⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4895,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5395 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2238 u108 108),(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3579,(R Z7835 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z470,(R (R (R Z5086 u26 26) u84 84) u90 90),Z470,Z470⟩,⟨Z1720,(R Z5530 u29 29),Z1720,Z1720⟩,⟨(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R Z7289 u44 44) u108 108),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122)⟩,Z3826⟩,⟨⟨(R Z699 u94 94),(R (R Z5186 u84 84) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1871,(R Z5815 u127 127),Z1871,Z1871⟩,⟨Z2843,(R (R Z7529 u28 28) u116 116),Z2843,Z2843⟩,(R (R Z4279 u26 26) u90 90)⟩,⟨⟨Z932,(R (R (R Z5316 u26 26) u90 90) u91 91),Z932,Z932⟩,⟨Z2046,Z6807,Z2046,Z2046⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7729 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4706 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R (R Z5337 u26 26) u29 29) u90 90),Z1023,Z1023⟩,⟨Z2082,(R (R Z6846 u28 28) u116 116),Z2082,Z2082⟩,⟨Z3351,(R (R Z7757 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4945 u14 14) u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R (R Z5415 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2402,Z7077,Z2402,Z2402⟩,Z3689⟩,⟨⟨(R Z545 u91 91),(R (R (R Z5114 u29 29) u84 84) u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1764 u66 66),Z5661,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R (R Z2663 u113 113) u116 116),Z7398,(R (R Z2663 u113 113) u116 116),(R (R Z2663 u113 113) u116 116)⟩,Z3880⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5207 u22 22) u26 26) u90 90) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨Z2897,(R Z7603 u116 116),Z2897,Z2897⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4753 u84 84) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u69 69),(R (R Z5367 u26 26) u90 90),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2128 121),(R (R (R Z6879 u44 44) u108 108) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3415,(R (R Z7787 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z361 71),(R Z5040 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5452 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2450 u127 127),(R Z7165 u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3738⟩,⟨⟨Z589,(R Z5148 u84 84),Z589,Z589⟩,⟨Z1808,Z5714,Z1808,Z1808⟩,⟨Z2681,(R (R Z7451 u28 28) u116 116),Z2681,Z2681⟩,Z4042⟩,⟨⟨Z797,(R Z5253 u22 22),Z797,Z797⟩,⟨(R (R Z1976 u110 110) u118 118),Z6726,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R (R Z7656 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4482⟩⟩,⟨⟨⟨Z161,(R (R Z4797 u26 26) u90 90),Z161,Z161⟩,⟨(R u7 Z1145 7),(R (R Z5383 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R (R Z6967 u44 44) u108 108),Z2207,Z2207⟩,⟨Z3503,(R (R Z7819 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5073 u26 26) u84 84) u90 90) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1659,(R Z5488 u91 91),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3786⟩,⟨⟨Z638,(R Z5172 u84 84),Z638,Z638⟩,⟨(R Z1839 u44 44),Z5791,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z7485 u44 44) u108 108),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,(R (R (R Z4191 u22 22) u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5290 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2016 71),Z6786,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3047 121),(R (R Z7701 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4570⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4914 u14 14) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u32 Z1200 32),(R (R Z5399 u26 26) u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2295,Z7016,Z2295,Z2295⟩,⟨Z3619,(R (R Z7843 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z5093 u84 84) u91 91),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1729,(R Z5534 u29 29),Z1729,Z1729⟩,⟨Z2613,Z7340,Z2613,Z2613⟩,Z3830⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5190 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1897,Z5820,Z1897,Z1897⟩,⟨Z2854,(R Z7564 u116 116),Z2854,Z2854⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z956,(R (R (R Z5320 u26 26) u90 90) u91 91),Z956,Z956⟩,⟨Z2057,Z6813,Z2057,Z2057⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7736 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩,Z4635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4727 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1050,(R (R Z5353 u26 26) u90 90),Z1050,Z1050⟩,⟨(R u57 Z2091 57),Z6857,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3372,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4949 u14 14) u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R Z5420 u29 29) u91 91),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2407,(R (R Z7124 u44 44) u108 108),Z2407,Z2407⟩,Z3707⟩,⟨⟨Z551,(R Z5131 u84 84),Z551,Z551⟩,⟨Z1773,Z5688,Z1773,Z1773⟩,⟨Z2669,(R (R Z7419 u44 44) u108 108),Z2669,Z2669⟩,Z3884⟩,⟨⟨(R u71 Z749 71),(R (R Z5212 u22 22) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5864,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7616 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4784 u26 26) u90 90) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5371 u26 26) u90 90),Z1114,Z1114⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6901,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3425,(R (R Z7793 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5050 u14 14) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1560 32),(R Z5459 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2454,(R Z7172 u116 116),Z2454,Z2454⟩,Z3758⟩,⟨⟨(R Z597 u108 108),(R Z5155 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1817,(R Z5746 u127 127),Z1817,Z1817⟩,⟨Z2685,Z7468,Z2685,Z2685⟩,(R (R Z4062 u14 14) u91 91)⟩,⟨⟨(R Z808 u96 96),(R Z5265 u22 22),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1986 7),Z6741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R (R Z7674 u44 44) u108 108),Z3018,Z3018⟩,Z4506⟩⟩,⟨⟨⟨Z185,Z4868,Z185,Z185⟩,⟨(R u71 Z1158 71),(R (R Z5387 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2228,(R (R Z6978 u44 44) u108 108),Z2228,Z2228⟩,⟨Z3522,Z7826,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1692 65),(R Z5496 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R (R Z7274 u44 44) u108 108),Z2560,Z2560⟩,Z3801⟩,⟨⟨(R Z647 u69 69),(R Z5178 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1851,Z5797,Z1851,Z1851⟩,⟨Z2825,Z7496,Z2825,Z2825⟩,(R (R (R Z4258 u26 26) u29 29) u90 90)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5296 u22 22),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u71 Z2022 71),Z6790,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7708 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨Z288,(R (R (R Z4923 u14 14) u22 22) u29 29),Z288,Z288⟩,⟨Z1224,(R (R Z5403 u26 26) u90 90),Z1224,Z1224⟩,⟨(R (R Z2319 u46 46) u61 61),Z7021,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3645,Z7847,Z3645,Z3645⟩⟩,⟨⟨Z497,(R (R Z5097 u84 84) u91 91),Z497,Z497⟩,⟨Z1741,(R (R Z5558 u29 29) u127 127),Z1741,Z1741⟩,⟨Z2632,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2632,Z2632⟩,Z3837⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1902,(R Z5827 u127 127),Z1902,Z1902⟩,⟨Z2863,Z7583,Z2863,Z2863⟩,(R (R Z4299 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5324 u26 26) u90 90) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2068,(R (R Z6825 u44 44) u108 108),Z2068,Z2068⟩,⟨Z3318,(R Z7740 u28 28),Z3318,Z3318⟩,(R Z4647 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4740 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,(R (R Z5359 u26 26) u90 90),Z1056,Z1056⟩,⟨(R u121 Z2112 121),(R Z6867 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,Z7770,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4960 u14 14) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R Z5424 u29 29) u91 91),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨Z2428,(R (R Z7141 u44 44) u108 108),Z2428,Z2428⟩,Z3713⟩,⟨⟨Z574,(R Z5136 u84 84),Z574,Z574⟩,⟨Z1791,(R Z5697 u127 127),Z1791,Z1791⟩,⟨Z2673,Z7439,Z2673,Z2673⟩,Z3967⟩,⟨⟨(R u32 Z768 32),(R (R Z5228 u22 22) u29 29),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5869,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u128 Z2924 128),Z7626,(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R Z4391 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4789 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5375 u26 26) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2171,Z6923,Z2171,Z2171⟩,⟨Z3437,(R (R Z7799 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5063 u22 22) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5471 u91 91),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7200 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R Z625 u29 29),(R Z5159 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1822,Z5758,Z1822,Z1822⟩,⟨Z2731,(R Z7472 u116 116),Z2731,Z2731⟩,(R (R Z4118 u14 14) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5274 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),Z6759,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R (R Z7684 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4527⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4882 u127 127),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u71 Z1167 71),(R (R Z5391 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2234,Z6987,Z2234,Z2234⟩,⟨Z3546,(R Z7830 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z440,(R (R (R Z5082 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨(R u65 Z1703 65),(R (R Z5508 u91 91) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7283 u44 44) u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3808⟩,⟨⟨Z679,(R (R Z5182 u84 84) u127 127),Z679,Z679⟩,⟨(R Z1867 u116 116),Z5802,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2833,Z7517,Z2833,Z2833⟩,(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5311 u22 22) u127 127),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z2038,(R Z6796 u28 28),Z2038,Z2038⟩,⟨(R u128 Z3104 128),Z7724,(R u128 Z3104 128),(R u128 Z3104 128)⟩,Z4602⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4935 u14 14) u22 22),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z5407 u26 26) u90 90) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2336,(R (R Z7027 u44 44) u108 108),Z2336,Z2336⟩,⟨Z3656,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z517,(R (R Z5104 u29 29) u84 84),Z517,Z517⟩,⟨Z1749,(R (R Z5571 u29 29) u127 127),Z1749,Z1749⟩,⟨Z2638,Z7372,Z2638,Z2638⟩,Z3860⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5199 u22 22) u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1909,Z5838,Z1909,Z1909⟩,⟨Z2874,(R Z7588 u28 28),Z2874,Z2874⟩,(R (R (R Z4310 u26 26) u90 90) u127 127)⟩,⟨⟨Z974,(R (R (R Z5329 u26 26) u29 29) u90 90),Z974,Z974⟩,⟨Z2072,(R (R Z6835 u44 44) u108 108),Z2072,Z2072⟩,⟨Z3325,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3325,Z3325⟩,Z4663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4683,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z983,(R (R (R Z5334 u26 26) u29 29) u90 90),Z983,Z983⟩,⟨Z2079,(R Z6841 u28 28),Z2079,Z2079⟩,⟨Z3337,(R Z7753 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4942 u14 14) u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z5412 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7035,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3672⟩,⟨⟨Z541,(R (R Z5110 u29 29) u84 84),Z541,Z541⟩,⟨(R Z1761 u66 66),(R (R Z5583 u29 29) u127 127),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R Z2660 u113 113) u116 116),(R Z7390 u116 116),(R (R Z2660 u113 113) u116 116),(R (R Z2660 u113 113) u116 116)⟩,Z3866⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5204 u22 22) u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1921 u69 69),(R Z5851 u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2884,Z7598,Z2884,Z2884⟩,(R Z4327 u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4749 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u69 69),(R (R Z5364 u26 26) u90 90),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2123 121),Z6875,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3390,Z7781,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z342 7),(R Z5009 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1490,(R Z5448 u91 91),Z1490,Z1490⟩,⟨Z2440,(R Z7161 u116 116),Z2440,Z2440⟩,Z3733⟩,⟨⟨Z583,(R Z5143 u84 84),Z583,Z583⟩,⟨Z1797,(R Z5707 u127 127),Z1797,Z1797⟩,⟨Z2678,(R Z7444 u28 28),Z2678,Z2678⟩,Z4010⟩,⟨⟨Z785,(R Z5248 u22 22),Z785,Z785⟩,⟨(R (R Z1971 u110 110) u118 118),Z6718,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2946 57),(R Z7643 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4471⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4794 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5380 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6929,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3489,Z7809,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5068 u22 22) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1614 32),(R Z5482 u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u128 Z2490 128),Z7245,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3780⟩,⟨⟨Z632,(R Z5167 u84 84),Z632,Z632⟩,⟨Z1831,(R Z5782 u127 127),Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),Z7482,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5284 u22 22) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),(R Z6777 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),(R (R Z7695 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2239 u108 108),(R (R Z6999 u28 28) u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3613,(R (R Z7837 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z473,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z473,Z473⟩,⟨Z1723,(R (R Z5531 u29 29) u127 127),Z1723,Z1723⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),Z7295,(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,Z3827⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5187 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1879,(R Z5816 u127 127),Z1879,Z1879⟩,⟨Z2848,(R (R Z7557 u44 44) u108 108),Z2848,Z2848⟩,(R (R Z4282 u26 26) u90 90)⟩,⟨⟨Z938,(R (R (R Z5317 u26 26) u90 90) u91 91),Z938,Z938⟩,⟨Z2047,(R Z6808 u28 28),Z2047,Z2047⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7733 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4619 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4711,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R (R Z5338 u26 26) u29 29) u90 90),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2083,(R Z6847 u28 28),Z2083,Z2083⟩,⟨Z3352,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4946 u14 14) u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5416 u26 26) u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2403,(R (R Z7078 u44 44) u108 108),Z2403,Z2403⟩,Z3690⟩,⟨⟨Z546,(R Z5127 u84 84),Z546,Z546⟩,⟨Z1765,(R Z5662 u127 127),Z1765,Z1765⟩,⟨(R Z2665 u113 113),(R Z7409 u116 116),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3881⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5208 u22 22) u29 29) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1925,(R Z5856 u127 127),Z1925,Z1925⟩,⟨(R (R Z2899 u54 54) u64 64),Z7604,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4758 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R (R Z5368 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2131,(R (R Z6880 u44 44) u108 108),Z2131,Z2131⟩,⟨Z3417,Z7788,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5041 u14 14) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5453 u91 91) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2451 u127 127),(R (R Z7167 u44 44) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3739⟩,⟨⟨(R Z594 u108 108),(R Z5149 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1813,Z5715,Z1813,Z1813⟩,⟨Z2682,(R Z7452 u28 28),Z2682,Z2682⟩,(R Z4046 u127 127)⟩,⟨⟨Z799,(R (R Z5257 u22 22) u127 127),Z799,Z799⟩,⟨Z1977,(R (R Z6727 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u121 Z2957 121),(R (R Z7663 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4486⟩⟩,⟨⟨⟨Z162,(R (R (R Z4798 u26 26) u90 90) u127 127),Z162,Z162⟩,⟨(R u7 Z1146 7),(R (R Z5384 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2210 u44 44),Z6968,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3505,(R Z7821 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1663 1),(R Z5489 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z7256 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787⟩,⟨⟨Z641,(R Z5173 u84 84),Z641,Z641⟩,⟨(R Z1844 u44 44),Z5793,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7488 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4215 u22 22)⟩,⟨⟨(R u65 Z854 65),(R (R Z5291 u22 22) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),Z6787,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3058 121),Z7702,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4579⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4915 u14 14) u84 84),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1201,(R (R Z5400 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2310,(R (R Z7018 u44 44) u108 108),Z2310,Z2310⟩,⟨Z3620,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R Z5094 u84 84) u91 91),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1732,(R Z5537 u29 29),Z1732,Z1732⟩,⟨Z2619,Z7344,Z2619,Z2619⟩,Z3831⟩,⟨⟨Z705,(R (R Z5191 u84 84) u127 127),Z705,Z705⟩,⟨Z1898,Z5821,Z1898,Z1898⟩,⟨Z2855,(R Z7578 u28 28),Z2855,Z2855⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5321 u26 26) u90 90) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2059,(R (R Z6814 u44 44) u108 108),Z2059,Z2059⟩,⟨(R u128 (R u126 Z3304 126) 128),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩,Z4639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4730 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,(R (R Z5354 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u57 Z2093 57),(R (R Z6859 u44 44) u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3373,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4950 u14 14) u26 26) u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R Z5421 u29 29) u91 91),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨Z2409,Z7125,Z2409,Z2409⟩,Z3708⟩,⟨⟨Z557,(R Z5132 u84 84),Z557,Z557⟩,⟨Z1787,Z5693,Z1787,Z1787⟩,⟨Z2670,(R Z7421 u116 116),Z2670,Z2670⟩,Z3885⟩,⟨⟨(R u71 Z751 71),(R (R Z5215 u22 22) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1947 u54 54),Z5866,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u128 Z2912 128),(R (R Z7623 u44 44) u108 108),(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R (R Z4367 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4785 u26 26) u29 29) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z5372 u26 26) u90 90) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6910,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3427,(R Z7794 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1563 32),(R Z5462 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2463,Z7191,Z2463,Z2463⟩,Z3759⟩,⟨⟨(R Z598 u108 108),(R (R Z5156 u84 84) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1818,Z5753,Z1818,Z1818⟩,⟨Z2686,Z7469,Z2686,Z2686⟩,(R Z4083 u14 14)⟩,⟨⟨(R Z809 u96 96),(R (R Z5267 u22 22) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1987 7),Z6743,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z7675,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4869,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5388 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2230,Z6979,Z2230,Z2230⟩,⟨Z3524,(R (R Z7827 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1694 65),(R (R Z5498 u91 91) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2563,Z7275,Z2563,Z2563⟩,Z3803⟩,⟨⟨(R Z649 u69 69),(R Z5179 u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1857,Z5799,Z1857,Z1857⟩,⟨Z2826,Z7498,Z2826,Z2826⟩,(R (R (R Z4259 u26 26) u29 29) u90 90)⟩,⟨⟨Z897,(R Z5300 u22 22),Z897,Z897⟩,⟨(R u71 Z2023 71),(R Z6791 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7714 u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4590⟩⟩,⟨⟨⟨Z289,(R (R Z4926 u14 14) u22 22),Z289,Z289⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5404 u26 26) u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7022,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3649,(R Z7848 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z503,(R (R Z5098 u84 84) u91 91),Z503,Z503⟩,⟨Z1743,(R Z5564 u29 29),Z1743,Z1743⟩,⟨Z2633,Z7365,Z2633,Z2633⟩,Z3854⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5196 u22 22) u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1903,(R Z5831 u127 127),Z1903,Z1903⟩,⟨Z2864,(R (R Z7584 u44 44) u108 108),Z2864,Z2864⟩,(R (R Z4305 u26 26) u90 90)⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5325 u26 26) u90 90) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2069,(R Z6829 u28 28),Z2069,Z2069⟩,⟨Z3321,(R Z7741 u28 28),Z3321,Z3321⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4743 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,(R (R Z5360 u26 26) u90 90),Z1058,Z1058⟩,⟨(R u121 Z2115 121),Z6869,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,Z7771,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4977 u14 14) u29 29),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5425 u29 29) u91 91),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2429,(R Z7150 u116 116),Z2429,Z2429⟩,Z3716⟩,⟨⟨Z575,(R (R Z5137 u84 84) u127 127),Z575,Z575⟩,⟨Z1792,Z5699,Z1792,Z1792⟩,⟨Z2674,(R (R Z7440 u44 44) u108 108),Z2674,Z2674⟩,(R Z3974 u14 14)⟩,⟨⟨Z776,(R (R Z5230 u22 22) u29 29),Z776,Z776⟩,⟨Z1951,(R Z5870 u127 127),Z1951,Z1951⟩,⟨(R (R Z2927 u116 116) u118 118),(R (R Z7627 u44 44) u108 108),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4790 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5376 u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6924,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3443,Z7802,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5064 u22 22) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z5472 u91 91) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7217 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3763⟩,⟨⟨Z626,(R Z5160 u84 84),Z626,Z626⟩,⟨Z1824,Z5759,Z1824,Z1824⟩,⟨Z2735,(R (R Z7475 u44 44) u108 108),Z2735,Z2735⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5276 u22 22) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),(R (R Z6760 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),(R Z7685 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4539⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4888 u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1169 71),(R (R Z5392 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2235,(R (R Z6988 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3547,Z7831,Z3547,Z3547⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R Z1706 u113 113),(R Z5521 u29 29),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7284,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨Z680,(R Z5183 u84 84),Z680,Z680⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5806 u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2834,(R Z7520 u116 116),Z2834,Z2834⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨Z917,(R (R Z5312 u22 22) u127 127),Z917,Z917⟩,⟨Z2041,Z6801,Z2041,Z2041⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7725 u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,Z4607⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R (R Z4937 u14 14) u26 26) u90 90) u91 91),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5408 u26 26) u90 90),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2339,(R (R Z7031 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3661,(R Z7852 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z520,(R (R Z5105 u29 29) u84 84),Z520,Z520⟩,⟨Z1750,(R Z5572 u29 29),Z1750,Z1750⟩,⟨Z2656,(R Z7375 u116 116),Z2656,Z2656⟩,Z3861⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5200 u22 22) u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1911,(R Z5842 u127 127),Z1911,Z1911⟩,⟨(R Z2875 u127 127),(R Z7590 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R (R Z4311 u26 26) u90 90) u127 127)⟩,⟨⟨Z976,(R (R (R Z5330 u26 26) u29 29) u90 90),Z976,Z976⟩,⟨Z2073,Z6836,Z2073,Z2073⟩,⟨Z3326,(R Z7745 u28 28),Z3326,Z3326⟩,Z4666⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29668 ok29668)
