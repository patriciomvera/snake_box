import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 7010456377123196321800) (lf 57349)) (node (lf 6375858207) (lf 810731502924365848) (lf 999917876880851032) (lf 6375858207)) (node (lf 15235375299) (lf 7527136373262611120182) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062288) (lf 1103463281693196296) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 352267) (lf 810731504870522904) (lf 118756383326216) (lf 352267)) (node (lf 10847144912193109417990) (lf 8412724187497681911832) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12248998395249496195084) (lf 1035940071326974010) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 110621361578709332299202606) (lf 137998775877654) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812127763) (lf 1116991672695062580) (lf 882787994900365334) (lf 1812127763)) (node (lf 16040583343) (lf 8265096193911231774748) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 981890277923536960) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437720) (lf 1130500274633703462) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 48929945346057) (lf 1026937272333533268) (lf 122052099489824) (lf 48929945346057)) (node (lf 16711622839) (lf 864790092957876276) (lf 16711622839) (lf 16711622839)) (node (lf 136354476007576) (lf 1008922871877861460) (lf 136354476007576) (lf 136354476007576)) (node (lf 3522845) (lf 134704133701702) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204359) (lf 3424613) (lf 999873890375434248) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 981868287690752024) (lf 8781623061066245931070) (lf 87046200935750735069642768)) (node (lf 125907840311429) (lf 8855355989767643299894) (lf 125907840311429) (lf 125907840311429)) (node (lf 195719848542244) (lf 1130511267736879112) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 112710479093893) (lf 1008889888475185176) (lf 101164465569804) (lf 112710479093893)) (node (lf 12416491657) (lf 7822230220953321111580) (lf 12416491657) (lf 12416491657)) (node (lf 130306155323533) (lf 7114244154) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507124760752) (lf 16442900502) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 46730922074117) (lf 105557411708939) (lf 7969849206241004863510) (lf 46730922074117)) (node (lf 12953460881) (lf 9150593952646429409308) (lf 12953460881) (lf 12953460881)) (node (lf 117112149942421) (lf 8855446067257749012544) (lf 117112149942421) (lf 117112149942421)) (node (lf 3187075) (lf 1130511270018580522) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007061) (lf 1008926172358901850) (lf 936849888703545382) (lf 119309428007061)) (node (lf 34638576115755) (lf 8855392017465150701620) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305051) (lf 1117012562409111638) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 16443375696) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 7453277314084833198088) (lf 2483134469)) (node (lf 15235113123) (lf 8855301930079440338968) (lf 13959299142) (lf 15235113123)) (node (lf 5973352519) (lf 8265123229802647207990) (lf 5973352519) (lf 5973352519)) (node (lf 108203214782563297027211302) (lf 1130493675819008012) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1302667) (lf 85770967367708) (lf 8191029990041315360788) (lf 1302667)) (node (lf 11879669901) (lf 8412535038512355262492) (lf 11879669901) (lf 11879669901)) (node (lf 7449731143) (lf 1035953265466703930) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1130525562596212762) (lf 2023603) (lf 2023603))) (node (node (lf 117110136316053) (lf 136347495383051) (lf 855768595756744730) (lf 117110136316053)) (node (lf 1482805) (lf 7822239241346715402292) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 954875276960628812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 16443113520) (lf 3227913) (lf 3227913))) (node (node (lf 8043492070650799079562) (lf 1080989262411497483) (lf 122056931524646) (lf 8043492070650799079562)) (node (lf 69823216705583) (lf 8486511179185817124916) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701903) (lf 8486511200076538052698) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244351) (lf 7453115184498247565320) (lf 3244351) (lf 3244351)))) (node (node (node (lf 73735) (lf 3359103) (lf 8191210127429340741640) (lf 73735)) (node (lf 1351813) (lf 8855392002071987912728) (lf 1351813) (lf 1351813)) (node (lf 99739700883462732043010058) (lf 1116992771602710582) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 1130494775867523092) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288473609) (lf 954862082686615563) (lf 12349243412) (lf 3288473609)) (node (lf 7449485359) (lf 85770363158556) (lf 7449485359) (lf 7449485359)) (node (lf 7583965201) (lf 918839882871832640) (lf 7583965201) (lf 7583965201)) (node (lf 8121147447) (lf 138003608223776) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 1035933476472012864) (lf 114361557975072) (lf 84022336846697872777953286)) (node (lf 11437512784544503480342) (lf 1026919677798334516) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332287332377) (lf 8486529206778466173004) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195157) (lf 1103500668712976446) (lf 3195157) (lf 3195157))) (node (node (lf 121506572181645) (lf 702645110525100056) (lf 1071961177267748926) (lf 121506572181645)) (node (lf 35738356162593) (lf 98964503085108) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610177917086) (lf 1117015861346893920) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440973) (lf 6051207670890045292552) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548871) (lf 3490139) (lf 7969687068957837836296) (lf 548871)) (node (lf 12819095703) (lf 819738698957897752) (lf 15973417070) (lf 12819095703)) (node (lf 6778560579) (lf 8265006136212335362102) (lf 6778560579) (lf 6778560579)) (node (lf 7181475939) (lf 134699301470216) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 83566776221703) (lf 666609715362562060) (lf 1400971)) (node (lf 12282355879) (lf 9150593950447406153752) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082885) (lf 112158642372666) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317645164718) (lf 1130500273559961622) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403094675) (lf 98964502642699) (lf 7969732112650693017622) (lf 10403094675)) (node (lf 1369129474381430800) (lf 954848891365916700) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698586323) (lf 105560230510656) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 137999849930790) (lf 2056411) (lf 2056411))) (node (node (lf 48930482233353) (lf 116556688949255) (lf 14496235552) (lf 48930482233353)) (node (lf 136902151184565) (lf 8265060178308352278580) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224275530) (lf 9150611997831264501844) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 134705073340486) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335435) (lf 3424615) (lf 90169080578056) (lf 1335435)) (node (lf 1335331) (lf 83569997725720) (lf 972885277557702724) (lf 1335331)) (node (lf 1026932878448541828) (lf 8486457137089800208438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099008066820260036) (lf 1130514566271811592) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 253969) (lf 1080947482513244184) (lf 107761535320076) (lf 253969)) (node (lf 96768164659336) (lf 8412526031313100505116) (lf 96768164659336) (lf 96768164659336)) (node (lf 8707854109071898132620) (lf 1026940568519524410) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 1130493676758532122) (lf 974899) (lf 974899))) (node (node (lf 83418980732527781374738436) (lf 5771837451) (lf 7674728322658879438870) (lf 83418980732527781374738436)) (node (lf 16174817457) (lf 8855464061865049227292) (lf 16174817457) (lf 16174817457)) (node (lf 121510330671253) (lf 1026926275271098432) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 1130522265135022122) (lf 3252619) (lf 3252619))) (node (node (lf 972878684850667656) (lf 1035947770391609434) (lf 7231979452087373643814) (lf 972878684850667656)) (node (lf 483381) (lf 1026919677798563892) (lf 483381) (lf 483381)) (node (lf 15101305045) (lf 1080987063388209238) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 16443441240) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 855785093397463048) (lf 4630814725)) (node (lf 55528894275589) (lf 918817892639277080) (lf 14898937926) (lf 55528894275589)) (node (lf 5436383241) (lf 1008906379203444790) (lf 5436383241) (lf 5436383241)) (node (lf 135255434215590) (lf 138001058463756) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1433735) (lf 1008892087498440732) (lf 7674539170375017906196) (lf 1433735)) (node (lf 11879620749) (lf 819740902544556060) (lf 11879620749) (lf 11879620749)) (node (lf 16040730831) (lf 125352782102586) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 137999849668640) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 8456192011) (lf 936849887898239002) (lf 117110136283269)) (node (lf 101716973740181) (lf 8412535051706494795828) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 9150539935839179931724) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 16443179078) (lf 3195149) (lf 3195149))) (node (node (lf 1286173) (lf 1080990361923141643) (lf 936849889374634032) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 1008905281033994292) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364418591) (lf 1008926171754922074) (lf 69825364418591) (lf 69825364418591)) (node (lf 3547567) (lf 5682263782215928414216) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122439) (lf 3473791) (lf 8191237149027105013768) (lf 1122439)) (node (lf 15369281669) (lf 1008889885857857560) (lf 15369281669) (lf 15369281669)) (node (lf 113813212455107) (lf 981890277923356730) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129856929895) (lf 1103489670777962516) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436219409) (lf 981883680853491723) (lf 107762072190996) (lf 5436219409)) (node (lf 4228243495) (lf 8265006121918684200988) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353743) (lf 8486421113790339317824) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798679) (lf 1130494776941264932) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615582834835) (lf 105561572507655) (lf 130854232637472) (lf 100615582834835)) (node (lf 105015642742935) (lf 1116991671687921716) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 1026932873683042380) (lf 8120967257) (lf 8120967257)) (node (lf 3162391) (lf 16845881406) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 8855139800492854706200) (lf 999906881764573252) (lf 990878240020267148)) (node (lf 106115624272048) (lf 864791188308705334) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332689952801) (lf 1080989262411546724) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342673) (lf 7010438362724686807048) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3375457) (lf 792708304429383688) (lf 548899)) (node (lf 53328528793625) (lf 8486322012608304431128) (lf 972881979022819390) (lf 53328528793625)) (node (lf 6778691653) (lf 8855301946572114755638) (lf 6778691653) (lf 6778691653)) (node (lf 7181459491) (lf 1130494775062216712) (lf 7181459491) (lf 7181459491))) (node (node (lf 81000833945388945089052676) (lf 864774695634010119) (lf 7010456379322219577356) (lf 81000833945388945089052676)) (node (lf 11879637157) (lf 1026904286380720152) (lf 11879637157) (lf 11879637157)) (node (lf 121509793849541) (lf 116555346772026) (lf 121509793849541) (lf 121509793849541)) (node (lf 202317723713616) (lf 1130511268676403222) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14161240211) (lf 954863185621057590) (lf 882806692101259286) (lf 14161240211)) (node (lf 1450159) (lf 85769021210652) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 8265123235300205346880) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 1130522264866586662) (lf 2007261) (lf 2007261))) (node (node (lf 84122774184073) (lf 123151745466379) (lf 104464611000356) (lf 84122774184073)) (node (lf 12953526425) (lf 8855355988668131672116) (lf 12953526425) (lf 12953526425)) (node (lf 122610379350171) (lf 1035944470984310868) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227941) (lf 138004682096710) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3441003) (lf 7453232278088559411208) (lf 1597603)) (node (lf 2886000675) (lf 7527136356769936703512) (lf 7969930296323065118788) (lf 2886000675)) (node (lf 5839052867) (lf 954863185017077814) (lf 5839052867) (lf 5839052867)) (node (lf 1099008066820014244) (lf 1103503963624030216) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 385055) (lf 810733698323546119) (lf 8191327223218675843084) (lf 385055)) (node (lf 1400875) (lf 9150395794262824747036) (lf 1400875) (lf 1400875)) (node (lf 5436465227) (lf 1117012562409111610) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 138001058578458) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108257235091) (lf 125351036928007) (lf 936831191234428950) (lf 117108257235091)) (node (lf 3959857203) (lf 1080949679992946716) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 8855473088855513284672) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 138001058758704) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 119856096591962) (lf 7969876236634862157862) (lf 50031738724379)) (node (lf 434205) (lf 1116991671688151092) (lf 434205) (lf 434205)) (node (lf 14832803997) (lf 125351439925334) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 1130534363252768862) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 936849886690279432) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 918817893981454360) (lf 118760812511306) (lf 10773348927598900822020)) (node (lf 1477229060987322376) (lf 8855464076158700388406) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 61030076604459) (lf 1130514566540247052) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 1116978478555529244) (lf 882786895388737556) (lf 1695919)) (node (lf 129754184630436) (lf 85767678803996) (lf 129754184630436) (lf 129754184630436)) (node (lf 1712209) (lf 126452293746746) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 138001460477984) (lf 2040053) (lf 2040053))) (node (node (lf 7822230218758660702340) (lf 954868679756480519) (lf 972862187813519386) (lf 7822230218758660702340)) (node (lf 1098977826827436180) (lf 9150404814656219037748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510288983) (lf 112157300277324) (lf 6510288983) (lf 6510288983)) (node (lf 3326221) (lf 138003608961118) (lf 3326221) (lf 3326221))) (node (node (lf 15944730714125) (lf 131948912394251) (lf 7969876242132420296752) (lf 15944730714125)) (node (lf 105565935550638) (lf 9150611980239078457396) (lf 105565935550638) (lf 105565935550638)) (node (lf 105785658223678075989245982) (lf 1035947769519194202) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342663) (lf 666607516339306504) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1677795333) (lf 112159246352395) (lf 999873890375745544) (lf 1677795333)) (node (lf 125906229436549) (lf 1116976278525362200) (lf 125906229436549) (lf 125906229436549)) (node (lf 981897982156300426) (lf 105560230330426) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 69826572574823) (lf 1130514567077117972) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456905) (lf 1026919677798285319) (lf 111060607123476) (lf 11879456905)) (node (lf 11879702695) (lf 8855301932278463594524) (lf 11879702695) (lf 11879702695)) (node (lf 1080987069898670284) (lf 954868679890862144) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16712130743) (lf 1130507971080994852) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003801809030) (lf 1026932871938015239) (lf 12751192096) (lf 819742003801809030)) (node (lf 9076653868811560468630) (lf 864790090273521716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930389) (lf 1008922871206690900) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293463) (lf 1130517868833275972) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 810731499703140376) (lf 118759604551750) (lf 2214846487)) (node (lf 1597507) (lf 981884780365168694) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 1117019159479009382) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473749) (lf 7674521149379438624776) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 74771488571400) (lf 1204357)) (node (lf 35736342700049) (lf 864774695634288664) (lf 8191291221909447508030) (lf 35736342700049)) (node (lf 125907840311491) (lf 918834385313693750) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 134702523547656) (lf 15504007363) (lf 15504007363))) (node (node (lf 10537279629) (lf 954846689523597323) (lf 855760899175350284) (lf 10537279629)) (node (lf 11879637129) (lf 6715425576528734748700) (lf 11879637129) (lf 11879637129)) (node (lf 121510062301381) (lf 119852807929914) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057660081) (lf 1130517865746268182) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 46730922074131) (lf 1035927978913873974) (lf 999900282413105174) (lf 46730922074131)) (node (lf 132504104607919) (lf 8412724189696705167388) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531270608053633044) (lf 981890280339488832) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 1130534359494672422) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119307280507017) (lf 126450683002891) (lf 999889283538534436) (lf 119307280507017)) (node (lf 9150449853405433594008) (lf 8265096207105371308084) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 9224371956933029675162) (lf 1008926169741606998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 16443326538) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 7231889363602151653384) (lf 1409359877)) (node (lf 11208532131) (lf 8265006119719660945432) (lf 118760409858116) (lf 11208532131)) (node (lf 98531217821735768159698950) (lf 100062672371766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65427854647335) (lf 1130534357481406472) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187975) (lf 85771235573788) (lf 828744804740546580) (lf 1187975)) (node (lf 10994736881380318601226) (lf 7527091322972686172188) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 5302214727) (lf 123152416636986) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 137999044624410) (lf 2007219) (lf 2007219))) (node (node (lf 99516339658901) (lf 7114014727) (lf 114359276273686) (lf 99516339658901)) (node (lf 12282405043) (lf 1116978477951549468) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 105561572851776) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 1130514568956166192) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 1117015860944044043) (lf 8191291208715307974694) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 8855419039062914973748) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825498701915) (lf 126452293746774) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408183) (lf 630578716770140168) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 1071957875511640072) (lf 11074183301)) (node (lf 12148056227) (lf 8265096191712208519192) (lf 130855843250256) (lf 12148056227)) (node (lf 50032947060803) (lf 1035927978309894198) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630361895557480490) (lf 1130534357749841932) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 98965375107124) (lf 855785094202769428) (lf 2214731789)) (node (lf 1433647) (lf 1035913683047759900) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 1117024657037197370) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 138002265882656) (lf 2023543) (lf 2023543))) (node (node (lf 30238247673875) (lf 981890277923356679) (lf 11811553312) (lf 30238247673875)) (node (lf 34638307581975) (lf 954862082686664756) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401625) (lf 981896877409255500) (lf 5973401625) (lf 5973401625)) (node (lf 3260687) (lf 1130511271360757822) (lf 3260687) (lf 3260687))) (node (node (lf 2214830093) (lf 702645108646051864) (lf 104465953243198) (lf 2214830093)) (node (lf 105015575691422) (lf 9150620987438333214772) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708908190) (lf 1117012562812010586) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 8191020976244990836744) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10268778629) (lf 702645106632753159) (lf 7969930263337716285448) (lf 10268778629)) (node (lf 56628540203047) (lf 8486484142194890063896) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 954875276826345530) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833839) (lf 16442884116) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1204243) (lf 98963160465415) (lf 122055723565076) (lf 1204243)) (node (lf 12819226795) (lf 8486421093999130017820) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670224) (lf 954868681233039424) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 25233924214) (lf 1130525563267301412) (lf 25233924214) (lf 25233924214))) (node (node (lf 13745439023113) (lf 1117004867103031372) (lf 999906875724562464) (lf 13745439023113)) (node (lf 12953526455) (lf 8486367063997741006900) (lf 12953526455) (lf 12953526455)) (node (lf 136354476007636) (lf 1080980466318360660) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162395) (lf 16443277380) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 810731501582188568) (lf 972888582535184458) (lf 4228112411)) (node (lf 13624713411) (lf 100062672142390) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 1117024657037197418) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408215) (lf 8781325793804024987656) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 7231817306008113594376) (lf 155653)) (node (lf 10671579287) (lf 8855247886883911794712) (lf 14497022040) (lf 10671579287)) (node (lf 1017928978064244931) (lf 7822284278442500816950) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 123709823844560) (lf 1130484879457419272) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 614411) (lf 810731499300257803) (lf 122054918258696) (lf 614411)) (node (lf 88859811120685952352403462) (lf 8486511163792654336024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495239061920104460) (lf 112157300195386) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131957436235982) (lf 1130493676490096662) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3422740499) (lf 1116991671687872523) (lf 972859988789952534) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 8486457122796149047324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1008911876090413120) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437688) (lf 138001058676774) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143619751945) (lf 1035944469373550603) (lf 573472) (lf 18143619751945)) (node (lf 136901614297241) (lf 7822338320538517733428) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454554264) (lf 8855446078252865290324) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3178785) (lf 138002668585030) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335431) (lf 3457381) (lf 9127067656) (lf 1335431)) (node (lf 87046201075363972919820304) (lf 1008889885857628184) (lf 122058542137406) (lf 87046201075363972919820304)) (node (lf 125908377182341) (lf 918834387998048310) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603336999258325028) (lf 134699301781512) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 13758472325) (lf 1026904284635267079) (lf 7231979437793722482700) (lf 13758472325)) (node (lf 12416589961) (lf 810733700605444124) (lf 12416589961) (lf 12416589961)) (node (lf 121509793800333) (lf 136347495612474) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506990543024) (lf 16845553686) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 46732801155093) (lf 105562444922938) (lf 8191210135125922136086) (lf 46732801155093)) (node (lf 16174817457) (lf 1008892086894460956) (lf 16174817457) (lf 16174817457)) (node (lf 121510599237829) (lf 9150593972437638709312) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195139) (lf 138000118366250) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007049) (lf 1008926172627337306) (lf 972878685722574886) (lf 119309428007049)) (node (lf 34638576050203) (lf 9150539922645040398388) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 119855223881814) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 16846028880) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 7674638242969750470664) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 9150449835259330035736) (lf 1071971067906097222) (lf 8338730055520019054755)) (node (lf 5436399625) (lf 8486484158687564480566) (lf 5436399625) (lf 5436399625)) (node (lf 135255904018658) (lf 1130494775330652172) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1433739) (lf 981870486713761803) (lf 82473304375316) (lf 1433739)) (node (lf 15906250923) (lf 8486322014807327686684) (lf 15906250923) (lf 15906250923)) (node (lf 7449862223) (lf 125351439925306) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 16845586458) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626117) (lf 136348770959418) (lf 84667093221402) (lf 99516339626117)) (node (lf 3557187621) (lf 819754093999734836) (lf 3557187621) (lf 3557187621)) (node (lf 103367511405016791359471638) (lf 8265096220299510841420) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 16845766704) (lf 3260681) (lf 3260681))) (node (node (lf 981871590655615114) (lf 125352782102535) (lf 7231979454286396899370) (lf 981871590655615114)) (node (lf 69823216705567) (lf 1008905279691817012) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701855) (lf 1008926170412744794) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277119) (lf 8190984947447971807240) (lf 3277119) (lf 3277119)))) (node (node (node (lf 188423) (lf 3383707) (lf 104462731952136) (lf 188423)) (node (lf 1876133) (lf 9150539907251877609496) (lf 1876133) (lf 1876133)) (node (lf 99740291179273090748661770) (lf 918839882200645690) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941733) (lf 1130496974890811412) (lf 1941733) (lf 1941733))) (node (node (lf 5435957257) (lf 98961818288135) (lf 104463537258516) (lf 5435957257)) (node (lf 3154468903) (lf 7527136358968959959068) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 8043699256020504772672) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523800679) (lf 2007072) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517438318590189256710) (lf 1035933474257109003) (lf 118759604551712) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 1035926877187293236) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901717) (lf 1026932872340865100) (lf 8120901717) (lf 8120901717)) (node (lf 3227925) (lf 1130522266477199422) (lf 3227925) (lf 3227925))) (node (node (lf 86321998758028) (lf 8412417942723020161048) (lf 107764488126532) (lf 86321998758028)) (node (lf 4362477601) (lf 9150666023434607001652) (lf 4362477601) (lf 4362477601)) (node (lf 1843297) (lf 1035953265735155812) (lf 1843297) (lf 1843297)) (node (lf 3457357) (lf 6272568599774962565128) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 8191047997842755108872) (lf 286731)) (node (lf 14966579351) (lf 7084369463003828371480) (lf 7674728344649111994430) (lf 14966579351)) (node (lf 55531042021443) (lf 8412580088802280210486) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806339) (lf 137997836353544) (lf 6778806339) (lf 6778806339))) (node (node (lf 1663115) (lf 83571943882776) (lf 81373255860236) (lf 1663115)) (node (lf 15503581351) (lf 1008889887871205400) (lf 15503581351) (lf 15503581351)) (node (lf 121510062301387) (lf 116554004594746) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407076245678) (lf 138001058545686) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013707411) (lf 100064886734902) (lf 8191102048734865047574) (lf 12013707411)) (node (lf 1369155862660497424) (lf 1008892084881113116) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14295916739) (lf 1080969471202082880) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 1130514568285077542) (lf 2056429) (lf 2056429))) (node (node (lf 10330573015638421454868) (lf 116556688949259) (lf 14898937888) (lf 10330573015638421454868)) (node (lf 12416622745) (lf 8412634130898297126964) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224275482) (lf 1026937271729553492) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293473) (lf 138003608223814) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1597579) (lf 3457383) (lf 6272640657369000624136) (lf 1597579)) (node (lf 2617548835) (lf 1080947480969297944) (lf 999906875724578884) (lf 2617548835)) (node (lf 1026937276495052932) (lf 954863183674900534) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1099008066820260004) (lf 1130517864806744072) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 385041) (lf 1116976279532273688) (lf 972854491232124940) (lf 385041)) (node (lf 101166211170440) (lf 8486313007608072929308) (lf 101166211170440) (lf 101166211170440)) (node (lf 8707854107422429315212) (lf 1035947767908483130) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 1130494776270176282) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371454885892) (lf 119852807700491) (lf 7969876227838769135638) (lf 83418980840616371454885892)) (node (lf 132504104607889) (lf 1035913683316555804) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834406084) (lf 8855464081656258527296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 1130525563669954602) (lf 3260675) (lf 3260675))) (node (node (lf 972878684850651272) (lf 119856096428122) (lf 8191210143922015158310) (lf 972878684850651272)) (node (lf 483357) (lf 1035926877187522612) (lf 483357) (lf 483357)) (node (lf 15101305037) (lf 1117015860944044118) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 1103512765085892696) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 882806691161735176) (lf 9463472261)) (node (lf 1315079680977813508) (lf 8043699234030272217112) (lf 15972810822) (lf 1315079680977813508)) (node (lf 5973254153) (lf 1008906380545622070) (lf 5973254153) (lf 5973254153)) (node (lf 135255904018598) (lf 1130507969470382092) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 1695879) (lf 1008892084880637963) (lf 84672327663636) (lf 1695879)) (node (lf 15906250893) (lf 864776894657544220) (lf 15906250893) (lf 15906250893)) (node (lf 14966972619) (lf 126450951569466) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 138000118136864) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 9329164346) (lf 104463939911706) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 8486322028001467220020) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401685) (lf 981896874993303628) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 16845832262) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 1117019159478976523) (lf 104465416306736) (lf 18143888236565)) (node (lf 96114251527134608856825886) (lf 8486529193584326639668) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105784551419033653416149022) (lf 1026940570264436826) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162439) (lf 666607513789169672) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3506559) (lf 107761266884616) (lf 1237127)) (node (lf 12148056197) (lf 1026904284635775000) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 1008911876090232890) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574827) (lf 1130511268542185492) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9731940489) (lf 1008905279020367879) (lf 936830091722801172) (lf 9731940489)) (node (lf 7449468967) (lf 8412580074508629049372) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353741) (lf 918839884214009920) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986798647) (lf 1130496975964553252) (lf 7986798647) (lf 7986798647))) (node (node (lf 6715326495144419672198) (lf 105561572507659) (lf 882809985133166624) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 98964502691892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 1035940072937799756) (lf 6510288921) (lf 6510288921)) (node (lf 3211543) (lf 1130534361105285182) (lf 3211543) (lf 3211543))) (node (node (lf 120956816359564) (lf 9150287705672744402968) (lf 13154844740) (lf 120956816359564)) (node (lf 12953567416) (lf 918834384642457654) (lf 12953567416) (lf 12953567416)) (node (lf 53332287299617) (lf 125352782151780) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375445) (lf 7231799291609604079624) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 101164196823048) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 819738702179123224) (lf 999903577189695550) (lf 35736342732825)) (node (lf 6778560517) (lf 9150449851752004452406) (lf 6778560517) (lf 6778560517)) (node (lf 15504023779) (lf 1130496974085505032) (lf 15504023779) (lf 15504023779))) (node (node (lf 9887797105876965343236) (lf 864774700399067160) (lf 693631313126834188) (lf 9887797105876965343236)) (node (lf 12416508069) (lf 1035911484293300248) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871749) (lf 1080980466318344250) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317723713584) (lf 134700241305622) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7748434236364146507923) (lf 100064618528822) (lf 101165136658454) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 1080949679992782876) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 8412697187890150195264) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 1130525563401519142) (lf 1941725) (lf 1941725))) (node (node (lf 101715094462613) (lf 123154631229526) (lf 882795691616272420) (lf 101715094462613)) (node (lf 16711688377) (lf 9150503893848021368884) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 1080980466318524500) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 1130517869235929162) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7674593206973476683784) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 7822284261949826400280) (lf 8191291225207982391364) (lf 3422871587)) (node (lf 6912794691) (lf 981884780365398070) (lf 6912794691) (lf 6912794691)) (node (lf 1892455) (lf 1130525561388253192) (lf 1892455) (lf 1892455))) (node (node (lf 647215) (lf 810733698323546123) (lf 118756651761676) (lf 647215)) (node (lf 58827831894059) (lf 810733703289798684) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 119855223881786) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 1130507970409906202) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626131) (lf 125351036928011) (lf 972859988790263830) (lf 99516339626131)) (node (lf 3959873587) (lf 85770363551772) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 1035933475868033088) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3449251) (lf 1130507971886301232) (lf 3449251) (lf 3449251))) (node (node (lf 50031738740763) (lf 1035951068658057312) (lf 936839987327451174) (lf 50031738740763)) (node (lf 1564735) (lf 98964502921268) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1080989262411497558) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 16443621486) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 972878683709308936) (lf 10000375941)) (node (lf 1351843) (lf 8855355973274968883224) (lf 8191327260602071187536) (lf 1351843)) (node (lf 1477229061658427400) (lf 1026920779055136822) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 1630363545429098570) (lf 1130517865075179532) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7600842271574581133446) (lf 819754091852234763) (lf 81368558338068) (lf 7600842271574581133446)) (node (lf 129754184630412) (lf 981870486714007580) (lf 129754184630412) (lf 129754184630412)) (node (lf 6510223439) (lf 131948912394298) (lf 6510223439) (lf 6510223439)) (node (lf 2007269) (lf 138001863180320) (lf 2007269) (lf 2007269))) (node (node (lf 7822230220957683957892) (lf 954868679756480523) (lf 10335338522) (lf 7822230220957683957892)) (node (lf 1098979476296204436) (lf 819754096684089396) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526963769431) (lf 8265123241897275113548) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162383) (lf 2007224) (lf 3162383) (lf 3162383))) (node (node (lf 1946378253) (lf 136348770959466) (lf 936845484885590064) (lf 1946378253)) (node (lf 105565935550622) (lf 1026919679543509044) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025195727) (lf 1080983764853407834) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457353) (lf 7453151213295266594824) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1677860873) (lf 116557292929035) (lf 9127378952) (lf 1677860873)) (node (lf 1368103) (lf 83571340132376) (lf 1368103) (lf 1368103)) (node (lf 981896882577490058) (lf 1080969471201902650) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826572574799) (lf 1130517865612050452) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14026940553) (lf 1026919677798285323) (lf 7969930269934786052116) (lf 14026940553)) (node (lf 12819243183) (lf 9150449837458353291292) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 8265096213702441074752) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781943) (lf 1130511269615927332) (lf 16577781943) (lf 16577781943))) (node (node (lf 819742003734659206) (lf 1026932874287022156) (lf 107756837699616) (lf 819742003734659206)) (node (lf 106115288719541) (lf 8043645206227906461748) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493337) (lf 1026937269984608340) (lf 123709622493337) (lf 123709622493337)) (node (lf 3408153) (lf 1103500669115629636) (lf 3408153) (lf 3408153))) (node (node (lf 4228128799) (lf 7084360455804573614104) (lf 122058139484230) (lf 4228128799)) (node (lf 4765294659) (lf 1008906378532044854) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 9150666050922397696102) (lf 123710025212121) (lf 123710025212121)) (node (lf 3490133) (lf 7969669054559328321544) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 909801896485847048) (lf 1335429)) (node (lf 53328528744465) (lf 918817891968040984) (lf 114361960628286) (lf 53328528744465)) (node (lf 125908377182403) (lf 8043699250522946633782) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 138001058430984) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479126669) (lf 83571944112152) (lf 76970511826956) (lf 112710479126669)) (node (lf 12416508041) (lf 810733698726395932) (lf 12416508041) (lf 12416508041)) (node (lf 130306155323589) (lf 123151745466426) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507124990160) (lf 1103500666028621846) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 29139004497941) (lf 1035927976698888203) (lf 12349259798) (lf 29139004497941)) (node (lf 1581233) (lf 8486511165991677591580) (lf 1581233) (lf 1581233)) (node (lf 1531272257522401300) (lf 8412724209487914467392) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884563640382) (lf 1130500274902138922) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119309428007063) (lf 136348502523990) (lf 11006427172) (lf 119309428007063)) (node (lf 4228341803) (lf 8412670159695316156468) (lf 4228341803) (lf 4228341803)) (node (lf 9224371956933029609626) (lf 1026940568519524438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 16845979722) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 7453250292487068925960) (lf 2483101701)) (node (lf 11476967587) (lf 8412580072309605793816) (lf 122058944790596) (lf 11476967587)) (node (lf 5436399685) (lf 1080963973643943990) (lf 5436399685) (lf 5436399685)) (node (lf 13208400242012121219142) (lf 1130485979237498892) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302673) (lf 864776894657298439) (lf 675621312663830548) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 7822239228152575868956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 1080987063388209210) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 1130514567479771162) (lf 2056439) (lf 2056439))) (node (node (lf 117108525703317) (lf 7114014731) (lf 8191327228716233981974) (lf 117108525703317)) (node (lf 12148170915) (lf 819754092120686644) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 9150666030031676768320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 1130517867491098672) (lf 3383707) (lf 3383707))) (node (node (lf 120407194837147) (lf 1117015862219309152) (lf 114360350015526) (lf 120407194837147)) (node (lf 69823350956087) (lf 9150566944242804670516) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690001999) (lf 131949851967574) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424567) (lf 6124949611188743929864) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 7231979435594699227144) (lf 13221666949)) (node (lf 15369281699) (lf 8412670144302153367576) (lf 122060286967896) (lf 15369281699)) (node (lf 58829979623499) (lf 1080963973644107830) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177957) (lf 1130485979774369812) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 864790088797028363) (lf 101165002440724) (lf 3288473613)) (node (lf 3288719403) (lf 85769020981276) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192781) (lf 131949851967546) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 138002668584992) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238650343447) (lf 1026926274868150279) (lf 104465953177632) (lf 30238650343447)) (node (lf 11437260579116744491030) (lf 98961818337332) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426882073) (lf 8412724216084984234060) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 138001460543550) (lf 3293455) (lf 3293455))) (node (node (lf 10477894764999764770828) (lf 7084252369413516525592) (lf 972881985465417790) (lf 10477894764999764770828)) (node (lf 1581121) (lf 1035926878798266420) (lf 1581121) (lf 1581121)) (node (lf 123160269373598) (lf 8855464099248444571744) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342667) (lf 81372987424776) (lf 3342667) (lf 3342667)))) (node (node (node (lf 684626317392527492) (lf 702645106632753163) (lf 8191291192222633558024) (lf 684626317392527492)) (node (lf 10846928735012479320070) (lf 981868288764755992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 112155958018106) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324303) (lf 16845537300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1543675923) (lf 98965107064884) (lf 7969687076654419230742) (lf 1543675923)) (node (lf 16040452267) (lf 918820093004709916) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898653840) (lf 8855392024062220468288) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 206716307161176) (lf 16443015204) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346069) (lf 116557292945492) (lf 13153894432) (lf 48929945346069)) (node (lf 106115288719513) (lf 864790091615698996) (lf 106115288719513) (lf 106115288719513)) (node (lf 123159866671256) (lf 1117009263874195540) (lf 123159866671256) (lf 123159866671256)) (node (lf 3195163) (lf 16845930564) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 8264952076524132401176) (lf 972891881070067792) (lf 6375596059)) (node (lf 14161584323) (lf 1080963973643714614) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764496) (lf 136347898544234) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424599) (lf 693629111553441800) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 693629114103578632) (lf 286725)) (node (lf 12819095707) (lf 9150395792063801491480) (lf 14899675230) (lf 12819095707)) (node (lf 1613893) (lf 864791189785149494) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1130485978969063432) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 810731505138958360) (lf 130851011411976) (lf 1155211)) (node (lf 12282290339) (lf 1008889886529028120) (lf 12282290339) (lf 12282290339)) (node (lf 1495237412451287052) (lf 1080976068271767610) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436235950) (lf 1130494776001740822) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5570224147) (lf 1116991672963498036) (lf 999881586956828694) (lf 5570224147)) (node (lf 1450033) (lf 8855392004271011168284) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 1026926274868330560) (lf 5839151171) (lf 5839151171)) (node (lf 1121531563521802424) (lf 1130507971215212582) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48930482233365) (lf 1117009264881107028) (lf 13959299104) (lf 48930482233365)) (node (lf 12953526453) (lf 918833285802065972) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 9150593983432754987092) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 134704670638150) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597575) (lf 3506533) (lf 7453223270889304653832) (lf 1597575)) (node (lf 87046201075363972919787536) (lf 1026904284635545624) (lf 130854635290686) (lf 87046201075363972919787536)) (node (lf 1026937276964839618) (lf 954863182332723254) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 195719848296484) (lf 137997836664840) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 13758603405) (lf 1035911486239457304) (lf 104463000387596) (lf 13758603405)) (node (lf 828759099600830600) (lf 8043591149838238384156) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886822541) (lf 8456421434) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 1130534358420930582) (lf 974947) (lf 974947))) (node (node (lf 46732801187861) (lf 112155286781963) (lf 104463671476246) (lf 46732801187861)) (node (lf 16174686353) (lf 8486529180390187106332) (lf 16174686353) (lf 16174686353)) (node (lf 121510599237781) (lf 1008911878103760960) (lf 121510599237781) (lf 121510599237781)) (node (lf 3219847) (lf 1130514568553513002) (lf 3219847) (lf 3219847))) (node (node (lf 828746454143238280) (lf 1035947770123173978) (lf 999900283486847014) (lf 828746454143238280)) (node (lf 11584834533905444192282) (lf 954862085505450036) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832853197) (lf 1026943867054456918) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 1130534362313244752) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 7969786148149640167432) (lf 2483200005)) (node (lf 1351717) (lf 864774699795087384) (lf 999917870841004102) (lf 1351717)) (node (lf 5973270537) (lf 981884782781349942) (lf 5973270537) (lf 5973270537)) (node (lf 1108016365720846502) (lf 1130496974353940492) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695883) (lf 981870490002604060) (lf 7010456383720266088468) (lf 1695883)) (node (lf 11476967565) (lf 819740901202378780) (lf 11476967565) (lf 11476967565)) (node (lf 14027448523) (lf 1080989262411497530) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 1130534358689366042) (lf 2056403) (lf 2056403))) (node (node (lf 117108525670533) (lf 8456192007) (lf 10335027226) (lf 117108525670533)) (node (lf 3557072917) (lf 8043600170231632674868) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215052822) (lf 8486457149184428113996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293449) (lf 1130534360165761072) (lf 3293449) (lf 3293449))) (node (node (lf 981870491076804746) (lf 125352782102539) (lf 11409080362) (lf 981870491076804746)) (node (lf 69823216672815) (lf 8855446060660679245876) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 8855446081551400173658) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309887) (lf 76974940848136) (lf 3309887) (lf 3309887)))) (node (node (node (lf 319495) (lf 3408255) (lf 7453367386077380771848) (lf 319495)) (node (lf 12148056197) (lf 954846692342661144) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385855918090) (lf 954868679756480570) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941709) (lf 1130500273425743892) (lf 1941709) (lf 1941709))) (node (node (lf 3288604689) (lf 98965106901044) (lf 882786895523250196) (lf 3288604689)) (node (lf 4228243499) (lf 7822284264148849655836) (lf 4228243499) (lf 4228243499)) (node (lf 101553901350691461298487312) (lf 8265060184905422045248) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800663) (lf 2056224) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279848181766) (lf 105560230330375) (lf 122058139484192) (lf 84023517546408279848181766)) (node (lf 105015777091735) (lf 98963160514612) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385241) (lf 8855464088253328293964) (lf 5973385241) (lf 5973385241)) (node (lf 3277077) (lf 1130525565012131902) (lf 3277077) (lf 3277077))) (node (node (lf 120956816408724) (lf 8486204919017992585240) (lf 936856486981271620) (lf 120956816408724)) (node (lf 106115691389105) (lf 1080962875072053300) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018385) (lf 8855473108646722584676) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490125) (lf 6493929528659879837704) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 84671522357256) (lf 286739)) (node (lf 14966841503) (lf 7822239225953552613400) (lf 7969876249829001691198) (lf 14966841503)) (node (lf 5704884293) (lf 8486367065097252634678) (lf 5704884293) (lf 5704884293)) (node (lf 7181492323) (lf 1130493675550572552) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155085) (lf 83566776221707) (lf 828744804203675660) (lf 1155085)) (node (lf 15503646887) (lf 8486529178191163850776) (lf 15503646887) (lf 15503646887)) (node (lf 130306155323595) (lf 1008922871206674490) (lf 130306155323595) (lf 130306155323595)) (node (lf 1974385) (lf 1130507970141470742) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 864791188308672523) (lf 7969786155846221561878) (lf 10403111059)) (node (lf 11216124835161333678096) (lf 1026906483659030556) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916691) (lf 1116998268757917760) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 1130517866820010022) (lf 2056413) (lf 2056413))) (node (node (lf 10330573011789929414664) (lf 119855827861590) (lf 15972810784) (lf 10330573011789929414664)) (node (lf 16711622837) (lf 8486421107193269551156) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224209946) (lf 1035944469642133588) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178789) (lf 2007110) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3359083) (lf 6494001586253917896712) (lf 1335443)) (node (lf 2885984291) (lf 1116976278525132824) (lf 13153910852) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 8855392018564662329398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099004218327990436) (lf 1103500665089097736) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 647185) (lf 83571339624455) (lf 9395814412) (lf 647185)) (node (lf 101166882275464) (lf 810733701947621404) (lf 101166882275464) (lf 101166882275464)) (node (lf 8707854109071898083468) (lf 119853881704506) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 1130496975293464602) (lf 811059) (lf 811059))) (node (node (lf 86321931657363) (lf 119856096297018) (lf 8191237156723686408214) (lf 86321931657363)) (node (lf 1466419) (lf 8855473069064303984668) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1026926276613275712) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293443) (lf 16845717546) (lf 3293443) (lf 3293443))) (node (node (lf 1269787) (lf 1117012563684425818) (lf 104464745218086) (lf 1269787)) (node (lf 532533) (lf 98963160743988) (lf 532533) (lf 532533)) (node (lf 15101304989) (lf 123153758814294) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 1130534362850115672) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 101164197134344) (lf 10000343173)) (node (lf 1315106070263537698) (lf 8265060162915189489688) (lf 114362765934666) (lf 1315106070263537698)) (node (lf 5973352457) (lf 8486529194683838267446) (lf 5973352457) (lf 5973352457)) (node (lf 1108016365720846502) (lf 134699570216972) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433759) (lf 1035913683047514123) (lf 101165002129428) (lf 1433759)) (node (lf 15906152589) (lf 918820090991296540) (lf 15906152589) (lf 15906152589)) (node (lf 16040714443) (lf 1080990361923141690) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 138000520839200) (lf 1728691) (lf 1728691))) (node (node (lf 7822122132367603810436) (lf 918839882200645639) (lf 7674728324857902694426) (lf 7822122132367603810436)) (node (lf 1098979476296319140) (lf 819754095341912116) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882133) (lf 1026932871938097228) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 138002266783818) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 126452897923174) (lf 882802288686039088) (lf 18143888236557)) (node (lf 106115691372719) (lf 1026919678201331764) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658228184424664121374) (lf 1035947768177016922) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211591) (lf 828743704423596040) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 936823494653034504) (lf 1368199)) (node (lf 15369412773) (lf 83569997955096) (lf 15369412773) (lf 15369412773)) (node (lf 8043708269824413548682) (lf 1026926274868150330) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929871) (lf 134700107087892) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456909) (lf 1008905281637974068) (lf 972858889278636052) (lf 11879456909)) (node (lf 7449600047) (lf 8486367050803601473564) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 8855355995265201438784) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986667575) (lf 1130500274499485732) (lf 7986667575) (lf 7986667575))) (node (node (lf 711652314142883974) (lf 105562445430848) (lf 972881979022753824) (lf 711652314142883974)) (node (lf 9076653869361651925142) (lf 7527136372163099492404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 112158642618444) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 134703328313412) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 702645113209454616) (lf 111063023042630) (lf 1302559)) (node (lf 12953567408) (lf 954863182198292534) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315920) (lf 1080989263351119972) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391829) (lf 675614715594063880) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 855758700152094728) (lf 1106053)) (node (lf 53328528777241) (lf 9150404799263056248856) (lf 12751257662) (lf 53328528777241)) (node (lf 55531042086981) (lf 864791192469504054) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 1103478674856214536) (lf 15369789635) (lf 15369789635))) (node (node (lf 9887797112474236461066) (lf 918817891967762439) (lf 84671790792716) (lf 9887797112474236461066)) (node (lf 11208532105) (lf 1035911485635477528) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 1117009263874179130) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317723467824) (lf 137998776188950) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1220629) (lf 1008906381149601846) (lf 936849887629803542) (lf 1220629)) (node (lf 16174686383) (lf 1116978477548617756) (lf 16174686383) (lf 16174686383)) (node (lf 1531272257522516036) (lf 8486484164185122619456) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 137455329968348) (lf 16443031590) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 119307280507029) (lf 125353654517846) (lf 7674728330355460833316) (lf 119307280507029)) (node (lf 136902151184537) (lf 918833288486420532) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245001371) (lf 116556689129556) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 1130522267282505802) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3506539) (lf 8191102041038283653128) (lf 1089541)) (node (lf 6644097059) (lf 864774697110732824) (lf 114362363281476) (lf 6644097059)) (node (lf 5839118407) (lf 1026920777310191670) (lf 5839118407) (lf 5839118407)) (node (lf 56631493189671) (lf 16442785800) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81605370723245044590002182) (lf 85765799510023) (lf 122055186694156) (lf 81605370723245044590002182)) (node (lf 10994520702000933650442) (lf 819740897981153308) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6376005711) (lf 1026943867054456890) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1130511268944838682) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670547) (lf 126450682773515) (lf 999881586957139990) (lf 117108525670547)) (node (lf 3691405347) (lf 9150666010240467468316) (lf 3691405347) (lf 3691405347)) (node (lf 52232775721031) (lf 1080969471202246720) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 1130511270421233712) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 1035951066443415563) (lf 11140644902) (lf 85231410240267290920763402)) (node (lf 35738356244535) (lf 8412697181293080428596) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 125352782102614) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 16846274670) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 999900281473581064) (lf 11074117765)) (node (lf 12148056227) (lf 918817895323631640) (lf 118761215164496) (lf 12148056227)) (node (lf 1477229061658411016) (lf 1035927976967716918) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1630363545429098538) (lf 1130525561656688652) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1187857) (lf 819754097556504628) (lf 972858889278324756) (lf 1187857)) (node (lf 129753781928076) (lf 1008892084880883740) (lf 129753781928076) (lf 129753781928076)) (node (lf 7583965263) (lf 136347495776314) (lf 7583965263) (lf 7583965263)) (node (lf 2007253) (lf 16442245152) (lf 2007253) (lf 2007253))) (node (node (lf 7822230220957885309060) (lf 105562176667712) (lf 11006148640) (lf 7822230220957885309060)) (node (lf 1499191) (lf 864790088797077556) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 8486484170782192386124) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 2056376) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 6641530511643681980440) (lf 114361021104176) (lf 18143888187405)) (node (lf 105565935485086) (lf 1035926877456089140) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195679) (lf 119855224012890) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490121) (lf 7674512142180183867400) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9739988966106397196292) (lf 9060401163) (lf 7674755336560062316552) (lf 9739988966106397196292)) (node (lf 30239724199971) (lf 8265123213309972791320) (lf 30239724199971) (lf 30239724199971)) (node (lf 981897982089117834) (lf 1116998268757737530) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826572574767) (lf 1103500665894404116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14027202705) (lf 1026919680415924276) (lf 114359142055956) (lf 14027202705)) (node (lf 16040468655) (lf 864776898818342940) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360118928) (lf 8412670166292385923136) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2039929) (lf 137999715713060) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 1035940071326973959) (lf 936856480001851424) (lf 1253401)) (node (lf 12416639157) (lf 8265006135112823734324) (lf 12416639157) (lf 12416639157)) (node (lf 136903762026649) (lf 1035944469373567060) (lf 136903762026649) (lf 136903762026649)) (node (lf 3490073) (lf 1130522266879852612) (lf 3490073) (lf 3490073))) (node (node (lf 6375612447) (lf 7527082313574408159256) (lf 1507398) (lf 6375612447)) (node (lf 5033730115) (lf 1026920777309962294) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 1080990362862747750) (lf 123710025212113) (lf 123710025212113)) (node (lf 3539285) (lf 8191029983444245594120) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3375461) (lf 936823494652723208) (lf 1597573)) (node (lf 53330676293657) (lf 954846689523875864) (lf 8191327250706466537534) (lf 53330676293657)) (node (lf 125908377247941) (lf 8486421108292781178934) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1130507969201946632) (lf 1876069) (lf 1876069))) (node (node (lf 13758505101) (lf 83568655269899) (lf 999876089398689804) (lf 13758505101)) (node (lf 12416589989) (lf 7084360458003596869660) (lf 12416589989) (lf 12416589989)) (node (lf 114912724033677) (lf 125351037157434) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124990128) (lf 1130522263792844822) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 46731190542357) (lf 100064887291958) (lf 1071957876451164182) (lf 46731190542357)) (node (lf 1450129) (lf 1008892085552283676) (lf 1450129) (lf 1450129)) (node (lf 119311307530437) (lf 8486511185782886891584) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563509310) (lf 138001058709546) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 101715094446217) (lf 9060728918) (lf 114360215797796) (lf 101715094446217)) (node (lf 4228341787) (lf 8486457135990288580660) (lf 4228341787) (lf 4228341787)) (node (lf 9224362949183415074970) (lf 119853881704534) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 1130534361910591562) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 7231916385199915925512) (lf 4630585349)) (node (lf 11476983971) (lf 8486367048604578218008) (lf 130855037943876) (lf 11476983971)) (node (lf 5973270597) (lf 1116992771199778870) (lf 5973270597) (lf 5973270597)) (node (lf 13208400242012121219110) (lf 1130488178260787212) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433745) (lf 864776894657298443) (lf 7674521155976508391444) (lf 1433745)) (node (lf 95668988559498) (lf 819740899860201500) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 1117015860944044090) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1130517866014703642) (lf 2023651) (lf 2023651))) (node (node (lf 99516071190661) (lf 9329000506) (lf 118757322850326) (lf 99516071190661)) (node (lf 12148170899) (lf 7084369478396991160372) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 1080969472141819968) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 1103500667773452336) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 1035953265466703883) (lf 8191327237512327004198) (lf 120407060603027)) (node (lf 34638576148527) (lf 981883683269722164) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701911) (lf 136347898544214) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522871) (lf 6493884492663606050824) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 7674701293364533772296) (lf 13221798021)) (node (lf 125906229436579) (lf 8486457120597125791768) (lf 130856782774366) (lf 125906229436579)) (node (lf 58829979639883) (lf 100064014712886) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177933) (lf 1130488178797658132) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 918833285130780683) (lf 936849887495585812) (lf 5435957261)) (node (lf 3288719399) (lf 1080949679992553500) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395921) (lf 136347898544186) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147495) (lf 134704670638112) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447000599) (lf 1026926274868150283) (lf 107764488110112) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 981883680853540916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288981) (lf 8486511192379956658252) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 1130514569895690302) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 7526974227183351070744) (lf 999903583229689918) (lf 86322065875085)) (node (lf 4362592305) (lf 1080962874132480052) (lf 4362592305) (lf 4362592305)) (node (lf 1008928926708908190) (lf 1026943868799320160) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375437) (lf 5682272789415183171592) (lf 3375437) (lf 3375437)))) (node (node (node (lf 106507) (lf 702645114081869848) (lf 114358336749576) (lf 106507)) (node (lf 10847144907794593103878) (lf 8855419023669752184856) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 981896874993221690) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324271) (lf 1130534358286712852) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1812111379) (lf 98963160465419) (lf 101165136347158) (lf 1812111379)) (node (lf 12819226791) (lf 8855355975473992138780) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 9150539929242110165056) (lf 1728595) (lf 1728595)) (node (lf 25233924184) (lf 1130534359360454692) (lf 25233924184) (lf 25233924184))) (node (node (lf 18143619768329) (lf 116554004594699) (lf 114354578571296) (lf 18143619768329)) (node (lf 136902151184567) (lf 8855301945472603127860) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867454554264) (lf 116556688965716) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244315) (lf 1130534361507938372) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 8412526029114077249560) (lf 999913478834339920) (lf 4228112407)) (node (lf 15235326147) (lf 1116992771199549494) (lf 15235326147) (lf 15235326147)) (node (lf 123709958095064) (lf 1117024657439916144) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473751) (lf 6125012661583527231496) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 7674539163777948139528) (lf 548869)) (node (lf 14966579355) (lf 810731504266543128) (lf 1071978769453793374) (lf 14966579355)) (node (lf 5704818755) (lf 8043645207327418089526) (lf 5704818755) (lf 5704818755)) (node (lf 6913040483) (lf 1130488177992351752) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 819738704125280280) (lf 7010429357724455305228) (lf 1269899)) (node (lf 15503515811) (lf 8855446045267516456984) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920055308) (lf 1117004865827602490) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131957436039342) (lf 1130496975025029142) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 10134659219) (lf 98964502642695) (lf 10066591766) (lf 10134659219)) (node (lf 62126769446929) (lf 9150539909450900865052) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151123) (lf 1035933474257289280) (lf 5839151123) (lf 5839151123)) (node (lf 136905573990584) (lf 1130511269750145062) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 48929945329673) (lf 1117009265149542484) (lf 999917870841004064) (lf 48929945329673)) (node (lf 106115288703129) (lf 8043699249423435006004) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909840411) (lf 1008922873220038740) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 138003205521478) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204363) (lf 3359079) (lf 7969732104954111623176) (lf 1204363)) (node (lf 87046201075363972785569808) (lf 1035911484024504344) (lf 936856480001867844) (lf 87046201075363972785569808)) (node (lf 954875284410613892) (lf 8412670160794827784246) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307497435301) (lf 1103492968507588616) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7526974222789667537028) (lf 1035911484024225803) (lf 7969876222341210996748) (lf 7526974222789667537028)) (node (lf 101166882275492) (lf 8264952078723155656732) (lf 101166882275492) (lf 101166882275492)) (node (lf 8707854109071898132676) (lf 1008926169741606970) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974931) (lf 137999044313114) (lf 974931) (lf 974931))) (node (node (lf 83417800140907063963435012) (lf 116553870163979) (lf 882787995034877974) (lf 83417800140907063963435012)) (node (lf 12953460881) (lf 1026906484061798428) (lf 12953460881) (lf 12953460881)) (node (lf 119311307415701) (lf 8486529200181396406336) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 1130517867088445482) (lf 3227907) (lf 3227907))) (node (node (lf 972861642219094152) (lf 1035947767908483083) (lf 12349390886) (lf 972861642219094152)) (node (lf 532539) (lf 1008905279020646452) (lf 532539) (lf 532539)) (node (lf 14832853149) (lf 1035951066443415638) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 1103503968992739416) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 96766150443016) (lf 4630683653)) (node (lf 55528894275619) (lf 7822338305145354944536) (lf 14496235590) (lf 55528894275619)) (node (lf 5973352517) (lf 8412724203990356328502) (lf 5973352517) (lf 5973352517)) (node (lf 130857387704486) (lf 1130500272888872972) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1302663) (lf 1008892084880637959) (lf 693635711173345300) (lf 1302663)) (node (lf 15906201765) (lf 8855256896282189807644) (lf 15906201765) (lf 15906201765)) (node (lf 14966989007) (lf 1117018059967332410) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 137999715434528) (lf 2056371) (lf 2056371))) (node (node (lf 117110136348821) (lf 9060728890) (lf 101165405093914) (lf 117110136348821)) (node (lf 1387137825643986964) (lf 8264961099116549947444) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 954875278302806092) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 138001461477438) (lf 3178765) (lf 3178765))) (node (node (lf 981871590588432522) (lf 126450951569419) (lf 118758665027626) (lf 981871590588432522)) (node (lf 69823216672799) (lf 9150593965840568942644) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364418639) (lf 9150593986731289870426) (lf 69825364418639) (lf 69825364418639)) (node (lf 3350935) (lf 5534689829625983565832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 581639) (lf 3441023) (lf 7969876220142187741192) (lf 581639)) (node (lf 15369412773) (lf 981868287690981400) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 105558888153146) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1130507970007253012) (lf 1957999) (lf 1957999))) (node (node (lf 5436088337) (lf 98961818288139) (lf 7969876226739257507860) (lf 5436088337)) (node (lf 7449468971) (lf 864776896133988380) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595533) (lf 8412634137495366893632) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800631) (lf 138004682096672) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279781031942) (lf 105560230330379) (lf 1507360) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 1080962874132086836) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 9150611993433217990732) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293461) (lf 16443228222) (lf 3293461) (lf 3293461))) (node (node (lf 120956816408716) (lf 702645111867277336) (lf 972885284000301124) (lf 120956816408716)) (node (lf 106115624272048) (lf 1116991672091082804) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690018337) (lf 1035953267077333092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178833) (lf 828744803935240200) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 747672307484590088) (lf 548883)) (node (lf 999903581552459926) (lf 819738700836945944) (lf 107764890763326) (lf 999903581552459926)) (node (lf 6778626117) (lf 864791191127326774) (lf 6778626117) (lf 6778626117)) (node (lf 7181459523) (lf 1103473177297993736) (lf 7181459523) (lf 7181459523))) (node (node (lf 9887580933094851559428) (lf 83572212318232) (lf 82472767504396) (lf 9887580933094851559428)) (node (lf 8486322024707295297670) (lf 8855464059666025971736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 1026937269984591930) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 1103489670912180246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 864791193341919286) (lf 855785094336987158) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 1035913683047989276) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14698569923) (lf 105561572687936) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 1103500667102363686) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421454856) (lf 123154362794070) (lf 7231979450987862016036) (lf 10330573015638421454856)) (node (lf 136901614280857) (lf 918833287144243252) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558295504352788506) (lf 8855473099850629562452) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 2056262) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3391851) (lf 7231871349203642138632) (lf 1597587)) (node (lf 3422855203) (lf 83571339903000) (lf 7674755369545411149892) (lf 3422855203)) (node (lf 1026937276964839556) (lf 9150539923744552026166) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074083391570215076) (lf 1130522262853320712) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 385035) (lf 83571944439832) (lf 114358605185036) (lf 385035)) (node (lf 101166882259080) (lf 8855247889082935050268) (lf 101166882259080) (lf 101166882259080)) (node (lf 1695823) (lf 1080983764853276730) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 1130500273828397082) (lf 679987) (lf 679987))) (node (node (lf 99516071190675) (lf 123154631229498) (lf 107762206408726) (lf 99516071190675)) (node (lf 3691421747) (lf 1035913684658733084) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 1035933474525855808) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 1130534359763107882) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 119855828156506) (lf 7674728331454972461094) (lf 50029725442067)) (node (lf 532509) (lf 1080962874132316212) (lf 532509) (lf 532509)) (node (lf 14832804045) (lf 1035953265466703958) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 16846143582) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 909828288926007304) (lf 11074084997)) (node (lf 1315106069256880132) (lf 8412634115505134338072) (lf 8191327257303536304202) (lf 1315106069256880132)) (node (lf 1477229061658427460) (lf 1026920777712959542) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 61030076801099) (lf 137998105100300) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695903) (lf 85769020735495) (lf 855765297221861396) (lf 1695903)) (node (lf 96768433094796) (lf 954848888547131420) (lf 96768433094796) (lf 96768433094796)) (node (lf 16040845519) (lf 1117019159478976570) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 16845832224) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7822230220957885309074) (lf 918839882200645643) (lf 7969876230037792391194) (lf 7822230220957885309074)) (node (lf 1098979476296319124) (lf 8855256909476329340980) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106603545) (lf 1035940071327055948) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293453) (lf 138002669437008) (lf 3293453) (lf 3293453))) (node (node (lf 2214830107) (lf 126452293746699) (lf 7674728336952530599984) (lf 2214830107)) (node (lf 864796144030826654) (lf 8855464075059188760628) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105785658228184424395685918) (lf 8855473103149164445786) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227975) (lf 7231790284410349322248) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 105562176487435) (lf 972852292208869384) (lf 1122313)) (node (lf 15369281669) (lf 1080947480969527320) (lf 15369281669) (lf 15369281669)) (node (lf 927853687049044106) (lf 1035933474257109050) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856929839) (lf 137998641971220) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14026940557) (lf 1008905279020367883) (lf 9932685332) (lf 14026940557)) (node (lf 11879702699) (lf 864776897476165660) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353681) (lf 918839885556187200) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130791) (lf 138001058660388) (lf 16712130791) (lf 16712130791))) (node (node (lf 819738705199775878) (lf 954875280248963148) (lf 999903577189629984) (lf 819738705199775878)) (node (lf 9076626847213796245654) (lf 7822284277342989189172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901657) (lf 981901273039814740) (lf 8120901657) (lf 8120901657)) (node (lf 3277079) (lf 138001863196740) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 6715425574329711493144) (lf 114361557975110) (lf 2214846491)) (node (lf 12953518256) (lf 100061329965110) (lf 12953518256) (lf 12953518256)) (node (lf 1585320401457315872) (lf 1080990361923174502) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424597) (lf 7453160220494521352200) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 882780298318970888) (lf 1138821)) (node (lf 53330676293661) (lf 819738703521300504) (lf 111063425695806) (lf 53330676293661)) (node (lf 117111747289283) (lf 7822338321638029361206) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 1130500272620437512) (lf 15369789603) (lf 15369789603))) (node (node (lf 9887797112474035109892) (lf 918817895927611416) (lf 792710503452639244) (lf 9887797112474035109892)) (node (lf 12416589991) (lf 9150666008041444212760) (lf 12416589991) (lf 12416589991)) (node (lf 130305886871693) (lf 116556688949306) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507191877809) (lf 1130514567211335702) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 29138736029715) (lf 1026920777309929483) (lf 972878684648833046) (lf 29138736029715)) (node (lf 16174686383) (lf 981870489130188828) (lf 16174686383) (lf 16174686383)) (node (lf 1531272257522515988) (lf 8855419045659984740416) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826438225983) (lf 16845684774) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715094462601) (lf 126452897726550) (lf 936838887815823396) (lf 101715094462601)) (node (lf 16711622809) (lf 954862082821095476) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 1080980467258097748) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 1130525565817438282) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3285391) (lf 91268592222216) (lf 872488965)) (node (lf 3422904355) (lf 8043645190834743672856) (lf 8191327254005001420868) (lf 3422904355)) (node (lf 6912925767) (lf 1035927976699150390) (lf 6912925767) (lf 6912925767)) (node (lf 61029808136231) (lf 16845438984) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 85765799510027) (lf 675621310113693716) (lf 1187979)) (node (lf 10994736874783047434250) (lf 7084369465202851627036) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449747535) (lf 1035951066443415610) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 134700509741082) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283283) (lf 126453166161978) (lf 10066903062) (lf 117110136283283)) (node (lf 3691405331) (lf 1080949680932519964) (lf 3691405331) (lf 3691405331)) (node (lf 52232775720983) (lf 1116998268758081600) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 138000521019440) (lf 3514795) (lf 3514795))) (node (node (lf 85232590831888008332066826) (lf 1117015861950873696) (lf 7674755353052736733222) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 981883681927544884) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 126450951569494) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 5682227753418909384712) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 12349145096) (lf 13221601413)) (node (lf 15369281699) (lf 954846689658306584) (lf 122059750096976) (lf 15369281699)) (node (lf 1663051) (lf 8855473083357955145782) (lf 1663051) (lf 1663051)) (node (lf 1630363545428901930) (lf 16442818572) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1140957193) (lf 98959939239947) (lf 9932374036) (lf 1140957193)) (node (lf 129754184581260) (lf 1026906483658801180) (lf 129754184581260) (lf 129754184581260)) (node (lf 6510223437) (lf 8456585274) (lf 6510223437) (lf 6510223437)) (node (lf 2007221) (lf 16844898336) (lf 2007221) (lf 2007221))) (node (node (lf 1237015) (lf 105558888153099) (lf 11140382752) (lf 1237015)) (node (lf 30239992635415) (lf 918833285130829876) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 981896876067078220) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 138004682702958) (lf 3244303) (lf 3244303))) (node (node (lf 2214830101) (lf 6715317487938654404632) (lf 118759067680816) (lf 2214830101)) (node (lf 864796144030826654) (lf 8855473082258443518004) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269373646) (lf 1080983765792981082) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162443) (lf 7969660047360073564168) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9731907717) (lf 126452897726475) (lf 111059801817096) (lf 9731907717)) (node (lf 56628540137507) (lf 8412697165899917639704) (lf 56628540137507) (lf 56628540137507)) (node (lf 1679437) (lf 105561572507706) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 1130522263658627092) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 936845489248239752) (lf 1035926877187244043) (lf 118757188632596) (lf 936845489248239752)) (node (lf 11745452199) (lf 918820091662532636) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 8486457142587358347328) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 206716307161176) (lf 1130514568150859812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768341) (lf 1035940071326973963) (lf 972885277557686304) (lf 18143619768341)) (node (lf 101717107974297) (lf 8412580087702768582708) (lf 101717107974297) (lf 101717107974297)) (node (lf 136904298930329) (lf 116555346788436) (lf 136904298930329) (lf 136904298930329)) (node (lf 3522841) (lf 1130525565414785092) (lf 3522841) (lf 3522841))) (node (node (lf 2080595991) (lf 7822230218754297856024) (lf 936859785516154954) (lf 2080595991)) (node (lf 5033746499) (lf 1035927976698921014) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179345) (lf 1117019159881777254) (lf 123710025179345) (lf 123710025179345)) (node (lf 3359063) (lf 82472499068936) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3391845) (lf 972852292208558088) (lf 1138823)) (node (lf 87045020344130017658339344) (lf 83568655548440) (lf 118760007204926) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 918834386655871030) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848542276) (lf 1103489669972656136) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 10537246853) (lf 981868287690473483) (lf 9395503116) (lf 10537246853)) (node (lf 11879620745) (lf 7527082315773431414812) (lf 11879620745) (lf 11879620745)) (node (lf 121510062301325) (lf 126450683002938) (lf 121510062301325) (lf 121510062301325)) (node (lf 1085498367919390896) (lf 1130525562327777302) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 29138736029701) (lf 105557411708935) (lf 855766397270605846) (lf 29138736029701)) (node (lf 1974449) (lf 8855446047466539712540) (lf 1974449) (lf 1974449)) (node (lf 119311307530389) (lf 1008911876761583680) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 1130507971483648042) (lf 3162371) (lf 3162371))) (node (node (lf 119307280490633) (lf 8456421387) (lf 118758262374436) (lf 119307280490633)) (node (lf 3959775259) (lf 954862084163272756) (lf 3959775259) (lf 3959775259)) (node (lf 9224371956382669815962) (lf 1080983764853276758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162411) (lf 1130525566220091472) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 792708305905909768) (lf 1409392645)) (node (lf 12013887651) (lf 864774698452910104) (lf 972891874627551302) (lf 12013887651)) (node (lf 4765294601) (lf 100064014549046) (lf 4765294601) (lf 4765294601)) (node (lf 13208400238163494748198) (lf 137998104789004) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1695889) (lf 954848888546885643) (lf 7969669061156398088212) (lf 1695889)) (node (lf 11879669925) (lf 8264961085922410414108) (lf 11879669925) (lf 11879669925)) (node (lf 6375989319) (lf 123153758814266) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1130522264061280282) (lf 2023635) (lf 2023635))) (node (node (lf 117108257235077) (lf 131948912001035) (lf 122055857782806) (lf 117108257235077)) (node (lf 819754100241744018) (lf 7527091336166825705524) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 103367511432038939215151174) (lf 1116998269160849472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 1130525564072607792) (lf 3211529) (lf 3211529))) (node (node (lf 711654513434574986) (lf 125351439925259) (lf 118758396592166) (lf 711654513434574986)) (node (lf 69823216705591) (lf 8412724202890844700724) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001951) (lf 8412724223781565628506) (lf 53332690001951) (lf 53332690001951)) (node (lf 3391803) (lf 7231754255613330292744) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1105927) (lf 3416479) (lf 7969849198544423469064) (lf 1105927)) (node (lf 1482917) (lf 954846691000483864) (lf 1482917) (lf 1482917)) (node (lf 58829979607107) (lf 1080963974583681078) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974509) (lf 137998641659924) (lf 1974509) (lf 1974509))) (node (node (lf 2214731785) (lf 954862082686615559) (lf 972878684514615316) (lf 2214731785)) (node (lf 4228259887) (lf 1116978477548388380) (lf 4228259887) (lf 4228259887)) (node (lf 7584096337) (lf 7822338327135587500096) (lf 7584096337) (lf 7584096337)) (node (lf 8121147479) (lf 138003205521440) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832446984211) (lf 1026926277485690944) (lf 12348604448) (lf 47832446984211)) (node (lf 11437512780695877238806) (lf 1008905279020417076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769429) (lf 9150593979034708475980) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178773) (lf 1130517868430622782) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230797) (lf 7822122132363240767512) (lf 12752191550) (lf 121506572230797)) (node (lf 4362592289) (lf 1116991671688314932) (lf 4362592289) (lf 4362592289)) (node (lf 123160269275294) (lf 9150666047623862812768) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391821) (lf 675614713043927048) (lf 3391821) (lf 3391821)))) (node (node (node (lf 221195) (lf 810731499300257799) (lf 8191327221019652587528) (lf 221195)) (node (lf 10847144912192639614982) (lf 981868290106933272) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495239061920104516) (lf 1008918473160097850) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438291535) (lf 1130488178931875862) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422724115) (lf 98965375500340) (lf 855766396733489174) (lf 3422724115)) (node (lf 16040452263) (lf 954848888681562140) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 954868682575216704) (lf 5839167571) (lf 5839167571)) (node (lf 136905775325369) (lf 1130496976098770982) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48930482233367) (lf 1008922873824018516) (lf 118753161953312) (lf 48930482233367)) (node (lf 12416639129) (lf 9150449850652492824628) (lf 12416639129) (lf 12416639129)) (node (lf 136354006204568) (lf 8412724220483030745172) (lf 136354006204568) (lf 136354006204568)) (node (lf 3391773) (lf 138002265882694) (lf 3391773) (lf 3391773))) (node (node (lf 6375596055) (lf 8486313005409049673752) (lf 13960151120) (lf 6375596055)) (node (lf 14161633475) (lf 100064014319670) (lf 14161633475) (lf 14161633475)) (node (lf 123709958095056) (lf 1130480481410842632) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490135) (lf 828747002958528520) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p36522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d7c3388d38a7630e441bf83d0a75f08c499f53ad9e5a4ccc04293a7273e3ed425e80831e860be415e802d04524c549d4933f2757039477253a983e207dc75353a78e423a8a9d2c03900e94e8e78586371efd1c86390939ea74321743a452f1a5e20c2a9cfd2e11e2d4e76982869e8e431c847da939b8c6e3e3a9cac35525f14e160728ec8873f0e7c656535b8c6e3c8a9aac2b70f2e21743d04defa6b61e62392c06526fd1c86999939501024b849c3820925ea3ed47a182e11bde3aac118937f0f2a1e5c39087250f521e8415b86511d764c1475e80e90d1e0c2a6f7c70b272a4ccc04092e1270e1aec361864d1f6a3d0c9ce869f27364e7c9b78dee9beb19ac6e84def810a082497a82e10e124e3c6f78dcf199a37d404c8191014a19ec9aa847101a24e129cfc0810e123e4c9c58f0b01d21a3c118933f1b9e06cc666539da72a4ccc97086bb0d8619347da93051f364e6e328839f19954e660f781cd016a02449cbc75310b61d1a9cac2091e5a0be41ea83d906ca0fba9c9c66b165d4e46668866b19954e3e3848dcf199a06c4596419180d61c349c6807b032207929c6c70d009601340f45305898a4c129c5c4bd09823dfa398c0b50e621d72394c72927131d5c05a538584124bd41ea83d907b60d5418787a90e421d4c3ca80b505024e129c3c06500ce3c229c2c1b31d554e0e13e938184520af29bfc23104f94df60738ecca60b02143849304a6f7037c76653798d8e1aec1b783ef07a14dde1fb853b08714dd601682bca6e7130479b52f5810e4bd29b8c7090bc14dbe3478fa2a6db13047c552e1a5c24cca9b5c76d02c14da607c8101262a3ab29b3c07500060582186c30d01694d9604783090e924d4642e87aaa697022c26280d2a5c34d44149935105fa02149a48fb525c207b41068209040a0fbc1e88355052a3a2c9a58f30a6c74d7405a534ba6ae4d2a94ed29d01694d86425876ca6bf34f469a86771a614d763b6935b90961d5a9a5ce1b00c60b840708ecf1d624d2c0be8101253b1d6494e8160a5c30bf4970430d8eb60c34397c72f0f614d660338e94a6af01fc0408eaca6ab03a40708e2aa6a7216c3b453518e160bf4042934905a14d3e031803b01be05f4977c075016a4bbc39e534d8a76059a9a5ce8b1ea2018c26180b49de73bcc706843f1de94d2611e82bca68f18cc21c534587ca4d0e1b183d0a6770d541ed933aa6830c6c1ea533f85ba019405a92f30eae0f6c39483d10f320d5413d533d85fa0f641ea836307dd4cee18492a304f54ce642d8794a66f0f6498383d4a66b21743bd53338e160b4c16b933181120be4996532f85ae4cb611d82bca65712542478f911efa10ec7d2532989961782993c85d0ea94c5e0808063262d4c960729320a6470f5406983db095e4c8610f931f816a4bbc3c1531d8e12070e04381c2a6370f6417983eea5d31b1c35d806b00da0dbc97453198e421cf403a53178ea61d543ab87210e4a1ca43c1877b0eda08840db85b702c54c5610292daa62709ec988c76f106e1e6a987c16100ea4c363b4885b0e794c2e3c2876190ba1d82984c0e525e54c1e1bc83eea60b123c238530381a21782980c771046209ec97fc72f0f3920be42f882ea5fb1e7497dc0b50e5e1d6a97ac70925e94be6118827aa5ef17847d852f5821a071a979c30925e302d43d492ef90b61d4a976c0e906121ea43908753016a12cc7c852eb897e3e42974c0c701920f62973c0bb25cb02f41ec52e38a4e0542420c8690d261cd639a8840a5c30fbc1ea52df81d601ea96ec6db0e761c6a96dc70925b3021c0e3527b8db649ea1e9c6db0df10f461e980cd07a14b5e180868b019e0f521e6c70b079a0ca434e86a309921a2a3dec56909be4aba39cc7390f791c0e36883930e054b563f986fb0e6f1cdc42b473b8e762182969c2150bdd026e04d84aca5a31b7437b52cf8db61c723d9c85f0f651cee39d884d0df54b3637886d106fa1c0a965c6e9086e14fa964c6d10e051c063688700a58f1b6c37d52c58fde145a961c6e70e391ede43187b6a58317b43f6885f10254afe09d81e4a57b140c2c552bb8b4a1c52921c671086e490a95cc15d06b9200636883930e091fbe42987ee8eeb1cdc3ba47bb90c62002399c7330f760d7295bc53f0fd61fde43187f686570fb418cc32b0632034a95ac6ed0aaa4ace0ae8540a5631c64348886110c620ea957c6f7255b17b427dc85110a62052278c4f1017e13ea955c54b255313fc28a52a7803200bc21352a586164a8e3ca92a190b61ea294fc44120e54a7641b876ea53703140658032a533133c069480b90b6202a94bc5ab09594a5633287148e0f1b443835293898e13e2948c5f50e294a3e71485871c654a2e36b82670c61176e04583f92515175e2ed80cf0bad4a3603480f300f54a2e24484c508d94a26370856d0df54a1e2d98714a50b1be43109283909e207e42f881ea50316ac38a527f8d9a1afc101820506d949f622d858ea4f71be438d9279909a49de4318860a4eb1b7c2ad86faa4e71afc35b83830aee1c12938c1110381360e9388d830a9a36a2938c5530abe35e2937c6e10df549b693683a7075e2b72936caf1075631ca935c50b0a1a00ca934c66d0cde02d2933c23d05ee0a3a932c5b70a061622931c55109ae497a930c5570ad2340a6afc4d909be357a92fc437089d) (ReplayFast.packedGroup 6 0x304030870928ee02d43a9885b0e8e51e471d803728f6509472d810928e551f674c941b1d4951ee97a94791c7600dc1038e9f28da081474682e91d02037c0f6806128ee4bba98cd3190ea551e697a82071d3e51b41028e8d05d23a0406f81ed00c251dc05a875310b61cf4a008e5b0072060c03a5477810201f47439475858238eaa36c4bf1d2902be10280cd01820184384835928063b4406f817d00ea1cf439f885b10ba1d4c3b4874928da02bc16e82e31e663c7c16082bd1c9600b4a39c08f28e307240e2546d840a3b440be82071eca07b4030946d1cce03ec0b1853b1eb551be25d80b4a8db081476880df040e3d940f680cf0182018438494010212392c0e2807d039202d425d84b5097e4f347ae546b9e660d64744546985e65012a33d3610ef951969508c70a64f004c05a93270e451e9e40787a6a8c73bb478d932d81124cb2a30c2f50d15516ea2d8ec4a8bf034427c545d80d6082c0b6545b87463cbaa2cc23b05a5515e1778efea8ab041c9eb47d18f8e1f429cbd3970169514e42e94518eaa02d2a27c0df1d91513607e80fb1d564bd474253d38e124f4c0b0808701f20712a25c1ed263a4ea2a24cf1b07463ccaa23c08905ed39260e682c91c9150960bc94249dbf4efc10f4e9d9dbe3a72a22d3bd0e95510e0808160a883140c2db858aa87f16dc6ee543d840a0bcc1ea543b81020ad2a1cc3ad286f0e9c5b25435a5b604240f55433875250c61d68c70a85f4bd436386bb034a4f8c1b6542d8eb61d3c05a84b5097612fc9e68ed8a85712747cf47bf90be1efaa14c06101be07c410f816126c21e1aa13d2db02124bd49fd8e5b284b060c74047318e621fa217bc23d05ee0af2a11c7a700265086407872ca83f006402581eb03894c7e98f8222a83b20dc3ac4edf9dbe3a040c48e049dbf06040bf8e0a9d3b3a7476f817d1c5d506e34b86868e6f1cdc3f9541589f617baa09c3e507a1200e42f880290a3214c42854118eb602d2a06ceb325ea3a323f6d2f51d6119fe3ff881910d50f3642f87ec851350341e682890cfd4f7e25f8f5a85130a247b453558e16034c34380ef0d454d2615e8f1e85134bd49a4935527be1b1c35d870b05114d269ef86c70d761c2c950828986e20db41449349282919fe1e68eb30cfe506c950c3db2826504466b479f8f3e4a84184541ba81a0f34759867f26ab0fb4a0c467f8cfe503475783cd1d660b7c36386bb06aa0a24755836b00ca0de49aa82fb1d8a3a9c0f983e101ca259c97984c11d714d560328ead26ae4d5233fd40d283619fc755541ba7be4d2438582d105263ac2a0cd41318e119fea0683cd04e60fb433f53df8e1602249b4c08505a519fe33f8ea6a54b019497c827b27023ab233fc3cd1d560194a068eaf1d660b7c0f983e101ca31c44b38d3906124bcc1df87ad095e212c3cc828127e619fc76243cda81a4ffc39083cd1d5e4da4755806505ba4f7c1e883d525ae0d5406786330d0e3a9c140868d01ca4a929efd40d079a3abc9b4872107de4ffc9ef5417819e4fca9b4d333010a4ffc385934926d2505614982d0a81f0f94758540da81a4ffc18d83d5040a3b0aa06cec3281a1b1c35d92f5281e0a5c1b88f690636504ea0983b5077e34e2a09cc5d076e303aa07d2f506361b1c35d836d281a503c6078d39077e3d1aa07c6c70d760db4a068f47076e0ed462e540d8d8e1aec66b831b062231c4a068ec325ea504c1b6940ea827335c36386bb052e0dc45fc83bb1ed150361ea82051d623a9c9ff93b105464f94a068a28a8230eec5fc540f97f20eec7a3540d9cfe05f470343cda7fe08141e693b51e61502e37285bd0e394eae9d58f5ca8133d7425e8f6aa80f4ffca02c20507b14bd610192f4a803021c3849400a807021c38480370072392c7339401821207740e253ff86024ff61798720879b081497a86c70d760c143908301276a0f641ea83cd06dd4fee0be81791cbd21864318861259d4fe675686511d754a3e9478e06a7ef136c22d8f92a7eb1a8c34353f38d861aec9ee53f18992034a9f7c2db05ba3bfa9f6c4cf0bb94da6182872107de4fb21e6c28d079a1a129a6c0631e563c8c9b481ff26994fb61e8828d25ad4fae0318f2d05b64bc47d784bf097638949e88f7ea7d31b0c35d8648a7cf12fc78453e584120d941ec53e382124c529f0c3d906f60f529efc6c30d764ed406793dd8c921a2a9ebc06b04124f5a9edc3050e414f6676c81f11d2d4f5e1b2816aa7534ea473f81ef1d014f560f68ecb03de07c475692f51d0d4f4e0b0810101f639729e8d3ab1d2a00dc9e7c17d00e94cfe04482f9057a08a499f53cd8e1211c49d58477279700dc04853c9846218dc141535b80ca4be49ad8280a78f37bc97c53c590961e629e1ce871cc6384c9e0c17902c14efe3c393bd90961d029d2c06527494eee0be821ea7731304784539f80c602d49ae8166a6f31c249bc4721a5c21c8478b53798a76178478947218e424b849cf9378a76f03a405a539fa73e3ed47a192e10e161b0c35d93b70d3a19147cd939b2666097c982936f199a0ea45eb53b7a73e1c2c7cd82d101161c2417c82bd006211d406793b587aa4ebe1bc83d8a6ab08c49aa92f8a75b033c1ec53ab8e12022c2388e4f091e3e0a9d3c0e501c2382a9cfcf4327563ed49d693a7273e12f40418f43275e07c477253b39a5e)) (q (ReplayFast.packedGroup 6 0xb8ca43416580c205f40f6816528861da442d873d0ede20dc3cd817d01be07b406780cd00c2521c03a82dd05c60bac002803b28c609fc16086330d163cba0b2c17d01be02bc0f6948705ba0b8c75782c11d5902be0f680cf019a030438486c70d764bd41028207015e31141dc816506e2513c7828f131d921f3c7758eff057a00b401881c508ea0724785808313220f84a418f0129020b0441b8e430e9a023a4c8c17d0f9e513c10f94290f12513441b8e610e9a50040478e4282cb31141039447269e1d243e581648e931c34040807d01063b2c7228f251e464c1429d85ff1e4e17a44c84165a69e511c1dc8c45040e08140f6806102ca3c7c76580df02fa4c3c05a87570e92212c001936aa61f511c76580cf019a1c3417682df1e5e3c6c34386970bfe3c9c79185e90a7636b41e08c9a8e933114a238ecb02fa037c98c4165988a081497a81ed01820184384874902ca50940be8ed11de6397c1728037021202d40e287530392216c3a3808e82cb1d241dc8c45040a07b403081650006500c0b082e526c505963a483b9188a07b406080610e1205940e280f9261d1d2603780df274e035c3a48ecc82cb01bc0b2947f040a05949f581ed28e3018497753eb85ca0b6c7994165a69e31140d68289040e08140f680cf019a018438681650e924c6405a82e505ce0acc7688f6b0d0e1a5c2ff8f5f1eb64dde2f4853b19354c6603093189de738fca008e5e8e9306b414480cf019a037c0718edb1c7e4c147798ed882cb072406b934f0772311410281ed00c2023c3a58749109621743b6875502ca02d429d82e51eb54d3ea2383b9188a081c10281ed00c23d947708f2b01be0204172934f016a1d4c3ab885b10961e0c3b6947107c23d4414b8f3ea69f081c06780c10e124dda1dccc45015e081c10281ed019e030438483b91e263d9477094471e563d4404082e505263be49a79377a6ee4f3e7cb84751f160fe421f8f76a6ef12e47c543f18ca23e5a1dccc45015e08140f680cf019a0304030870907e2513c7828ec902fa4f9c3e78eeb1dfe0af40168031038a11d40e48f0b01060ee442e8749011e390c1608f0107c20b7c97943b98eaa1e1405a83b9043d3bae05787cf27ce3114764817d040a3c14a2781ed00c2020417292ee8f9f00dc01c8e43280239821f8c3f10f9712fc7c743f1988a081403083f10f96216c39e8eeb00761f3c9bb8ed08f9f3bac01d83f10f96216c39e9447188a01843e78ecb26ef037c9e74f5785da3cba3e7c3f10f9e212c3ab81ed00c201bc04082e528ee02d406f93a7052e3b32779c65128363b9a775c3f10f9e212c3ab820503da018477982931dd63bc4763808105ca4dda779c3f10f9e212c3ab9447040a07b478e8ef3010251dc7784ef3840a3114a238f1d07e21f3c42587570f96216c39e8355035a0a2410392f503da033c06680c700de1c2c11c828f05223bcc7a680830ca23d5c343868d0d461344a3b8ed11e66037c9f5547780c20b94767937781be02d29a3c3e1061d3bce06780cd0d861aec32186870e161a8c748d30505a50fc674883f11de60a4c7aa4ef3819e030403787091dee11d41fc8ef29dd7511c78e82931dd50fc66228061040a0d5474883f1288e4ddc79643f1819e033406380c10e123d7423a8f5b00620fc429d9347051d4dde0408c4503da0b949a78ee49d23511c62281ad051208140f680831d22194478f8ecb05da3c74149934f1dd53a461aa8c4500c23a44a3b863326ee3bd41498f4a9eaf3bf41498f56a8ef033c06680c7051e1a2c11c8efc9d23020ca238c45040a07b406780cd28ee1a2c041944700c218cc9bb8f5b1dae3a4479154779ed63b9c7978e9185ca4d3a622d2f51d45243606780c10e1211d474a83f9087e3a42057c207040a4bd40f68061015e31147408e8d1d3e037c174946d121a51dc05a875710961e64a16c0cd01824be413d93811d0d243697a8205188a3a341748e8101be02bc36386bb04e60dc403083ed1d120f844869478988b01bc622942d28ff037c9d38ecca85b02bc10392f503da033c06080610e1251fc1749487284a05f472f8ee12802042471f81c500fa0724a45879d101e50b2a45c0cd01824be413d9489a7023b2aa43c06126ce203c3ce827b001a00149874c45815e081c0f680cd01820184a3f82e9290e3114770817d26ce203c3ce92f904f64e04795536780c21d143b89366a90f51fc17480af03da018406f80d71c7e50041608e5f1d9605e407d92f926220582622d47f05d202bc0f680cf019a018462288370eb21e6c13d8281001618cc05a868b25d7130c9754c45815e3114a408ee49bdf37bc1404c458f121dbca3f80af25ea081436386bb04e60dc406780cd0e123114a418717180e51c4a42c3290d0e3b9aa3fc0af25ea081436386bb04e60dc410381ed0182018438494031da23d9406f817d00ea1cf43a0874310b6212c41b87690f0e52040b08165188a03e42de947ea9071c2462283b717e152063c4876f03da0304030870902fa05840b280f90b6e51fe0e281c9044151ee41b87c2a8e73b2c15f8ec6a8e307b406080610e1205f40b0821f01f251c2057c0af040a4bd40308e811d1a037c174947307da51ac1f0947912420efc4b55479a5ea3a041028e8d07c2081c74f946d03da4bcaa39d2f5040e3a7ca3682051d1a0ba474080df03da) (q (ReplayFast.packedGroup 6 0x1f043ce880f0eb61d1405a845d096e13049e88e968f830ba43a7827c82af00d41058e8502ce083474682e9019e0334030815704fa18cc3458ea50e9f18dc74a4167819a03041148231057a3a1a0abc061006a082c1068e8d015e39fc7428e8101be055c03f82e90d8e1aec1b881ed019e03343ce8795101e216c3ad87a902ce51ac1f6830f28321a3493486871d49059e10580351d02037c0578e7f00fe3a141068e8d05d207b4030879d101e1d6c05a879910961f043d1874f019e033436186bb02ce3a1c11883a307960aec33d84d3a7ba3a920b3c0af041639fc03f8e8101be0b041dc8e3a82af01fc17481ed019e03340608709285a1e743ca8799101e216c425875b0f521f0405a83c907463a1c15e803108ea0c2474b8e89097a12c4a3e4035806a134c0ab81669cbb130476b420f819e033434586870c661a34107828082cf059c01a8ed09c93194478f477185d6018407080b50ea61d5c42d884b0f521e64187827d0d1a19a431993b28ed30b7406780cd0d161a1c319868d04fa083e951830e82cf033401a87711dc2083c26980af019e3a9c0b3876905ba0baca428ecc980f0c8c3434769819e033406080611d9e0f9476680e10ed23b9c34586870c661a3418787ad10961e6413e937f2911211e15e8eca8ed3199c390420f806a02bc10787710ed23a9a3b8c20d1da11da601a820f1dc20f6c0b38ed08e83217c42386b082cf134c01a80cf019a0f441aa816705ba0bac7668ee7063e1a1a0b3c061020207b4a45879d101e1dc40b3853b1dad083e269803502af055c05783b31d4e083c1ac82e902ae07b4030806f0e823a743b494428efb08c41d182b48e8301fc3848ed70e824dac76d47698ede20dc3cd948a8e8307b403080e3096602d43ab884b0f32522a269c0351d9109fe3849483076a0eec65941cf8e12301c68c83bf18d105962e28c66806b1df40e7803502ca09fc1aa94131e0505960e780cf019a1b0c35d93dd0e4100d6106817d01be018472480350f0e1e2442588370e821db43d7807502fa07b4030800302c6059479f853b1e6d059606f8eee806b3924106817d01be07b40308225043e07240b2876910b61cf43d48075006a00dc01e8eef1e7e17a405d80c11c8e3cd49b38f3a82cb07b406f817d043e0724112930f02ca0d541e88e4907de083405780bb0182018472e807f020207347b181630f5a1ec4775884b101e3cfc72a8ef90e821d6c16e8055014e01d405a803d09a650ac7bb4e5d9d523b042f38eeb1d7e058c07c80fb1cba01641a581a102954c3e0b2835507a239241f7817d01be02bc0f6806113221cf43a0885b10961da43c387ad044a3d8c7778eae9ec708340f6810102c63bac79f8eef85ba0c22775c7090b6e16f49d88a7e9c9305941aa820d02fa037c05781ed00c2504c7588f510202392477789910e7a216c3b481630a763d2a724c0af1d6201fc0be80df03da033c0608061057e392478e821f262e0b8c3c480b5106e12d425d84bf0e9a4f347a6499180c23baa0e7c77d02fa02bc0e789911d660404a1481c91ec526460f681cf132205f406f82e9290d26460e780af0efa05f406f81ed00c23aac782944326c61db4721884b0f824c3c77f82e5077b0e8c1e441cf82ae02bc107877d13223aac78281cf07794c3e03082c1058a3c0477482df00760c2403a93bd0f590ef69b18e43015e3aac3be817d01be07b410f930f0f120ef41d188371dfe1ebc16083091e014d8e0578eab00fe1df40be80df03da073410f8789106e1d3401b808ea61f040403f930f03692646057817d01be07b4030870d06b23acc03f810126c607240f38991043e0fb43c387890582212c41b8f1f0eda1d641718163016a10d47ad536386b23d8a3bec3db04fe0d541e8877d06b226447b15349819a0304114823126913d8e0ab80af041e1c249a78f5f26c63d642258f6326d717dc2eb5363815e3acc080807f02ae083c0be80df03da033c05d806126c6058c3b4885b0e8e1e0c9b582210bc613cc23b849d2796392a9b5c0bb0182072c0e68e671c96014c9b3c49d014d4d8e38493630bad2646057835507a20d64759810102ae083c0be80df03da018438481c9132208843c3884b0eda058c2eb934f1ebe4d8e2fb8f630a723d6a9a7c4431eb52646057835507a2055c107870913214c3e384877b10ba1e1411089918bc6175a3bec3db04fe0d541e8817d01be02bc0f680610e1a3aac782807f02020ed41dd8f03145e26440e481e5036a04ec0d0877d0ef6325c788884b10ba1db43c281630a9208824c8c0af1d5602ec060870d15c2072c0e682171cc2390c65f80530342029c7888603093a112c783427f82fa037c05781ed00c20594755807f28861da43b7885b106e1cf43ac827f016a26447748eeb807601d24c8c0df00c201d401b8e4305923c0416293ee877300dc775427f819e033436186bb27724f7478c416582fa037c05781ed261e0594757827f1d520afc1dc8eac84ff05f406f80af03da033c06680610456521c9b382eb101e3b143ce827e82cb07b4987816502fa037c03094430ed2216c39e89911c8e00dc03a530f82fa037c16e9486932301840be81ed28861dbc41b879b0ed2216c39e80df019e03344c8948700ea0bac002803b188a09fe13f86330d153bae0e6808e988b3cbc15f8efc932305f40f680df0773) (ReplayFast.packedGroup 6 0x2ae78d86971e4d00d63e580e101be00d4766936d0f96037c06b8e3f01c63b6c9828ed9006a511c76587c11dce19443848ed101560e8c1fa8cad1da6116424e8c8281571f2c06f80d71c7e038c76d93051db200d4a238ecb0f823b9c32880e11d9a02ac05793571da2059c1d18ee104163a04080942305223b1aa11c061007608b4a1182ba8f831f2c06f80cf019a1f04343475d8eba02d2a2dc3a30571513e74f85871d2d513642587269ed73d5c78f82e71ed550b621f83f91eb150ae23b8470a84b3b2c0e58e62a7a3110c79353cf82f2058a9e6c06102fa058a3e5c0350f964f2e14b8f54a76700d4a2380af27630a249fc8ec4a75719442334f5785ca3d5a790c43f1e414e2e2218fa2a6db4d14767536ba68a3d4215cc6510571003e17283a3001e00440dc845f05751f2e7a187cb1dc934f629d939e8f9700d406780cd0f961a1c9708d3d07c23da269ec7cb006a033c066868725c20fb469e94471efa02bc9ab81ed00c21c24385936d26d6516c6348c7105a64bcc976845d1f4a4c147ce536b815e00d4a23935703da01849b5536d815e00d4a23935703da01847b5936ba5e64d9e33686731a714d8e0be94289a7b00d4a2380cf019a1f2c34392e11efa0fb405781ed00c21c2c69e9363011a0b4a69ed357061a34f46398d350cf6516c7b55363819e0f847b59363096e12f426093aaa6c702bc01a944726ae07b403092f0a69305f4a215343a7163e4425c8f9ca62f1d4c05a4b17a60a3d723e5c70b006a1a8c3e5868d015e511c9ab81ed00c20b4c9828b171e563c8c792820d09724c5a58bc70b006a1a8ca2382d3260a1f2c34680af26ae07b403082db268608347b48b1707c23ae475d84b906194d0e01a80af288e4d5c0f680611f163e5c25c92f0962f0b6c38580350d46511c16993050d1a02bc9ab81ed00c21c241f68f6907c20e8c1868c6918e211747cd47cb8f961a340578035288e4d5c0f68061162e4c5e9788f7da7d60b7c78f4b17806a02bca23935703da018458b934307b63df416d830c9efb00d4777d4471e592c5e01a8209288e0fbc1e88355162e0b6c78e4b17815e00d4a23935703da018405a875710961db4751817d28863ac24b5d3571d5a08c47754847897e3ae23e0c0e101c63b3434b8eda82af033406082290462211a01ac0cf019a4fcc01a820902ae1d3e3a782eb05da3c123a7cf1905d23daa0abc1571f690ee621f8f7c82af1d3c01a820902ae02bc1dc8f131eca3b043e08f2b07464db43e08f2b046202bc760807f03da033c06080610e1202d43aa885d0f420aec32893ce8f8302bc760807f03da033c06680c100c21c2415e8031045211d47cb84bd0ee33bac31b8f8a87731d3c01a82090e120ee41f687c112d63bbc3b88ec91e0a3c2c7808717162d1dc63b8820907da03340608709045208ac9a482bd28c61c5c7658f25162f0f842c38d188ee3130c0f6806100fe02d43ab884b0f3208241f68eeb04f618dc1aa8f5b0e2e2c5c3b88ed90b0e09fa58bc7170ee20f8458b827e8ee301fc26187091a321dc458bc5871e7125ae01a820907da130c05781ed019a03047558eb31d4e3abc756871707c20af44b582290ee11f0601a820907720fb426180af03da02043e08eab1d663a9c757823107c21dc21dcc3b9162d4c3e1fc9269887e3ad258bc0af1d850ee6261874f006a07b406680c70182018403f80b50ea61d5c42d884b0e7a1e643e083b91d923b2ca3982bd132200b4a45817506aa05ba1dcc4c30e9e07b4030807f016a1f047778759106e20343a9885b0e7a1d1c01a820924d24c3c38b8b170b0e3c9416083b91ca14c3e03f8f1f05820ee47254b178e9e07b42e68f23015e1c3438482c1057e079c58b8215039a264472052698e9e1f04777803504121c2436186bb0c9a49a47828f0b0e2e161c97ec39d196549a626181ed00c201fc05a875710961e6406680c10c6e4e0c7b1c7091e3e3c9438b85871ba13bbe06780cd01821c2423a803107f20af475fcf21087e3c8a3e0c4c30e9e07b4030807f016a1d6441b87c30eae212c3cc875310b61d1c01a8209019e030438486c30d761f0423884750c9a11dc75f83f909a24c1477792691ec6393c0e693cca4d301fc7838e43007a07340484f6380c23cd631b937e9ddf3b5c21f8ed29d7f3b940ab80350e1a17fc06080cf0412130c0f6806100fe02d43ac88370f861f043a9885b0e8e243438b83a30796334465f82170bd24f3431b8f0c921b4d3c7af47c183da1c240b3890d0f823d72486c71707460f7c1e541678e12059c768474f806a08240ab80af0e12037c07080d701c63a9c7688ee11dce3b3471f8edb05824c1476581679db20e8c3288587195900d60ab8035015e07b40308e7f1d0a3a7c03f816728da24347438ebf1d4a0bac3a78eeb01c2035ca3a8e889d7f00d40578e7f02ae3a7c06780cd1d0a51b40b3807f03da018434586870c663afc77582dd063e3a22775d2fd04f9243601a81571d3e51b47428167015e39fc03f81ed019e033403082e3121a3a9434586870c6609f43ce880f0eb602d475fc0e101c63a2434b8e98921b00d40ab8e9f015e39fc384890d1d2e1f062c3839f8ca20e7a269c6c30d7619346654157806a082c742820d1d1a3a0436386bb06e2033c06686c302ae4a8413f84d302ce02bc73f807f05d2037c0f680cf00c2)))) (q (q (ReplayFast.packedGroup 6 0x520c25e80b50eaa21743ec866b0ce2118c0088eea8ee3022403082bd04521dc2340c2ed016a1d4c42d87a907ba0c3a22cc0890eaa2174391875310b61d1c04a807f00c20bbc16082bd1caa08a401b8291a91e023c22c81af835e004a04ac0ab006a3e6c04a89470d021f0406f80d701c60a4417e936925c11f0604a80ab1f36251c3408fb505ce022c97581fb00fe018438480b50ea6216c3a387c125c23d6c2218f5f10720a423e0c0ab012a3e6c4a38681006a0bc439494631ebe4d147a7468183f601fc1d1868105e2524434082f105621c2c3e046818d02038c01a808b00da035406984c51f451a0617282b10e161a043e0c7c10e2e3d64748870b0d3e3cec9b78cda9eb31c2c268869f19b61a3c790c4431e6d1f0697582e500c202d43a9885b0e8e3e44221808b0e121f047d28839898a50aca474681a5d6018405a875b101e20e401a870b0e523c8438b8cd70d0219a434d8cda8d031a04346947e928f02ac7cd8095128e51d4045870901a211d41fc93fd1eb23d6aa3ac08b0e12034423a83f905620ecc1d183030d761b0c32683b90e2e334466b8669062e336a4a3cf9b006a251c06f80e101c651d49b4c7291db5251e04a80ab128e4da4a4292eb00fe07ec7da82e700c202d43ab884b0f323cd43908f04a90b1c847ad536981564bac03f81fb012a251c7da82e700c202d43ab884b0f323e6c01a872926d2518e01a844327cb3d6c9c7c3d507ca3d2a9b4d3691f051ca604587090e514da6173803500c23c347af82310c6e0f641aa8282928f02ac7cd809503f601fc1d1938f0e2e335c35d86c30c9a33443348cdb0e1600d49b489470d3d4da62629368928f1c5c66b86bb0e121b0c3268cd10cd2336c4a3808b006a1c3438593e508e211d40699369285b0fe407684aca7cb1c5c66b86bb0d861934668866919b61c2c262869aa71f4e3c06b80e30f814e3e78c823105ca4bac030934d816a4cae3aa885d0f420ad2790c7091f22022c01a84431f4a1ca626280f528c611d204acf9b01564bac0fd807f006a02547da8729288e3c8c78f82fd07b20f54995835506d20f6c7438ecb020214ec9b1939f0362328433e8ca48e5302547cd808b0e121ca479080d105f211d4a168f5a9eb310fc7ac4f218e5202ac7da8f9b006a4cac790874f05c20bac1ea8f0107ca3c0a790c70901160af4018847308ee11d426286bb0d86193497581fb00fe018438580b50ea6216c3a387e7291e522424a82c1014a1a7ca4285b91e424e3c2728f0d0c6e3e0a790c66b0ce24e440d88b2a8e5302547cd80ab25d607ec03f80611e5e3bfc78f82eb269a4cac3948f20a69b3e6c045870901a23afe23a83f91d7d3c863b6803507b20d549a68e8727ca3c7204acf9b01161c2404a80d108ea0fe479094471d7d3c8604a80d11e420bbca46549181c2038ca3ad475260a3ceaa46c0ab0d761c247cd86c30c9a022c23a83f908e20ee438b9485073a335c668866919b613ac65f85b719495216386870b095a1a7c052948d0362335c668866919b50ee61dc8f909e4302aca428f2e812b3e6c055870926560254a238f232922176c7905491a88e3cbc38b839d0e161a6ca3f532b811600d406a80e101ae038c0b382bd0046034c2628f3b0582394a04ac0ab07661d3c35d87091f361b0c326808b25d607ec03f80610e1602d43a9885b0e8e4cac38b9485057a00c423a8473098a11dc04a81b119ae33443348cdb0d3e0b04a44948f806e024a04ac47700c202d43a9885b0e8e1aec361864d0e160254a4482c1014a1a7ca46cb37166619a459754899ca6110c72754858e2e02ac35d86c30c9a3c8c77f8637073a3342995c08b00fe1c2479782bd006208ec2398efd08ee4cac01d80931cb1520e1ee83caa903037c76c4f9b8b0e3e6aa3fccd70d861aec66d86690c863342a3ecf9d0d861aec32693a319a1508ea118686815702ac7d754798d0651de34692f0a6ab07bc77052a3861e4a8c97c4f7b87ca3d42055c0ab26aa034406185870e123e6c23884891f1e10fc7bd547581c2035c72340aba6aa0c04055890ca8db110c7af40aba6aa0bfc17a82d901a2030c2c381fb00fe1c24055946d08ea0fe4a3a844308923dbaa3acf831ee310fc7b8546d80c23e4c79c8f0b01c612d411880b51dd61d4c319885b0d061ea4346830a81574d5417d80aaa6d31c24a36431986320f949745355a6d24d52a36c08b08ea0094a115369806a13243438697276651d49b480d300da4fca9b4c70b26d14ece04482bd00464eca9aac0350e1a1c24385946d011613342388475004a4d52a3ac70b28e703bc16954238e12022ca118470a7671c2c04482bd01a608ec9d9535581a60fe49aa84aca8db161ca3640ab81563c8aa36c0af1efd518e01280d2a6ab03b49aa542389da034a9d9c0ef05ad4e6604482fb057a00c438484cd08e91f2e3198eea815712fc2c3807f00c21c243e584d109924db47928ecb02ce022c23880df006e11dc9cc82d905be02ac343536d89921b0c35d808905ee0bec9ee47cb8b0e1c34384870b015e022c266847108ea00c41fc84ad011a110c0b382fb057902be2218f92806b033406780af0f96038406b80e3006a3abc71e8ebd260a506c9d94ed38d0e3cdc34b8f82962f3ec429d8ea48f8339649828fa485233d947af8e4b0b0e2c5a0b3cf2b1c8a3c9c2c393051e49) (ReplayFast.packedGroup 6 0xbb400887090d861aec26384cf1dea51fc786864d0c6e37346558dd1076e19ac68a83231b9d1df60078011006a1c249a78fad0efa3c4c7868f190e2e03d465989af1362034c1d194568efb07e403f8061269e3eb43a780b50e9e004401a87090d861aec32694a90efa18dc4d28dcd195637441d187170cd63caca538dce8efb1d5442e87a100fe1df29a7d34f0e9e528c0fc807f00c202d43ac8837101a004438486c30d7619349c08f131e32174638b85d1086e37429c0c1f900fe018405a875710961e6406880c500221c24a508637195637441d183bf0e2e3cac9c08282a94307e403f8061016a1d5442e87a10efb1df4a15534f801e13247d1400f801e4d3a3e6c7cd08cb21743ec400f801e12bc25984b71f5a3e42007c00f006a1c2423285e0a93f022c2384465801e133c3a7846508863c22232c07f03f2018405a875510ba1f643d0875310b61d1c265801108863e547bf949f08ca118432880072941003e007934ea95712d47c5400f801e110c00880351f5a52a638486c30d763e2c7c8864d0e2e37446598dd5135e19a41d18dd71e46529e17794a581120c94069400f88863d6c221801100c2003ca5152fd8e2e4bf22e8c7170ba1528e00887090d861aec7c58f910c9a1c5c6ea8dd10cd20c7c6eb400f83f212bc03f84cd1efe3c2417480b50ea61d5442d885d0e8e1dec3d087d9293e1184003800f29433c8c16080931c9d527e174807f08f6393c160877d1e45527677f82c11c85526e72582c11e3d509606586c70d7650940b9816d03360daaa12c1f901a2031403f802d01f2041c15e81b9036e0e8ca1254999f6a4cde1808035266d4fd605a935d02c50256385830127e900460088709006a02542f05497835a07bc9d48ed1292b0da41ec536985e64da2a49c70927cb022c23a4095812a004426794931eb61c8401a80d1012a4f94a49c0950022133c26384431ebe1c8401a80d1012a004426384431ebe0f541f28f4ea9234e44666548d8d1e4bc271fc70d0e16023423d84a91906322433b8c80812b025406f8e3f1dad52163288bf8a8ff131c7c14e3f812a037c06b80e31c7e02140708ecd29060e8c06a803528fe5224a4293051db5522603682f101a5521636186bb1f5a193476c8ee71d92194405546819f263e943288680a9073b2c1608e3e9ca7394c1608f269cb33cbc1608e58a8ff025400884c728eb038c7d142b98f420ae2340c6c30d761a047864f7585fe4fd27b8c08b0e12132c23a83f9006a17747b885f7088a10fc7ba40958e12004401a93290129516e045870908ea0fe401284710e160bc439480d301da4a5a04ac011006a1c2404a84af0bc14f761f08c709f5b1b0c35d8fac815f1c2401a84af0bba12e47bb4095812a0b940fc807f00c202d43aa885d0f4202bc9ee82b91efd4f76057801125c700d43848f950bc11f2e03087ca9f2b133c7c840af802200d438480af0bc13dde22284431f2a17dc7c940af812a0b9403f81f900c202d43aa885d0f423ddc15c8011098e02ba15cc3a305ca01fc15c4fad85ea4f727bbc011088600d438485e11deb131c2678fa4812b004477a80949d7f022c38484cb1d7d3bd63848035265102560088f772686004404a94471e4606be0d782ed806a4dc20d7d447098e4f4204acfad05da07e4008945b035e025400881f900fe0bb403080b5006a1c249818ef49e231d4c42d87a91e6e0bb41848f0787c23b5a77ac089057a08a411d875310b61ea43c682ed1e6e3bd401d829184960eb4184409581120bb403f81f900c202d43ab884b0f321d4c42d873d006a0a4478593a304fa0a04114800506aa0d6415e80751d2e032404a429180fe018405a80350e120fdc14893031c8302243aa885d0e461d4c42d878d0e7a01fc03082bd003600b4114823b1dd200ec0098075049603f40ba8341088a10fc7308f1125c63c1a148c08900c200d438486370bc2034415e82291dd506be044807f00c202d417782bf05820af411481af1efe1d5442e87230ea6216c3a3807f00c23bd4727803b052106be03f8061016a1d5442e87230ea6216c3a38e410076518c7858e4307ee06baa31c061107139063aa885d0e461d4c42d874700fe018477b8e4107ee00dc0d7c1af011d516e79180350e12110c79384c70bc13eb60088f771f2200d4384844508863eb47d284c70bee1772a15c75710961e643a9885b0e7a3cbc04482f71e320ecc3a7803500c23114177822b13220af413d8175004600b41aa835902d63a929fec359290d4e0e9b78f7f1e4612c49b68f82a6df12e42598f2526da3e4a9b5c2df05d23c027cdc70b05f61a1c9d986a29ef701847848f2301120bec9c14f778e1200d47acc4cf0bc1118e7d8846305ce130403f8061128f08c441cc6371dd502560ba81708023025400887c18e123e2c21f84431eee176c7cf4011812a004406f8ee08ee33c4c7d886c30d763e2c340c64d015718dc6654011812a3e5c00880ab1ec9118e789936b25c102ae05580950e42116601a82f31ef60f52008c0ab012a3ec425e807f00c207e417680b50eaa21743d08011288e516c7954011815602547d884bd00fe07e403082ed016a1d5442e87a11e2600447958651074608c415d4011812a3c4c0558fb1097a01fc0fc806105da02d43ac88370f86116479f86810d1a1a3c7cf8771017a034427a8477073a)) (q (ReplayFast.packedGroup 6 0x18dc65583bf1ba11f06008800f03f60c3c6e786bb0d861934769807f00c21d3c05a875510ba1f646d180c501a2131c26287c11bea0af23e0cf2f0f8218dc7b14dcf8d761b0c32687090e163c3434f8fa50c6e370c6e7430f861e3b4e0fc81ef1da10c3e7698f29001e4fac6d1801100fe018405a875510ba1dec3d0830f271e3c12187c75710961e643a9885b0f52132403092f926fe0d5431986830d1a0c3c13f8f689e5307ec7d14ed39da64db47964f2188c211dc27a4ed39b4607ec7868f271ebe0ba404482fb057a07e46fac2291be9392600793369b47003c7a141fb83f612cc25b92e3295526a61d1835917e107ee00781fb0e4226a42218da31eb6511c268800f0e1607ec34f844300221c247c88f230d1e0e8c6574da393521344007870b03f61a7c22180111b4537d603f8061016a1d5c425879900224bcc13d835504fd375e384868f0e2e375a6d1c6c30d763e443268da29353003c79041fb8886134401a89a906020f640fd83631e9507ee0078f37012a00d418083d906aa01fc03084cf1e123e2c16e81fb267e02d49e38f229353110c268800f002201fc0308df51c92511c68a8f7d099e0c647ad8f23016a0e8c4d44e49888637d401a87091c924d542218f5b09a2003c38586a300fe01842218df505be02d43aa885d0ef6392400886831da60e8c0dc800d0f963c22769c4431bea392434382fb1e59392603f806101a2133c18c8f091eb60ba405a875710961e64724863328ee1a12724cf0900c24dfc7bd4df5801e3cda6e1cdf51b99368e34789aa9b3b1c5c31b8dd09a2b1c2c7ba49b19e7e14ec74449ab8e12375c6e986771b9d23169f782e31e0106bea128f28801f00d4182800f05e206bc25788c513563b4c97589af935e3e2a4d5c8c5095e0bc425c84bf13461ca43be934293471c247cf8f9328b61772462c4af0e1212cc25894ab0bba516c7bf41af801e0bc401a93811f0e003c178944700da0c14008807f035a00d4030870d0e1206bc4d183d507b20f6c1aa83691a2a3b4c7da8d9d05ce02d43ab884b0eda26c407a872901a602144d581e70ca2231476c81cd1ca1367601a8f271d963a1c07a817d0202034ca148085039a391268ac07f00c23c8c23182e7016a1d5c425876d1e9d26c60308edb26923a624d1c1af1f0e003c178944700da0c14008803513463b4c68a92e91b3a26c268acf5f1f6a03d43948d1501a53676384942a93631c247978f1f1e4e1c5c07a89b101a5268ea3f8f2308c63d6c7c5867d8e120e8c38b8cb288c73e442648f82835f3e1c00782f1288e004401a8709035e0f649a283551b3a268c7da8da30cfa17842314d9d835e003c01a82f107b20da41aa8f87288e004403f80611b863ed46d1867d08c6131c2658f271f260b9c6ce4da3835e003c01a82f107b20da47c39447002201fc0308e991d0e1ca41738e971b3b02d472484650ea919f603f8709020214ec6ce8da30cfa4e7a6e1c07f0e1a1c2426784c9275617fc7938e991932040429d8d9d05664e7a0d7cf87001e0bc4a23801100fe00d403081af1b863dac05a875510ba1f64a0d8f6f00fe0184007944705e23e1c0d78dc31ed602d40368011006a1c2497e942b874632cc496871701a603d47d24dc38efa3e8a0d7cf87001e511c03f80611b864eac7b580b50eaa21743ec8f872756003ca23801100fe06bc3e084c709963bd47248f92a757133c2648f9e9b873e1c00782f1288e004403f803500c2370c7b580b50eaa21743ec93ab28373c7c7af8fb50e5239247ae53ab80fe018405a875510ba1e843bd801125fa4e3e1d18458a5fb004438492fd2855370e03f84c91ebe370c793538183f2525a9aac5e10631345668a8f5ca5d300d438485e11f153e1e2218f8e9edf1d5442e87d9001e511c01a87090bc21f06008807f1f623cac3e08e491f2d3d3e74a93491dad39261fb93aa88c7118c7954c998e1232cc65385bd19310e7e1cf8f5c835f511c0d78f2a9b870e8c17280b513531d5442e877b0f4211660dc800d05690c660fc81fb1ec9003e01a800f063212bc22c8fad05e63ed42608f830e524d0a22cc4af09664dc4a554319801e0bcc01a83d507ca4ba400887091ede0c6422c8f0d01ea1ca43be80d31e163ed404489ab0ca23bfa22cc00f05e600d41ea83e508b23d2a4d1c77d1e9d116618c8f6f001e0bcc01a83d507ca4ba400887090d861aec7d68fb50c9a18dc7a789a901ea034a18ccf6f001e0bcc01a83d500221c3438484d126e217fc22c8ec91e2617a46e48dc313460c643438dc50cd63ed222cce4905e600d41ea8459180e3ed27b7cf6f001e0bcc01a938e88b34d3c268803505e60f641aa870d0bfe3e1c22c534f806a0bcc1ea83e51d9d3e1e03f806105d6004438485e91b92370c33b8dee9edf003c01a82f307aa0f947b781ef1d9d3dbe7b7800f1f6a0bcc01a83d507ca3c0c01a800f05e60f641aa807f00c20bac31b8dee9edf00d400782f307aa0f942648f6f1e9d37be6f780b49edf003c179803507aa0f942218f4a9c9307ec9aa4d158e12022472489aa934b3ed478287090d861aec31b864d134a26a46e68dd101a619ac18a8dce8efb0bd4a0d400f9ed2004401a8709001e12bc2f0877c935f1c2425780350bba4d0c7c185db0bee3dbc2258f868efb12bc3be92eb1f621304a54477d895e3eb2007c77d001e) (q (ReplayFast.packedGroup 6 0x21c0e3802f061e19447ae84751eb61314a36430f850602bc1778f1e85070fc401a870d0e121c2c1878283288e0bc44d78463073e1344045847108ea50b4a444283861e003c01a87091b860a0c04584751d7200bc0e342839b860fc43a7830f006a1c2436386bb1d7e4bd44d783710bc20a0a777c0611d4a3cbc78c81fd06b24c04769479b8f364be2141c2ef0e12021c01a81c7021203e497a800f051201840088eef1e223c8c7c58f0b1d2e39c4118871706b205e40b0876f106e0c543cd8c5f0cd20a0a788c709010e00d40e3810901f24bd4007828900c2020c25e86511dfe398c743817906b205843b788370eb202d406f8eca9ddf003c0088709010e00d40e3810901f24bd40308f2f1f623b4c04092eb0ede20dc3ac8f110169370e18780350e121784187800f006a1c246e1808b08ea00bc1fc92db24d1370e35d83f10d8619343a7830f001e0a2401a86c72686110c6e192f5135e0dc41778e4901023c8432893a31f2e3a5c38b8eee9e431c240438035038e03e497a800f00223a9458b8f1906b24e7c788c0df1dcd370e35d86c30c9a003c01a8ebd1d8a3aac760839f01ea1c5c31b808905de273406949af8e1a1c244d7439f801e4ec2187c30f073e034406583f1288e118c97a8709018a00d40e3802d1b861b0c35d86428e533a1c9b18eca88c7003c14480351d7a3b1439493f8873f003c1878f0701a2031414480350e120e7c2318eb9038e00b415e8f230ca23dfc3948f829e0f0344062800f051200d438484c71dea132c75e8f93038e194401682bd1e4d0e7e35d83f10d86193418780d1001e00d41cf87291f4a3af47868f9f0c6e4bd438b8e991ddf14ec6dc439f801e00441f8874f01a2031414480350e121b1c35d839f25ea071c1b8802d01f2042415e80d501be392477386511db1392635d86c30c9a3cac7258e48873f12bc06880c5001e0a247628eab1d764fe404182c1057a38f411480d728c50c3e06880cb018a0fc401a87090d861aec221830f1d7e4bd40e3802d0c86370a187c00f08860c3c00883f10e9e3bba187c0d1018a003c1448f9509960c3c1cf4eef81c612bc06880c5006a01843848ebf25ea071c01680f902120af47918f091d2a39bc040835902f24a7206ac4af001e0a2403080d5010202d43ab884b0eda3b4c3288f0b1d2e394c7384ed380c23a9473e8e531e31035625780d1018a018403780d51dfe3a1c0418359016a4d749e14ebf801e3ae2748c1fd1d4a3a5c739c6511d0d394e1ac93c09c973cbc31b8efe9c933cbc77f8e871c831c5c1ac8c589beb14ec9e74dc38d8e1aec147829706d924361748efe87e31df4486877d28ea0bd400780350e1a1c241f88dc31d7a26be043931d038e008408489af01a5370e3be947507e2003c01a870d0e12110c6e18eb9010e4c740e39489021226ba6e1c77d28ea3eb41f8c00f099e004425780c507e20b94040877d006a018438480b50ea61d5c42d884b0e7a1db46e184431d7a4eac97a81c71d3203e40848dcf8a764f3c7394dc3801e00d403087091d724bd40e38e95021239bc69ec039195705e403a49a386b234f21f8c77d05ea0fc4a2389a31e4d26be07681ea9347003c756808708860e7a3bec4c90ef902be00780350e123acc78f8087015d0fc67d682f5018a4e2c1cfc00f006a1c2475c80af1e45035600780350e123aec79280afa6ea071a008c1fd04023a7c97a8ec0801f003c06f80e11d9a004400780df269d004600780e101be3b347b480350022003c07080d701c602bc4d1839f05e21ca44d780d50e120e8c656892d2912131c655867d07e132ae0578fb4873f26bc01a8011001e038406b80e3015e268c3848cab1c963ed4982839e9b473c147da87090d861aec3268f5b0c6e3732655c011135e0e8c0578709196632b436186bb0c9a32ac33b8fb4935f003c07080df1d9a003c06b80df2905268e38486c30d763cec7af8fa51ca60e8c33e8cad19663e7c32886771f2632ac26589a30c9902be05784c90efa003c3ecc0e126f502bea3a800f801e02bc3908e49015d116603092a285db0f8463440af85da12bc01a8709015e4f7c0fdc5e11ec902be0578da308b2003c008870907460fb47838c68815f3ca422c82ed097e12e40fd800f0fb23dc405747d985621c2c7488f96839f09fc0e7445985da07ec22c92eb1f6a13044d747c187c2073a2e8d3731e891166176800f006a0ee479184bf26de3afc79543b9895e3e6a176c00f05da1c84007933705d90c3e3288f7e85db3b4c03f80611b46003c17694471efa02d43aa885d0f421dec7778f69002201fc9c742ed85da3d6c1768ed300fe0184187874f016a003c7888f9085db3b4c03f8061061e1d3c05a875710961e643aa885d0f421dec17683b907463c1479a8fb48773004403f845885db1aec18786c30c9a1d3c7698da3002201fc030870905da3c147da86371b9a374433592f085db004400781fb061e373c35d86c30c9a3b4c03f80610e9e02d43ac8837101a1c241dc8f191dfe1f0417685d11e251f0606884c51c820fdc78543b98022003c0fd830f1b9e1aec361864d1da601fc030874f016a1d5c42587991b4600d43e08df5276602f4a3b86bb0d8619340088709077218dc6e189aa8773004400781fb1b9e01fc03080b50eaa21743ec87090772176c7ce83f71e4137d63848f2f26b6) (ReplayFast.packedGroup 6 0x3a9a04ac0af006a1c2436386bb012a0b641ea83d907b60d540fd808725ea4c740e3836f039200b407c83e5057a231439441fb815e00d416c83d5001e3aac16e940f1d5d025606a80af0e420a04257870903f6021c01a81c700424c7405793e301aa0c04069884701290a0605781fb27fe1c240438035038e03e4016931d03924bd4057806107aa0f6415e83db06aa509c3948081016a1d4c3ab885b10961e0c3b6821f02c23a020fdc0d5015e003c7578ebb1d5607ec25e949883f7003c75d8083015e00d403080b5267e1d5c1cf8ead10960c043cc939507b10356057800f006a1b1c35d82f307aa0f641f287ed06dd02be007803500c21c2414180d51d66503404392f5038e1f64016802f01f204240fd8f5d08ea3d6c06884af099a131426580af057a3dac7b2808103fe345405a41fb801e0354a068eb30e12021c01a81c70212399c0bc82830fb2500c04181fb1e0a511c6e183f1050251c21f8c4b91eb507ee00780d5281a07ec140c1f11da107ee14180d51e66003ca068eb30e12021c01a81c70212399c0bc87d9274a1cf442d875305ba020c03080b5095e12ec0fd40d58506003c01a870901aa1f2ca238dc319561f3c384808b001e00d4030870b05023e4479b8eb91e4603840e38081005e11d423984af098a132c23b80b51f061a7c7c587530d1e375c38b885b1b761f9c2db84e485031c24045803500c20a041f881c70fb200bc07c810908ea12bc26284cb1a2a02d40408e870e923caa68ac0610eae212c3b684431d32373c7cf4281801e4bd41404cab80da133417f94231a291f2e38480d5001e00d43e587cfa65200423e5c28326d61c2406a808b001e00d43e58f371d723c2407092f5038e042473747cb81aa09fc384808b006a1b1c35d83f125ea071c1b8802f08ea110c26284cb1d323c347d28f9f06b21c5c29d8c3e87e3003c140c281261e524a140c00f098a110c75e427f801e00d42669493005e0fe496d8eb5087e3ae206ac00f05120fc406a9447073e4bd474883f101aa511c1cf8709010e00d40e3810905061f6497a8f5700c209fc74b8e711e4a00e40bc8081263202d425792eb0bc23e5a13fc3f101aa511c1cf8709010e00d40e3810905061f6497a8f5700c2020c13f80b5095e12ec25e92f684ff003c1449447136201843a9885b0e7a09fc3288d3d1cc509fe3a9885b0e7a018469e8e7c81ab035475f92f504fe07f474a427f85060fc406a874f1d7e1c240438035038e04243ec92f51e960fc43a7828301aa3afc97a86c70d760dc43e5827f097a3ed213fc0830e12021c01a81c7021203e43ec92f500c202d43a9875710b6212c39e876d1da637bc13f87cf1d0a32ac730427f8106018405a875710961e643a9885b0f521d1c007828906164bcc334827f1dd60a0422d800504560d640498e83058a38ea6f7c0611d1239947298f008f971c240438035038e042407c92f51e223bba06ac3f10506003c14480d5288e0e7c97a87d908c63a441cf8709006a3d5c9a187cb1bde110c7bb8f070bb937be38480350bc23d5c0308083016a1d4c42d8783001e0a2497a89b10e12021c01a81c702124c740e484c727a219449fd8ee707c2087a3e5c39f0e12021c01a81c7021203e497a9343001e0a2403087cb010602d43ab884b0eda26c46f78651162e4f3c73e4def80c2398c6fa8f2a936339cc75247cb80c23c9474b8e711f2e02040bc853b27e9118e79c8f1b0ca23d1206ac00f01aa00442318e5a81ab0a0c1f8874f1e521c240438035038e042407c802d25ea1f6406a85e107e21d3c1418f29010e4bd43ec8709006a071c01680f9021203549a180611bde02d43ab884b0eda3cd41f882830e9e3ca497a8def0e12021c01a81c701f21f649a189b10f9537be35d86c30c9a020c7ce8e971f2e4e8c29d899893631aec361864d00c23c8497992f10c6e4e441da8dee8f973ce4a358e891362020c9cf40d581a20af406a446388863c1a1f8c283001e00d438483f108c61f2c0368d1505fe3ae4043931d038e034c08488468f970fc472d83f1006a1c242f0828307e21f2c04392f5006a4c743ec8709038e00840848f4305f64dac0308f4f1dfe1f3c7428e611e2602040bc93e725dd3d3e14183f108c61f2c04392f5006a1f6438481c702124dac7374f43806a1c2c34380d3108e1a8a737ce951e8639ba423c70d1e9d1f2e9b5800f006a1c2475d8eab0bc2003c01a8f9b1d5a08c40418eaf01c201840088ec1108e1f2ca3c446387e20a0c01a870d0e123ca4043931d038e008408484631a2a0bfc0698f4f81de07aa231c3f11e524bd472d82830fb21c240438035038e04249b593f305f6118c7a5cf0b1d2e39c47a1c35902f2521a72dc00f006a1c242f0801088c70fdc25c808326d61c240438035038e042407c92f500c202d43a987550eae216c42e884b0e7a1c8c3b6879908c6396c79ace851cc24de49e74e5b8e12021c01a81c7021203e497a80610462004c01c8e5b06b24be2231c709010e00d40e3810925ea398c74384631dfd3ca60078ec287e30a0c007803500c21c2406280d1095e1324267947500220fc497a81c7005a042415e8dc31e523dfc74a8e6f010600e40bc92ee9e5313249c54dc3a7d63df478d44718d461a12231c17927490fc6007830f89923af42218eb88507003c14480350e120fc41418eb31f6a))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec6a540e381120bbc15e8023294a1a1a008c07f00221df401a808905de0af416082bf05624e1c0719383062e0c3c18c8f0b1d2e3dfc7c98e511f2e0ba41ac81010a7603749cf431981c61aec3638371270e01fc160877d01120bbc15e8229057e0c6408084750b0e134e18d81ce88eb3e7c7c58ef91caa11661fb804108f603740498013073f51343a543198e161c342548709289e3a6471d847b18fa35641df8c1a862f003c13f8e28861f00b401186c70d760ace151836b02e509fe0078e111c5638346ff82e9008211ec06e81b3a72e024a01ac6c30d7600d400893b103f23d747828f1f1f6a19443268f5b1b4618dc0d98cca802309fc75980e3002109fe0718318815f161ca2783591e2500d60078035012b0acc70e40358d7602bc361864d061e4ec4363803506e20e8c04a8f0b1d2e3e749d1835917ed025618780af27621b1c35d803506e202549ab827f26e2131c18b4369956a0eec56540ab86b23a5475289b101550c5e1d19343270e0c5c1cf8f191e1a0da4764439f86b23a5475289b10c6e134a18bc36317f10c3e05793b10d8e1aec01a83711e3e3bfc743835905071b0c35d8f230c9a392c0c8c39d17ed02be36386bb006a0dc40578eb31d5a3aac73f835901c63ae4760853b07362fba057c035015e1b1c35d8371012a4d5c071819105060ace1518f468507038c7d6877d074612bc9c3870d0bfe0c3ca2782b302023c2c7bf8f970506268a187c70917e2326478983591d3d0ace2578587289e3c4c77093ab02020d640738bf3016a1d543ab885d10961dec3b681b5042a05820c8c6c70d760dc400787091c22381470e928f135102be36386bb06e23c7c7928eff1d0e0d64743870901c63c8c795853b0b0e30ca01ac0af006a4ec4159819083733ec4386830e83231aec361864d037203c418b8f5d1e0a3d6c7da89a50c6e19440c843178d761b0c32680f100d60e8c1cf8f0b1efe3e7431b9491126e0c5c069439f8e12178413fc3a304fe194466b87170ee109fe7d8858704fd0c3e2ff830f1f490ace0578035095e02549ab82b3098e4e1c1cf8f0b1efe0a0c4a38f9c873f1aec01a86c326ae02bc0dc82b30c9a131c05f8095073e3c147ad8fb50c6e19446d18191999606c40c88b2a873f0e8c1cf83f18d023e0a1cfc3a30d761b0c3269387095e0e7c32882b9199621743aa80b501ce3b2431b8ed6873f12bc78c8ee70462039c9a6436981ce514c15c430f8e120e8c33e8ca70bd23b9a159c2b31eba3e5c7ce83a30e2e51f2159c2b31eca3ec41d186510ee10ace2c3827f06c6368a13fc67d1f6906e600786c30d76384470e8e291c720e8c328864d0156389201ac77d012a06e475e8ea701ce00d47d641b99f5a1df40578095099e00d40dc828304fe3b8407393aa85073e4c0738ed884ff0e8c38685ff0b0e32620dccf5f01ce3b42057c00f1c260a8c78e4095812a0b941718f04812b243478f4035a70e133c257877d26ae003c05a8035015e02540dc81fb9c0e0a8c75841b9899e3da41aa800f039e4a3c1518f4d035f161c7a84095895e4e1c05a875710961e6406282f5012a4a947554095895e4e1c05a875710961e6426786c70d7602541b592f91e0a3c2c7898587039d035606a82b4812b12bc9c380b50eae212c3cc875510ba1dec267800f012a0e8c06a82a304f6384206ac00d046206e478585871e2502be17a832901534fa43424095801e0a8c70e40358eb220dc406875510ba1dec2578f1f1e4a3ab47918f271e563b2c2c385e90b9614d40d7400f806a02bc04a80a905fa0f541ec83db06aa0da400780d527520a0c26589ae81ab07ec007c0a9015e003c01a933c801f3ca405780a9006a0bf41ec836906aa0f541ed9447135e003c14184cf1f6902a613f80a901aa02bc159872085cf20dc3b2400f812a003c14493d50ca24f62159c0af006a1c2418083d507b20f6c1aa8f5905071c240438035038e03e498e81c925ea0254141936303fe3b82141ce8103ea3a7a054c0d5012a02a405880af001e00d40308eab1d5e0a0c04482f9057a0f541ec822926750a0e0078095015202c40578035073e3ab418083d507b20f6c1aa84590d1a0c3c34340e3899e3eb204ac0af006a025415980e319564b82071c0af012a038c159803505fa0f641b4835507aa0f6ca23808b0e120a0c98e81c708ea26bc0e480f9099a1ca41738fb4850700d405782830565038e057803501be038c9b487d88567025413fc0d503f702bc13f8720812b02bc0078289006a1c2404a944705fa0f541ec83db06aa0da41599475290207ec043931d038e1f640e480f90efa1ca41b1c6511f690ace0578095006a0bf41ec836906c60f54a2383f107de1c243e58087006a071c07c931d039202bc9f183d906aa0f541ed800f051201bc38689af284e50bc39481eb05ce0acc7da8a210efa133c05283230bfe286c51593f714451f2e057803507aa003c144839f1d5a0b6c1598eaf0efa301c75e8ea71cfe1c342678ec10bfe4ddc75c43f1815e025401a82fd07b20d8c1ea83f107de11d63848087006a071c07c931d039202bc9f182fd07b20da41aa83d507b6511c0368061135e509c39480bf095e020499180b51cbe00e498c43f1815e025401a828385fa0f641b1800f1d61025605786c70d7602540fd92f50fb20a06a1e946907ca0dba0fdc0df001e) (ReplayFast.packedGroup 6 0x73c68c8371032e29fc10e82190b9a02d4a0e880c80a700441f6802326d607e403f86c30d761c2c181805301aa038c0348191010a03ac06984c70d3e4e1c32681b907460fc4187875510ba1e840fd823105723c620fdc363057506e67978ecb1e4e0f840b3c68f26bd038e0078e391c26382c32883a327b90356008802307da059c17680ab01aa4dac14180e31e25014e9b584631e023c6ca248f451272335c63883bb057221743cb93c91e6d008e02982fb01120af4114801126d607e403f80231e163ce476c806507c2039497987690771008e008805305f6505c385808905f60af411d82d70452008c9b581f900fe003c1dc81b9099e034c07582b51c2d06e61f6936b03f201fc386870903f60ad407580d3099217fc9c3827f1e1a3b240dc8f1284ff01fc0fc936b04fe1d5c42587990e1609f43198470856b003c7088e0b274e0194107c3e125e507ee007870d0e12385c7668f3f01d6161c06984c90bfe3cec2f48d11194e0edc6e440538022014c0fd8f0b1e4a08c40328f391db20f84072876883f7014c06780cd0d0e1a3434586330176031c008936b03f201fc36386bb07da07ec1058371039e064410783a3062e012c03d817506320ad476493851d0a0f849a3806318e21ec422e92fa856b0e8c03f806504624dfc3cc884b0f460ad218cd36b03f23c04744946b00ca4dfc9889442862f003c7088e171c1638141f0835917d1083e105936b1e363bfc7658e8700ca0f840728359041d07ee00883ed0e160bb405586a301ab03547898587062d059e00883ed1dfe03540fd40538022014c0b342b380d201ea0b3cf2507463ce438483ed1db20f847ac81658e1231a463b81651f2d014e15984c900224dac0fc807f001e1c241f681671c223bfc7808ec900d203cc1d183e101ca247c6388c6908ba161c05a8f130ea6177442d85e30f06088c11281cb039a05d47308e4300a601ea0b3c2b309921c242f080d580ca00441f6936b03f201fc17680ab02ce0e8c18c83170b0e3b841f080e518e2117405a875510ba1dec3d080d4862f012c1f686c70d760c5a18cc04b0d8e1aec79f8587062f0afc0e78371032e4a320b3c04b011a03cc03483ed09a21b1c35d8f1b1d96059c3e082bf06e2065c03d42ed801e1c247098e171c164a3c1d182ec85670acc77f83a300223c0438483ed1d920f8463485871eb23c4a187c4b1276d0afe36386bb06d60fa40e742b380224dac38483ed1eb20a0e03281f900fe07ec1d18231265609fe13f8f3b1db63e7c072946e84ff12c405a80e926f907ee38685ff0e123c6c7658f2b1e4e06e61f085870bd234420c8c01101571c2c1694011802202ec06781ed01563acc75d8eab01060194174819127623b1415f82c1097a3aa471e8041037206cc06c8ea6837311dc23d8ebd063e13d20c8ceab05d2019475d808303da033c06680c10efa1a2c75e8633096206e416082bd1c7a08a40c841b99d761df475e84b1019a033c34586331d5607b40dc80e71d4d06e6174806512d5064606e8eea81c7161c33e81b8815f1c245fc8bf108b62faa055c0ab001e0252055c6bb0022033c7d686c30c9a1b1c0558f0b1f3a4e8c0c880cf1f5a3e749d186bb0d861934386870904163e5c38b947d1ba20e8c0d88f25165e0b040f340ab8022033c7d6874f0d761b0c3269343270e01fc0f680cd01821c3436380e306e23ed405582b1057e0b0415e81e7045202bc0fd8f091d0a3b24a4e8ee907ee04040e6804101b2004c1cf808e83f70d6474a8e811c7618dc06c8eea815f3c5c9cd870917ee310c0d88ac281571aec361864d015e02ac78b40e38d7600440678fad0d8e082c07182a306d60fac0d781ce83230dc474b835917ee315462c83b70cd630341918c5681570d6405583a31d0d02be141803587465212008c011001e07ea008c035056202bca4d82bf1de201047828065002250247ae807f0e9e022417782bd04523d6c1fb81911d1a04040fb80130e4621743aa80b501b23b420c8c00f1c3a00d404482ef061e0af2057c1f900fe004401a808905de0af401186c70d861aec32682b306e202bc23a827f1e163a5c7ce93a306b2064213fc70b0e1a0b042548089057e0bbc15e802300fe07e413f86bb0d8619349c3822905620c5c18c845905463c0a22cc70b0e1a12a41ac8e991c763a5423d8e3f0c6e0efc6b5431985820ac418c84d3293a116478643198e120c6462144d38c6e3e0c727845988f6307c33b8c228633315422d8c1c862f01fc7528fa51cb231147c8810108b102be36386bb00fe07e4159837100221b0c32680af1e163a5c7ce93a31c823e5a057c01100fe07e435d82b30d8e0dc418b80af09a50c5e35d86c30c9a3c5c3848317188630cc9cd8b171f210c5e2c38fb12736064213fd343270e003c714827f08ea038a159c6bb00224d0c9c3803501120bbc15e802d00460b0415f86c7063211d415983168b972b2455a83b7156d11d607a84c701a50c66008803501120bbc15e830f01c71aec361864d001e1c247088e391c4a4a3c6ce8e32802300d404482ef057a0b04007870d0d8e1aec385877d0952038c26780111d823ae47598ebb1c0e3aac75e8e3d061e11ec1b88e7f06b214ec60c4011806a038c267870b0e1a0b043be84a901120bbc15e82b1001e1c240088e1d1eba3d7ca4d8f651eb60c3c23d85871d1a)) (q (ReplayFast.packedGroup 6 0x5c6035817082d3199416840d585be03520b3d3510f41055e025806925bd044e40787c4806b317460783b717f1008e00886c70d76008c97a828080470044179803507b2033c1e887090d861aec01181571baa0ca43438dd30c8a044c7da415780460a2400882f3006a055a011c011006a504c7588011006a0bcc1ec80cf07a21c2436186bb02ce0ca4343802282cf0044179815787b20834a0981ae822719c46e6403580220bcc35d86c7006a0dbc1049340816b1f1c3ed40238c8a3ed44d5866b004502a642d8778806b0a8c03d4011816a3d3405a8f47002200d405a8083035a1b1c35d92f506da0a241f481cf08ba02a4a238dc30226370c7988ecf03fa018c0b4411381064bd49ac8190815300440d686c70d764bd405a836d051200d41f481cf08ba020c071936b015207b479881691d9d02a697a81ad051202a4043870d0e124c740e3810903f102be03e80db015d02d60088035016a003c714829b1e160a8477b822b1eba4dac97a8e9700c60d6413d879510b61ea479c8ed901ab03941f08308816b059c14d82a11ed20fb497a80e30d8e1aec1b88083035a0a249b581cf08ba117c22d819103fa06e406a8ecd1d923b1c1ac815729161e74407875b0e5a02d406d8ef301f6044a06ac1fd26d64bd407180d5280206c206ac0d5041e391c7768041036506e697a80e326d606440438709038e03e408481b91d923b1c72f83590456011413d8219802650843ce41b98e12021c0e3810903fa4dac97a80e3036305a40718f011cca3bb4a35822b262605920c8d2f51d023a240f9816981ca083a0b3c083035a0a2497a8087001e1b1c35d8e1d1c2e381416f806303fa0fb49d38e0b02ce0f8417b837125e611743e0416781064bd40078e17274e3814705806303fa0f840b38e0301f605dc0b482071c6612ec05a87530eae216c42587830eda08940b0816306aa16dc0e74169801e4bd4702806301061c2498e81c9043e1e2441b8759016a12bc25d85e11c65059e385940105a5059607d817702c100d60078035052e0a6470d4113808a004a04ac00f1c3500d60078095002206b497a86c70d760dc414480870e1a1c2403d80f103220a8c1f5803505820bbc15e831f005a4b6c0e280cf040e07ac08982b3033e17f427c41138e1a1c2c2548166815305940e7403580224bd436386bb06e201ec15180a907d61d3c03d829f054603c40dc81751e9a06c497a81ad05121c344d8803502263c0c0b481f9814a07aa0b4c1fd25ea038c98e93d3040e1dbc41b879b02d106e60c882b283631c2ca0082d483230134043870d0e12507a0b4ce491e4500d60e789b108b600d41ac8eff0ca23c62054c2f5063e02a20b3c1cf1e9a059622d8e8b006a044e1ac8f02806b00d460040e380c6019474240ab82d2044a008c011015601eca23870b052a0b4206ac0e501b2391a057c041011d02ae9e5801080f7003c71b401180223b0a029c051251900460088f68806b02bc1db8c22804719a46e84011804600449b581f900fe1b1c35d83ed00a600d47858f391f3a3b6403283e101ca01ec7cb820b06e23a5ca0c8359182a19ec335830c806b014c066801107da008c36386bb0e1602ac1058371039e00d407181651d923b9c740835904524a8422d80d517fe1a743358bfa82cb1b1c35d8371039e4dac0fc807f02ca0f84072941908ba059c13f8e8500c60c34335839d18ed059e13f8f1882cb1b1c35d83711e0251ac1ef822881ab073c0d883b70b96029461140358d8e1aec1b883ed26d603540b28ec91d963b9c7408359006905960e781f900fe0f84072941908ba26c403180b50eb220dc3e181650ca20a0c77f416583f23c64797835907790356231944928c902ae00883ed0046003c10c8e171e023b342e88f451e7e019406a405380220fb4011936b03f201fc007870900a638a47858f391f3a3b6403283e101ca02ac03d8f9702ca059c2ee827d0f1220dc3ac87af016a4d9c9a34167895e09fa0b2cf391db2039403f870d0e1239440f380e3039a034457a8aef0bba19ec2f1931e80f7003c71480691db23e740fc807f0e1a1c249758717016a346463b87530362216c57a8783271a079c10f80eb00f502ae79c8ed907c2003c71480691f3a0fb438583031e4a02ac1d1808501d631c463b816501a619ac263869f18e5014e00883ed00464dac0fc807f0e12014c0dc82190322059c7648ee70bc2019472e84c71db603a4a46428386b208a61ce8be882cf4dac0fc807f001e1c241f080e504523c6470893b902ce177413e8789106e1d649c380b482cf3c6436186bb0e16131c34f8f0d0c9a059a114c0e507c207e403f8229097a09fe03292f284530f840fc807f0e1208a42f0427d8bc603ac0258069044a01ee0ba807a845301949768ef4843300441f680230e12086477283e104523c649dc8f130b0e256406a422987da08a403284bd07da03541f086c30d7619347c58637073a31ba114c0e500ca4dac0fc807f1f624bac2c380b5057e1f043ab835510961e64150827b04563bf210cc00f0e1238e4705928f1c660f8438b8d1883730fb49b581f900fe003c3848e171e023b342e88f4500ca035479f81b90bc107ee032827c83730194766808901a2131c15e8f3b1e6e08a4073883883231c2498180e381121c2c99740d5a6d607e403f87090d8e1aec2c38717057e) (q (ReplayFast.packedGroup 6 0x49cc18c891b072a258c1dd871c9047168c284846283b7076c42789a483b7076c4de882f104524e61e6881f0c3e1aac28a482d89fe0f3428a41db83b626944278803127226d441c8b1712ee20b4417896b10671b4c38a482d80fe020c3848833134e10744164b2b8a120d8a58bc9a5109e20bc58b896b939e020c040865b12d6272258bc9a5109e200c49c89b510721d6c36981db010601f4242840510661c524d8c26d06a120ce03f80830d8a1c241b188329273269442788030eb6076c4d8898312722c5c2068976962f020c4d2884f100601fc0ed875b1362260c3fd89a70b4a07e4415493981062694427880303b61d6c4d889830abe20bc1e68081127214524d8c9cf00fe020c03e885b0b1a269c2d18363080a10744bb84d7090126be19483e6934b273c36d86fb0aae2662414c41d06e1076e415882903b6269c08a81470272260c45385671345076e0ed89a50cbe27220edc1db136a24d42d08709075223dc4d5c6d70e2926960ed89b50b42273c36d80830102271c3358657106219f4417885110d220f438c85b50d221bdc26885470bf525ae4e386578cd6195a4a3c3bb12c5076e08a81db1306157c041808112d6251c427496b939e076c4c1855f258d211631587dc8eb30f342de872b902617b20edc1db1356233410a884483b71d6408a89cf0db601fc03e872b03b6233409d88a70ada17c440dc4fb0df51cae395881b12d617c23acc75912d7154c4cc475992d6260c4e786db0dee213c42b87270eb226944d7475992d6260c3ac811500fe01f42f481db135f23344d5c147105126a630b8032934b4b4c422c3b1108916362dc858c90b701fc04184fd0a12216a4d1c07f01061fec28092c5100925ae08a855f139e1b6c48f80830102251e1e6882f0a2e24e63558659138d24de19483ee923f213c37d41b98da606e240ac813102a0f3442885170d4e1bea486c14506c5231630b86150065218e2af8517022a07aa42fc50907e1217641189bc90b7163c4d3485389d617fa425c65f0e2921260a38350908f04ec2314845914e050447b4843810601f426c8482907301fc04185a10b5220ca41bc39107dd20ce4d3882d8ff6260a415c8cd075624d2414c8f7075224d2413c08300fa203a411c9c71043020c04087fe90332144418481786360fa2407c4db09052036a2088051013214437d47ff8c1219621d2c333077e0e923fdc5010b1d1fce17c940480174e2400581fa8fdb02140f347e98b4a11623f3c057014d1f969a987468fc7075404747df8b5a07aa025c04b014d1f6e33284aa862f164c18b41b387c207cc0d941fd83fa0d640b047d98bf21c523ebc5850bb11f5626385de8fa716bc3e7c6d50e291f2e2d887148f9316ac25347c7801e1c523e2c37f079d1f0e19c834c8d331a6438a47c181ae00dc03a47b58cba1c5223ac2f3041a11d23d2c20d0f491ec607882b2821705340aa810b069908a6104806b04511ea6110809127421e123d2c30125311e8e3aa874a8f434efc110479f8da21c522cbc16328ce06da173c2e70b2d1e7610481708f370b3438a47998b5e1c523cac04f0565071e9de8074800b0b6c040877f000a071a3c9d30d00e90ff61fe83fb0d9d1e4639385ec8f1f16c40f3478981b601043bf47818752049a1e4c7a528f60f220e3c2db038d1dfe03e93648efb0194775476980ca1da23bdc04d05651d262da874882cb07c40b2477983e24f323bbc07d291d1dc6007928e8edf113494f407580c201d213dc06504f5024e03e8092812f01f404b41b780fe06da047c07d011d10e6033843882c7018c0b1416180c60582230c08308c1024603e809088cf020c233476d90a620a23b2c8530ff51d8e42988208eb7217c3ef475990be1dfa299c84b0a651d5e42587908eab212c3b1475390b64c5a297c85b0a5d1d3e42d87d68e5b1f243da472b8f921e02394c7c90eed1c9e40c88168e472064404471f90321ffa382c8190fe51ac640c87e48d0320643ea467d908620ca33dc843105518c642187e28c5f210c3e9462d9086208a2ccc8630b3118ae431882c8c53218c41345d18f8e1fa22e5c80f0f25167e41b87888a632174298459d90ba1e3a2cdc8490d61166642286b080271cb400945978e56004a299c727002514c639180128a5f1c7c00941b381be01840d9452d80c207bc07081830072072c0d9452b85f20af2269c5b1257d06c60f781b0897b4ffc9da446d811611b2239c6d30c550d4636b835088df022c2374471811611ca147c06d051d0af604482bc88c71b54296445f8e12166222ec7090b351166384859c87e31c242cb416b80d605aa0b9c06b02e5029e04280a682db01ac0b643bd8da618a21d1c6d30c610e7e369862c86e31b4c317436f8daa14ca1b6c6d50a5d0dae36a852a86c71b54298434f8dae0d3a1a9c6d706a50d3636b834c86331b443824317810e49c20e0c087038106fe04381be838b021c0e2430f8e12167a011c45700450c0e0c9945485ef1bbc38042f580da499a177c00f1c5d0bb60078e28857f003c71242bb801e388215cc00f1c2d0ade0078e10856b003c7064289801e382a141c00f1c090a060078e0284ff003c703427d801e3872114c30127e1083e3c3821e838f1e7c15b41b98cc21c520dac193035d06ce76f8074836301fc07e81cb036906be083816f80d605ba0c8c0e12749) (ReplayFast.packedGroup 6 0x38961fc846c9c4303f40e881b68b27164c96c4e1d88021b3a2cbc05b085107de0878172820307dc08081cb02ee165a70dc6d72529064e0c9816c9c2f213c40f861e9c27142c2144e118d5a0d1a706c4111c17182430f4e078b5a17fa702c40f0c3d380e2ae8dff882224e2418c66b0c1220c43294df5867a04dc1a84def8b7216226ebc6690c1a194a6eac665014a0b4a41fc57310451d8e3b1883e9ba70214044866304da0b526cec25f059d344612f835292db04744a1490b89b21a420f1c1e3018603041ec83ea920b1bbc96448d9a4ee1c6a2cdc59b11ab1c1428a48b988b64992396c5b30951078e1c9890503c60c6c042808905a60b3c3318245070a1cb437c884f103e0ea447f8d4b11e91cb637088d483c70e4c482890b03c61cb445c4859810a0224191896c8e5b0e1468841e39a323674497824503c604541a588d9065e0d1c396885925120e4444741e3810a021c0f14dcf877e49ea6e4c5010a2d368e04580870b46368a6e1c6ed2571250e27f854f0a2d24164a183851209368e28484589b3b0214044808705aa356638981e692db197c169491d8c5a187a487c96d123a0edc487496d876a0efc4b64d4b8c121882496c25f05a91ce6496873899571b846a5492d925a433c0e890988e671ccc4334739995645021aec73906b9352e1ae86fb0e731ce442c4d3d89f212a246ac3a911a9346604280870b5a079a482c3a91209345601380c102e534461d888d8995743140ea9090925b072c0e69086848316e4496423f847e09043674c9981020b6ca0847cd89720fdc21c87cd08cd315e032822b0a5d311606d80e51f7117ae2f385eb20f504f609e8352986708140df4c238dc61c6a249c5ab09261c52430c8611099273e31289cba5061be24e4c2f5055125ce206841112e5271e40c86548d531a4c1b0c73510a90d6e1ad86a906c126f602c8150936b071c3a549a78a621cfa4d2c06327e9266602e803282cf0b6c18481672875201e101810d02e50f3e10282f9079d1c8e391886b100e19f433586530d4a1c620fcc5b303f10bce17983d888eb0fac23a83ee926b24d42de87eb130749dc38c4977875a2daa48dc395123525ae1ca85750e0d1f862d487e088eb11d4301484190821c6a4b1cacf075e31924a3c6070c4124d627f85490a2d18a6314881c923715dc38348f78b7a502c466c5ef114f1c9c43547ef8fde219a42ec5ad0bf9216e18d83ee90870e4c383483982720d3a415c25f069912062d48714885f16a41b54155821206fa0a7c1550032053a1c4c66b0e35076e415842f0902269c0ed89cb139e01fc041884312c60e244da85b90b1a2014391876510d620e44c185751332229c281940b256a0ecc48d884586fa0faa41cc9cf0b72151c041807f0b1a200c40985ed100a1d943f785010a2a26642a38839139d0e260ed89cb0902269c42189630a8e273c03f80830aee15c4453899913061b942e287fb13461c8c091886b11ee1c741c483b307d5210e0ed89cb139e01fc0418843136a15c44cc89830dca17143fd872310d61c741db89349087273c2a381db139601fc04185b90b1a201440187ef0eca204c2f785ed043a229c2ba89831332140495588398dca10ec29f448183b6272c36887090b4e1c5424089c9139e020c0408665138e25dc32b87dd906a1ac442144818b4e1c240ed89cb0da2212a217c9cf00fe020c03e8481136a10bc41c89830b5e168c4bb8947134d10be217885b03b6272c3ee898306d6211435f880112c51f7624089b5085e076c4e586d10fba15744d387090e2a1994331865f12ee13c44de89c9081e136491847e18c0617f41f7847507d51206466842f03b6272c3688481137a198c38a87e10d8a0dac4c14481919a076c4e586d1010601f442e87150cca197c4bb89c9138e103c24048cd8b5220e44c1485d83b623344e5442f885e21744c1885b0a5219944b548318c3e1d8c418485d885e19943f0c83903b6272c36887dd134e1c2438a47dd80fe020c4d287fa8c57196c351448189b21202217c9770fc21014041807d090a1f74315842f08362172217c40512ee216c3f0852900b610a4217896b83b6272c3688715119b1aec3804845875e0eb4466814711ed1f864bb8405010601f43f08982885f020c03e896b108a1212212c425003a10ba240c481108a208260dc495085d301e3618714965f1c0435e847290b7216c4c1883903b6272c368807f01062cbc3fd89a70e12301c38a4c198d960dc2603c85b1306020c03e866512ee10343f0c7e109092cbe42d8983134b201c33e81db13962cbc2028411137a25ac4d24b2f980e201258bc397063120e658b89b5107216ac40289770fde10345974b1780fe020c03e8b170ff6269c2d2897709ae103424087e18fc2301e3f78b2fa556266258bc08300fa201c3188b17134e16944bb84d7081a120258bc8050fde157438981db1396140428a8405082226f44d2c3bd0d7a1c0242dc9cf00fe020c03e8823134e216c2d785a912ee26d44a3c4d70b1a201c318848290b7208c4d389cf010601f41b7846309fa216c4cc88050e46200c37285c50eca21ac40989a50a821c744a389b50bae17b492790b109ae12544bb49478d7e076c4e5831903b6272c4a388a702ba0e0448d494783b6272c4e79273072a251c48d49a5939e1b9435f81db139615442ac89b5114e)))) (q (q (ReplayFast.packedGroup 6 0x23b63d089909193003c0128021002a05d446485270856109c0a686d30cc24a1a464c06b1192110c760912691932324894817d22e923262fb912d02fa45e2325c8d10c9623244768e8300d23a9482b48ed9d06110c7548ed09193192c76d81050196031c4c785df1231192e0828e83136e192c4bf85631d66491a325c8ed11a2232429286d50c963a6491684491d7923b646888c91d0601a4752904c8c97041474189b711da25fc2b185790c9523b646885271193491c0828e83136e23442b788a10276050446483b111d939a68368997a482113492348d1a1de01a414080cb01723a24221843f088a39a487b90f521d243e42fb8ed8846b07344da4233846a08cc2cc47998b3221320d4cfd708823f52082c0690bc606a408289971fb104162f18e8311a23a040d481051dca3b9c74c8e8300d21e642c1852520fa3a644e687ce8f33032c05c8069004241e4716902709e627341a5879913793b9e7728e83035201a42c090529dcb06a40349057035201a40d0899720fd3b8637e88aa820b06a40824e378c2611ca082c105139a032c05c84f3048a01b403482ab1d3201a471b8edf9c6a1c5271bc021002a16bc2d98ed30c73008400a8151029a056636b9286820b01a4740907c82070b7402f9451282238dc29892ff0c7218d4081810504f616640ac884d0dee22aa480c2e927f923462b4855d0ad626144558141027624041d888d09db711144cb925a9d533a647418ea90342160c36a85251db610fc75892349db73a0c2c186d51d323af69208eb1939a1c52325c0cb018e177c92241a98c9606a47408eb11d793b6627989cd1c853b4e1c581529d7b3a0c75e9241139a3e3474c8e83248e068472785829d63192c0d48e811d323a0c06580b9087e111475892391ef248d40d084f3139a1e642c14eb1888a3a0c0d4864b1d52032c05c8e8124aa13cc24c89cd1f523ac2325ce81019602e4877843f1cd243d487484f3139a126475846478c961af43234e69804a005436a86d3085639a20d4c1a921c138fe901844523e906a6741806b035205d42b58e3f087e3b4c2c185271daf44440be915c9da7445c0be916283533a0c03580691da606a4455856924053b4e7418ed18af2149c767d1eb1d9b10fc8fa4ecba3de3b2621f91e49d8f04a42898578936b00dc4da80908f4707543d14ec39d86450c0e8909a9d8707540e590929d8305f48b94ebf8db61c6275ec5690aa2266a75ac665014a12b2759ce830af13ac674c87149d5f009400a865d0cb610a2754c1a10a4e160a753c3b7259d3a960d085808f770fdc2304781818e008494381c08363140428a87eb0f76162c0e5878103613a7e2d187149d33032c06387090bba3eba74bce971f7207447fd4e9783aa072c7db4e958e4e17ba3d1c0910f4604a2748c65d08dd3a36732904c9d1701a482b4e8980d23f6a742c38111253a0e4408e81932e398a73fc06b00d23fda73ec069204539ce32d83bc9ce3181c30f4e6f89fe4b2a733ce67088611248724e6780d23f4421d8fce9ca701ac0348e5282b3056c0ac93269ccb110c22491e29cc701a4924844321053986091851a9cbf01ac22191331cbb05f48bf4e5b872e1c1a4cec55d0a96263a440c9971101244e48985590ad6263a489c8a10aa2226a440ce5b072622040368e5d237a01ac89d89131232396c06480c7133a461c0be8381110e0d641eb921c9cbb22044898e5d123201ac22291349cbb244c4408919030226742a888a0933b0e5c72d491980d601a483f8ff50a7241c2489c8811cb603240638069131e39744ce907f1cbe2554730889b07060f5c48c89129cc301a410e90209cbf01ac0348ff5072a226c0bf9020933b396c1c9806b133a263c72d80c9018e255472f8e6111360e0c1eb89130776448a730c06b043a441272fc88112aa396c4c78397113608740c091869cbb01ac4ce80c9018e01b403491bd206a442c0c0889b072a0e0c4aa83d712260eec8d54e5b80d2265c82a8881132e480422291f29cb3414c0bf8fe69103265c4404e539366394c7e6806b00d239560bb8fe69ca701ac4d98069202526ce4d9817d030642e24d9d0cd02f243f24cbc0cb018e177a4b0c709019602e427989cd2575220644089b300d23ebc368899720f625844e68e4f8a4a1c524cbc99702fa462a725c17d22c9273606580b909f2197427949b3910205d42bd499780d644fa4b0c06b00d23fd481081771fb1246603580691fea0d648304911a382492431b925c910322041cb85750a8e224c4828961122224624b0c9051126031c06585df0a8e03248f989b307ae47744b086eb086e265a4b0c961077627324d9c0c70196177c8f9854725921bbc4d983ea932f031c06585df00da26744c789970bda204493b87190c6e47024d9c3b3136610dc4ce8e4b131d26ce4e689b31c971b64445ce490e3922062a380cb018e228445788811126221c2ef888b0766392a445d1dd077e222a725d2c31c931e4443548938de24b22440c6ff071a1c0c44983ad1101391e32e87989c7b38f42154e4389321c52720c5a70e2938fe0358069222641340be915e914b229421b889a922b198c1368c190699244648a89131c72244271ec06d1c77184c3244e039c061caa71cc4ff259617b43fb88109c6f0b743be4e3384560bac0fd4e2f8b620daa715c2fd292938a605f80bd0d15) (ReplayFast.packedGroup 6 0xa0421f81a900d645ec2fdc17d225d0a060d48ecf02a606a421f8281034243a2140c105035210fc140838f8a76226a140c06b225d06a60a98105019602e40358025002a0e3c0d484270a4e0a0422190c321ea14ec2798573113605f486b4281804a005421385271d1106a60d48153004a008400a82810a4e3af40d0842b02a20d2c23981a10d8625ba140c5fb050109de21c800d04ee4e7a140c0690502386487a8eed1c8517ee1c7806908863f6a248c73109c90e3e8778069057e06a40a98025002a26da1c3c6710c7506e633883bb184506a670c81a903723bb403480950e2906e60a980690372149c7e690db088643720dcc1a900d202540dc42359c321c520d4c069012a38640a98105004a00543898523084e16ac24c85a509221e0411a81a923de47b48a38587134217a48af423580d202543898025002a148c2138e190b4a1e0424884990b5641448278fff0b0e26842f49012835301a404a8713004a00540a98523084e38642d2878109221264082806b088644548fb91490a76161c4c64153819602e401280150bf606a40a98235070e126421385a909e50e1e0348387209a112c8f14387888a10f4825423582a606a42fd806921be414c8f8897f087e479a0a9c5fb004a008400a82350b5616b42d48427071e0e1c0a9838b029917ae36f86fa871f008400a85eb02a605341c7898512f6158c4cd45eb80d217ac7e8844b21c917ae222843d1f9d08d60d485fb019602e4035806909e6126411a8387034e244a1c3c0691fae43b421f90e6846b17ec38687130352032c05c84f30e2225843c0849f0b6616bc24c847709a2041403580690042005431c815302ea0e3c1c385eb046a1c9429d8ff3087e44aa392c98f12f623044cd8955102a085c2f845eb933a26144bd423580d241bc8bf90ab22a2037c11a41a98bf604142da80250042005476081a90c0239a42f58725247e45fc2248e5f0bd248a44508529084e16cc769472580d62674225844d244e44c4294853712f517ee082872510ea39a403485b500d641b48378fed0bca14dc2fd898e90eb3bcc4cb472580d63b644728445227a04143928ed911ca111471f91d710ea05f48c44e3f80da46fa472c06b226e3b6447281811cb923960828e3f248e14dc44d8391071625541d688e490eb12fc02f81ff0a7621d407082dd0ea6269439e800300e938fe71f8ed980d242040348ed91c323bb477ac07b0e293bc603482bf0e293bae1b083d2835306a477590ed089a43aa775c4451dd3110c87941a980d206a47e84ec19d823ba4222844323f53ba68f8844d23dd39a60348ef31dd51c9639281049c4748b422592468e4b1c9470c8e2311db23447c2844b1ed9234621f844524711c964b985b50e2a17f44e685f48c9714ec4c745eb8b6a01ac034901920de17ac7f68537131d17d603485f50ede39a4222907c8beb3b947788996820b2344325810511da1c94221843f088a3bd477492370bea48c277ac8ed0e4a041421f84451dee3bd47794ef79c323dca77ac445087e003c38a8eed24713bce2228ef188864952392c10511da265c0828ef1248d0b8e17187249ddf17d40078eee9de323b4225864b249217d4007922d1f1a3bbe38a8eed819602e424d8eaf09e926162ab854b130923b6082806911da41cc0348eeba10201a4220907c90c321841e94ee9804a00542948ed18b56109a760c069209a414c220905091db192c08288ed1da23b947608ed89dcf16743d54ec19d82386405c80cb09ea3abc9484e2d9c5a41ca772c06921013b46082806921023b4476cc06920e601a4716c43d20d5388e0348e2d1c4610f470f4ed18c9623b4760849b1c324a42760c0cb018e4dc2752c3910295386601280150daa1b4c215497f804a005424c8529084d23b60349082820b192c034810511da17dc841496f8a4e3b02476c10511a201a4012801511da25bc7d7907b20aa10ec0d0897f20d125be468864b020a23b403485f312de10ec75281a10ae6025470c904b1d973aa438a4ec19d7a18e2752c0691d4a41ac75ec5271d513a96034807b0f9d260601080150dae26023e7c9ab004200543e7815093031b540a84973819601b403480252926008e01182ec92df041448cc06920f924064b9896f081e2602476c105119301a483941058a8e192c468810500da01ac4648449087e23b42b98571123246cc898917d01be05f40f888ab11361b7c37b884d24ee22bc480871c91db10fc224840511da24662fb924891db01ac01080151d9644c40d08151029a45f41a581c901be05f40f888ed232d2326007864b11a204140128015123217dc2f988c9034215cc752842b1d5220ca464c64b020a234448c85f7001e009400a88c912fe3a9673291e4919323443258105123217dc75285f311923af42939235088648b275ec0df001e01ac010801502a2053436b834b03921c547548ec10886449c75e91929d83037c0359129232a3af60f888ec9d53009400a842b0cc2109a752c00f004a005474c89b722c2110c8af4e99a2e6110c8ba4919801e009400a891922f23a644bfc527085625fc2134e99834245924dbc5270856109c0d0897f8cc218e248cc8c900d6008400a80df123248ac8f991350a4e06840f88151029a0d2c0e488ed2331246622192570bf22464293923a923348ec00781b9804a005421581b9084d)) (q (ReplayFast.packedGroup 6 0x1e1c11081d52151176606f800f03621e4c127c99d247506c670c87668203037c3c940a992c21e8c25c83f70e961d1c3aa936101521d3c4ce81b108c1002e0e3803d007217d42998175020217cc06f8881001601d4221843f00da46bc01c80fb0196031c39e873f26a61d3c3b0899d0ef21adc8dc8431086a11dc24a85d9236e1614230400b8016037c221843f007203ec02f9235233a01d4115873d0e7e093c9a984950ef2493421880830a61002e02f800b08860a748ea400b83e2037c07d819105ba1cf49de935326721de421b84350015220622190af01be00e403a81d501be00e439f864ba742023a219c07d086517ce2219184886708ac21989910862269a219c22b00fa035c4c8873d26a64ce462b8163086602c40fd4101888610fc06580c7004a008432585a10b5618e42d685f3038211b48ba9233229a48bc29d8587020109460f880df00720942325c573088610fc00792351f423b2a2fac1c71cd222040e3843f088a48e40e385f5007a22040bc8069022a01ac0d3838f0c96111421f8ef71ddd192e0e3844524b517d601e888102f2071c29985f50c9614ec4aa464b8bea220401e8179022a01ac0348e83034e22aa2fac1c70bea192c76d88808beb032c05c85f509e611dc0e38881088a10fc77b803d02f2110c007811500da017c37e88570e4e23448df89850ece494485984b907ee05842f8498d8e4e17c24aac99b072e226a440c03d1dca071c0bd8539022a01ac03489548a6700f408a8e530a65172e2b9889a8a6701a42e5905682c300fc03e80fb03e2258406c874b0e8e4d84299875304ea05823b3ceed019602e424e84f30c721c522e5c88101be459a127c025002a10a435b861d0ece172c1274881807a00e403a8ecf0e7a4d4c39f803d0072071c222811500da01ac034805f034a21b44cb888122c6445c8d1898502ca07c407d91f909720fdc4c6499780d200f408a806b034a21b439e93530e7e071c221803900da017c8b09115234205940f880fb02c610c421a898d931a14c2440c069007a045403581a51c321cfc9d081c7088600e422280cb01723bb44d084f3114211dc24e89b7132e16d444092ad1dc126de87e89612119268603480950fb1265e034803d022a01ac0d2886d0e7a4d4c0e380fb132e45944cec1ff0a76058a4cbc03d01f61cf49a9873f0072071c036805f0ef205940f884310a7610d429891a5131b09d43a946b78172009400a80a7084e072435b4985804a005424485db1046109a464d22d089249020e3c1c723051ade2898128838f071c4bd88c9131a00f406f8039130a1ada4bdc5e312f5071e4c681c7119200f48f7806b226207c407d818301be00e42fa807504a21cfc2f187610252144c2bd83970af1263601081c9018e00f40df81cb22a526160f88250930307c406f8250838f071c0f886b780d644da0e3c8c9007a00e406580b90d6e13cc23b8981038e1d2c4b090ac838f060c06f8039038d260606580b9139a13cc24e849f1de21b543688f6d089615e47c246b7919200f40c180df007225fc35b42818bf20a024bfc1c70f0d1ade2f188c9007a060c06f8221007a232435b81d521591ade0e581c900d20afc06380b90042005405385ab093a25fc0e086b71eda0a0235bc0b9002a029c24785ab00d20afc22589810d6e3e142fb83f0930302e400a80a70b560a024bfc069057e3adc140497b8bd23a024b0c1d512c108c604082310a6125be01f896181b202424aac1a711351ed601f81d1025118e601280150b523b420d4c5ab0f69057e0ea87a882a703643d14105877a010e3648362807b032c05c8069020a054c01e8043035213cc4e6895502be25847e8806903420afc31c496184ee057c06580b909e627340348fdb034218e24aac03d1d1506a60d4803d110d244e03488e5a02e407421d9018910f01a48398815a0d610ec83e47cf887640ca3a1d03d0876410a021c03d1cfa00f40349057007a01a4021907285031f3c38a404382a600f40af81a90502041413b87430b6a17fc02187cf819602e4250884b09e9010e01e806900863f123d0c0cb017213d432d89008503008400a85f90b5216b414081a102991d0e082827702a600f40af87148e4b10ec7f8428180d2399c7ea42778b6a032c063806b00d2009401087090506524c96d853b0ee226320afc0690042005436b86d51c0206840a8410386c21a42021c03d02a601a40108015008615dc2b8838d02a23f6a021c1a9007a01a483580d900fa04140a9803d050207d473f853b097e151c034805f07e6010c0af829d208e3f6c16e81a10eba040c3e8827682bf10ec06580b900da01a471a8fdb20fa01ec15481a102be1a6438a85258cca13d2140c03d00da01a481b403d80da0a048da8281001e054c01e85250e4a17e43a18f490e291d0e2fc800f0e8639b438a4743801e06843e747258a4a00f414081a902a63b3c87780cb017213cc00781a1130218e2292c72508920a04920425182fa1e8403a415f80420054292814d0b5a160a01ec28102be43bc01e823104564714163919a82bf06a4767403d8e4a00f4224828102a60414035805f004200540d09137248207fc4e685e32306037c0be886d00ea1cfc3a1859d0b3e08840e4814b06820d2c1ba889b2336221c0af8251081214c231cce4f0c711cc632d861307791c960d4922d0503) (q (ReplayFast.packedGroup 6 0x1b601e8177001617d429981c7004a0054450806d0dfe15c4054ce3d114901b601e8177001622842fa88ab0afe017e00585f50a8e071c03685cb114a14ec29e86470cce22bc022c73b0e31008670c800b007a01a402f817712f6228431c8021112e13644548eaf1de9008601e805f02ee002c4bd886d01ce07c40e384430a6601b4034847701523f1481b849520ee008482380ad008a0a74814402182ee0b7401040ad838e0fdc034844300da40dc01e817703e2039c4bd800b10da03ec2999047053a40a462b878303ae0882054c03f02bd017e0e384431cf9002e05685f5001615cc29980dd1d5218e406482348043039c0f880fb00be0c2c1f182248017002c73e803d038e14cc2fa800b015a037401080cb018e25ec4c7853b0bbe398a010c0211231024e97f81fa804303240ba8021004a00542158573012602a4214847701f6032c063806900be06c47e08fb9010612e41fb810103e23ef407282dd093e086429d84651f861f5c23040a980da01a481981b11f75024e00a8025085211dc215851301f601b4034803f0126054c8074093802a0094214847700be02cc73e402182ea03ec036806900be009400a816100fa00fc01090752066407425c83f703e2075406c80b308ee109c28985730aea04a4219875f26a614bc13a8164804305840648e19080a05d435b847709321074049803f0a8e03ec03680690042403c81880d901510086046806900be02cc808901b188a0b7425c802103fe40842fb8eb28043017c059803f011a01f407d806900424a7410c83592742405404881c918663a5a059c03f00fa03ec0f880d9016625820b0c0c902ea03ec06580c700da01a402f891903621adc7e08fb91f7611dc04184b907ee07c40808fbd01ca0b7424f82190a7611947e184610bee1f5a080c6b709323864049c69901250376065802508de17d40568101001605d401e80fb038e01b4034805f08ee12542f981c101ba40cc80e81f103aa03644b780b38e964e849b0821902c602cc218816081bb00f401f800b02ea037473e81f112f6057a0e0c00b086906462ca81c08203122435b40ad801617d40ba803d01f6071c06580b900da01a402f810103221a5c1188e7d03e20a042798477091e02b4817903d1f7e0b7407281d512de4e8410c40ad819602e4279848f08ee07c407d806900be0fcc0238761016602b410c93a112c23f123b0c0cb017213cc24780691f8a032c05c84f308ee01b4034805f02c240da140c1750d2e39f401280cb292603ec2f185f70ae60a041f980470ec2240436987a10fb11d860f8806908ee123c3b080ad097e057c7e1476180da01a402f8761205a05847de476183e203ec036806901ca057c7dd87611f850a060f8806d00d240bc81e906905ba039429d84bf134908c60e385f50016064434b810102ea00f407d806d00d2017c140901b2062419482081f107e6011c07282dd04324e842988231045640ec81282c50fc63f0224fc1f101ca2692140c1c70a6603242fa800b03221a5c0808175007a032c05c80690502127c27989cd09561c442d985a50b5e1e0474b87671d0614ec46047678af217d224fc0c90bf215cc24f87150fb601a43d0906a893f01a438786d31c3e12ac4804281897203ec0368069093e17dc1408e311c12383c70a876183fe14ec07282dd1349127e06580b909e6273424f80691dbd1d0e36885788193032406393e100211a5e0658069004a020c34b949305d91a5e2f9808300d21a5c24f848f0942389c38a4697819602e403484f310e215cc1408873081a387a2f9c07d086b01a47e242198ed60864a284191838e002c0c8806902021d0c16e8533122603940f88175007a03ec02f84350be625ec112830b072221ba2f9c19105ba244c07281f102ea03ec0638069004217cc0fe93610f0e087c0e481cb037e401a2f9c069122605d482e839103e203ec02f886f061617cc10f443580d2002c08081c70e8614cc48983e107b6064416e80e503e205d401e80c7004210d421d897b20b61a5c11081c9039606fc8014745a8761e9c64c469783e203ec034805f0f0e0c2c9b0808100fe059481c900306aa0f3a21ac91307c201a421a905c8be701a401081c9039630cc803443587b6032406387c4886703ec3a9875f1d8d0c2e3c3878326c21d4c10cc43502c5040600585f50a66071c01e8101110d064603680690f9e40ba080c0691c6a024c34b908500da191c03480fb00da017c14e903720d640a431b83f3008e08ac43b82191c65024e06580b909ea13e42fc866512e61c52005c1c7001e10fc0058101012606c48bd4093820201b48ab8101038e00f401c853301f6024c0ba805f213e035c219829d22a9024e080800b0bea071c01e85f30126035c070909681271adc23b817501f6032c05c915903221cf49a9899d01260c2c84e868d0bee13e235bc0cb0172009400a84f30ae6109a049c1910e7e4e8401c80928617064416e87450e5e0c2a2f9c101038e10fc8bd41018016071c21f803d02ea17d406580b9020217e427984770932127c35b41018016071c21f803d001e05d42fa8101139a17cc0d88f790e2917ce06580b909e611dc21f85f30d6f037c85481d5136917ce70c89cd0f8d04060f880df007205d407d8025002a178c2fb85730bb2093c213847702be04044ce90b4849f07c407d824f26c2) (ReplayFast.packedGroup 6 0x26e2d9809a9d1f13147474ea9865e1d0448f4e97882a24e2747c4eb293d3a2e08e8a069d131acc35a86429c9f048c72788249d0716f438c4e81886e155c37d88550cf618ea4d4c32f0dd61662210c3a308e610844d44e7fa8c21a8a468c7270e3e1c1437284ff0b7a234272ec6130de71bcc72e4e7d875a2aa23fac0fb093d1ca60ae87f50e52062a734c6dd0df1399e2688e638cce1a7a70ec3ff1c391d5e3ab824a80ab01540534e5f89fe2b9a72ec28d0c91394e1d68aa69c9f1c1428d47e392721f8a721c2af00960b5a71fc3ad15d938f654f83af16d922be26288ae9c670c7c3514e31882a4aa24cdc99b17c138ae13182d09c4f0ec41d488b69c4722cc1d588d6917f0ec445f4e1f824a268a70cc5570ded385ea1988a49c2b131427c4e0f842e084c5404e0986360a9c1548391056538063628714931f04d4019498d931e26326ebd3e5098a12b23e7c7cf15d5364e2b4856f1501364610b89e69037206c2f74d8f8b7a366a486c5af083e2432404c6db10113636016802f057a03449f24d3b875232e24d2c0cd019e2692659c20507a91cae401872a91530ea44544c99805e00740a84c57874e2d72622c0a51867157c43186fc98470e9c5b148a196be0e9c5ba489b91360ea44504af3875a27461d48c68939b0ea46594347865e0d1a4e0c31f05ad26fe26885d8936f1b9c1dd871a90c716cc42783cd10c526d61d58aa4802b183436e8014934f1c1441249a5857a00c49f242758dba09d46eb49a195560ebc5bc499d92e62146428886693370eec5a64997880a0dc24c7c3b1075a2bca4c6cab1075e2dfa4b0c96110e524d61d88b0490df213c37e47b5926a21ba39dc73b0f692616417897b907a1a424b9c6e30ce21c624aac9551b2525be377864292c70a8c16b496187620eb457849558ce2363249ac3b1075a2bd248cc39507d5244e33586771b1d2406092812313d92376335867717ad234628a853f087617b2464c1250246276a460c3b1156d22be266869e91574b5428d48a9875a31d2452d43716f522861d68c6491372d641d38b6e89f717c427d86fc912f19a46c84887886e18ea440c41125551a0e3b3868290ef0c6c16b48758cd64b72439caaf075e2df2438c67d10d21c6a437cab3075e2e02436c42104df09bc1b8485190a20f4a41ac671184520561d88ad48fc7213c96347dd8822273a3ebc6db25091a5e3b086968f9f085451d47c796ee0ebc55447c58f8a0ec41d68ae48f8b2a841d78b6e8f6b2ab43d1c3af16f51e8610e89d48f332d9c1d58aae8f27085c69d47818752276218ec31d05ad1de63bc83b10eff0ea456a477996be0eac553477787520ec4567476f95420eac5ac476b97ae19dc5f2476787620ea456d4761875a0ec41d48aca8e770eb41d88aee8d6f1b6c3708b528d632d841d58aa88d2f1934342c3af074e2a6a341cb6507562ab2326ca9d07562d5231cc0db0efd0e1e37183868bf31b9449a400581b600122fac0f30ef5071e36f81c682cb13440b240fd81fa1ed2258c8d11c45037625880dc8323081c0c845f3807e25822ecc5b31d6910d61048e2a87e70eec961427781ae1dda065c07f01063aec75c80811d5a511c75593991d8a1b0c35d83f2818f1c240e2802f0386033c9f28205002101a60638069057e1c2406582770bc23eba075c20701d50c5e1038316861710d4185838e87e718dc32681da861717641f9808300fa198c32f830b1381176632f89d08b970ecc1f6459389b617b229ec3ad0752248221ac38f086a0ea449d45338e6e49d224ac663137d10d63318435010602044108657138910d63ee83f288670c6c1f644318246250a1f9c66507e50fd634a830507dd0fce1d48924871f020c03e86630cca23f446e88f30617208441a86b1081e1212140c6ef0e0509d640c86fa849f1b2c32442398d2a0d8437e41b3830600e40d94235899e08c610685dc84430ea41d389f28433258c1d383ab15c907fe1d383ab15cd071e2a684ff0a8507062d4846283631ba436f86e51bed059622188c8822321d483e876f210103ae0888592809703ac02541618b42057e284845e82a7081c0aa41018c3600ca022c6db008903761fa847908c1032608693d6817316b442540b384720a3a054c68301a21a12035c54f0aaa156c6c2403d80a20aca012c6dd0c0e385c37c40158f321be2005c06b038e002c00a8e7f088a44f200ac01500d6002c0e38025087e110c01e80a9016644e4035806905063ac2059c06b0166126489740b380d644e2054c44300d6032c05c84f3227101b62d981ea802b002c0e38015004a10fc01e85f900d601a414187151dda44ba01ec06b1c323a3a012c00b1cfd00560058e7f038e002c03584432271002e0e38025087e110c00a9235001600f40128179038e17d4054806c815b16bc1b140a9807a00940bc81c7087e00e400a85f501f6178c2fb917b01be17641274025807a00940bb8e7c804b002c2fa81c7004a01b60568580804b005400585f5038e01a440a889b0bee14ec84140218a02145200ac03d00da00540bc8e7c802b002c2fa81c7004200542b880ac802b14cc2fa80210dfe002c0e38025002a02a2010c00b0bea00842bf405f8d761c52010c00b115601b401085f50a8e017c4508ee1131a215a036c00b0bea01b42f1858100da178c01e81770016071c056c38f1d05)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ca67ecf13075a33f281ac423210d3fee284850d25b126f60f581e7021226f26e3c05b02a136867608da11b8d3f368558d3e836306c481a431585aa0b5c18a82bc826707ac0f3813321e939562b18ffa936726cc8098e551f99442e9858128a20b04ec41f51038836142c1b150f5810e00ca86ac08b21a943ce1da8b52a06f1afc32441bd837a40da874c715286a079a22ec5df08b943962798e290d3943761d9927a8407080c0b6416b840604340b550db840a4b62034c06903ce07ac04390b502124f8c02d801121ab0fe401950bf8ad2158c646447188e218541fc83709fe73fcc86a8fd702fa42fa867c0fb02c5433619182d69fe7407c7f981832205407e0bb8179203d14b68bb906723a2439c296914ea18b0c8c168852b07d942d6018802d0e124b6498a80cf2163524c00850af86021a2a855ccdd076a3182821d043239e10fc8e9446f8b4e14440de846f066f0cdc22c446f8b4e3dd422f846f037a4a6a0ddc1bb08bd4216457949e89e71a8c279869c86bb1b6c1ae92c6a083410484250a9997a16f46514f018ad23c0284ec0bd01760f5284dc4730d96185430b8351213304cc019509786760cf401950878836421a279c4c909e5424e26384f28d431a2c3505091a0621a7496b8010a10f051c83f508598ea0efc6094da18b7a368263bcc7707522e0283fcdf506a20cec019507b99aa19dc667501b828e0d4a7f3cfe7203541e62d8926b006604d4231472d814a1cb283ac13906a541be1db83bb17dd41a62af8bec99fb3c5c67e855d1a453c5e2b18f16a0cb136492f505d876a28ba7b4cf6914ea17145344f498aba3d2253fca7f209f16dc539504798ca0efc601504187760edc5fe503b8b5a1e7a7d2c6db1f4940e62d881ea8fb716cc3ed4f758b4e0fc2198c331065e2fca236cf750f3e169c23650378a22117a81ac6dd1b7140ce59e83bf16a921464288ebea06316b438a502fa05e15942a58a34a05f33c42ac8a32a037406c67e4fe79fce15347f38567146940b62ab8d0ea0530ecc1c450258ab629827f3ccf10ab628ca7eacfe70aca3f5280dcd0d0a9e290a78cc3bb1e31403e2b1900ea033158c808c56f14ad403e6bb855b14bd400e2b185571aed3fee2ab8cf0891b123438a4feb8a9615944fc4fe79af615645314fd58a9629c27e7d1291fd6110c8934fc5981e28fc0ae8d089f8718247024dbb8db61b7c6dd4fc18db61b8462f4fbf8562115c32c4fbd817a02ec1eb4fbb8c12194a7dac5c51f693ee60ae91169f6f19ac35492c69f6b140c9594fb18cd2221a4bdc81f12f53eb63728f950e313e9637286e718793e8e1c983ee9f3f1c149544f9d8b62118a7cdc5531ae5186633584df2561040630c81009e5f186c7974eed880a3bb26d6c5571b593e5e20b836287e71b940ae83f31f2b19fc2a04f9390a23bca7c8c37b07d53e2e16f80e925e526be1bc89ae9013502c4048866901b154c4064f878b02118a7c1c25504ca00ca7bfc391126d3df636f86e118691d3e1d68b488e8f1d3c3a3474585b61d12754c6e11d513dee37b92831a953dc640f83cd1a963dc428b48d991b220ea050c865079a250a036c0a100d93dde0d681e49c07157470146818d022092466c8cd0e393dd62d98eca9ee70e0c9644f71822a09141a84623880a188a7b7c6e50dce2d0a7b5c13b0aea118a7b4c5b90b7a299a438c8711ecb182432a4f6387260faa701c4df1c053d7e22d847e9ebb0ff42144f5b984e296c0ae8d729eb30cbc7abc6e909fe166a788c6df1e213c267848458901b1b7c406410f821e05ba7a8c0cf09ed3b4676892649e9f1314a4f4f4d8cd63b82253c457080a129a7a5c54b0aca29a27a4c5510ad6295a7a3c14304e20d427a2c55d0eb31d649554f438af61c1a79fd2c100413cee1c989369e7316f44b94f378a0616dc95a4f358cd626da799c6c125913cc605f85de866f132c2374335881a4aaa173c337066a0b9c0934f2f850e1922794c65b1c6d37be32d83a28e5716e43958dee9e4f140422d855d081a135c28a847f0c621fc2791c40d00413c86280927c9e3f136c3358690884f006c01884269e3b10641b849c7938e1be278dc60d0cee195278cc66b24f53c5e2b48cf29e273c4c5e3855d17453c4e2b48563173134f6042808b016e031469e4f118c1a19a47404d859b0a15742b48f1080d736142ae856914c601ac6bd4d859b0a158c7894d859ae2155c6c24f138a9636aa788c5511af53c3636d86e10dba3162785c60d0cd21952784c4cb0bbd3c1e324864305161a1a782c56b0aa227e2081c4d90205162622d85889e070fac14e83ec9e0315bc2ab8a689dff021c04281e89dfb185c1214ef98dc21b7c6024ebd8b623af41b54dd79bae12aa77bc4c527c93bd61fc846e9de719ac75f4ef19c921c62777c103258d3bb627e836a9dcb171475f4ee18d520f4a76fc6710d211c8e26f810307a5162628185c50e46162276dc5c50e31163e0d6858e9db310dc1c34ed382ba0e4c88c4ed18eca2012767c6db0dc23172765c65d0f3d3b1e333869c9b1f16e46c74ec58776502a760c5c50b7236aa75ec3630276160275dc4d70bd93ae62e28da490474a0c37b45978b4614241b5882307f2165a75bc61704ae11ca75ac60d1d013ace1c98329054d3ac632d869a9d5f4ab496349cb9396382a756c4111d57383446ac8d51049) (ReplayFast.packedGroup 6 0x40147ff900700ce12cc1b2836720023ff40f982e9263d03de06c808d07b6178c7f882831fda26cc259812903e607bc7f48fdd07ca021c07b90ab04123fbc23d85f30ea21744272800b0d1e1e947fc42098926132c2ca8e24825300fc06c82230f0a4cd49d0809108ee11ec7f784cb1c4a16142ca8e211fb903f60b080d92216076401f85130bc60f6c11281b7025203f47fa412982c203640ec803f0bc60f6c094819183de192a094c0d92216069c0868161036e00fc0ec83db0bc6402c07ec1f50c9503e606c910b03b202343ef8161007e144c2f183db044a06dc0d385a9044e1e1c3c28755274204a407e809101f211dc18b81910bfe17340b6816f041226bc0d545cd87b603641138783101621e403e8ff51fba3fb40fa84bf0ea607142c285cd13b206fc1e082051fd106462fb945d1fe23f7423d81911fdd0c5e2d486030bfa0c5c8da8fdc836f178c1ed80d902c200fc0ec818312fe089a0b0d10b034e07640b081b7006e3f2406c83db0bc6192e111864b0f093f260f781f11f92043486490bc8b9f110c87741b7a2163f6a0b0c4d101b2442c0d3808d0fbe07641ed84050bc6058408683170a8e15c42fb81b72182088c7e887831f8e3f6440584bf0a76173c58a86db0df6215431784549fa304347e889e11fa705f48614fd1821a43ec86141b7821a3f4485d80371301058606c910b03b20f6c2f190cb03de088c3c293a102c246f47e8416187b603640ec85e32216069c86581ef04461e149d09335011a1f7c8e081610bee46d48dc416182c23f642ed8fd30b0e06dc001808ea3830f6c06c81d90bc6432c0f782230f0a4e848dec037011d46e67eb8fc702fe14e44f051b58b5217dc10584630a1a05b2860c1f503e2430287dd0f90a7643ba18bc5a9062d40268da900902fa43ea18bc5fd062e118a752c429005e3a928dbc7150d33126c34c80f509e946d60c4817f1fb906ae05d80cf09e9069e2d48573035617f40d3846306f6082c0fb4ef5898a3bd2864c44321753f2686390c908863f228d9c207037d46be1058170a21746bc885837901e202ec05e83d907d9059e1168166844b03ec1124651806200bc328510ba35e03c41f7422583e205dc0ea803f22160892328c33f07f900163288004a35f00f48d5c31b106d469622c85e0a3472c6c4f2821d15d9080e4fd89f90b7a281a086c10d040546860268150a33b05c40b780bb00320aca8ccc5bd2332087410b89e0a33328d410a8ae693db27b46928a45042a2bd24f6c9ed1646084c54549ed843a085c4f65157898612dc2f6502980c601941af4fa382ae0a927c5c65f05a13ace33985c10e3110c61e6843096430c1434a4b1f82820d4a465c38d04ce3ccc1a648098aa62022097d097006604bc1a748c78e12169c3cf486989b2103c3b1c6910ec6187a1e4cae907922c841f4c31b1f450f264348b1b15d20f2432f8b1f0ce2232c46383e906f249ec7348abf078e0f148d043e98cbe0fa458f4e29909e0f4a434c3c90cbe21a457449478cd6272c7dd84790d2121a658f82811642437458e43e98db60f4c426927706360fa48148b1c896b12d41008f8a8eff19ec434464189b23b7a1e4cae907922154426867b0e6a49dc3bf828107262c6c3718e291632181c4a38641163e19c441a91570d2519061408b1b06523acc34e82730cce190421b8b0a928f0f244278e2916320a0458d881f048a251a714c39325921af413184728eff2b547148b1915d22c843bf927b23321a2c8d18b1ea333099c8cc477f9c522c6457483bf157e46743bf51a38cd62c728cec26706e5455e1d991569c532ba47148b1f0792215418d919d16394686426927710aa1cd43488ebf22e61a4a8cec66b0cf9466e10083c522e51dfe3bf8aa69c530ca459086db0792213493b869d0cce1c6c1d9832907d20de455f8dcf15a91a2e1948f290d461a741d184c90d1638a417f82a705520e4401e519987522a9a1e4c31b1f460f4c59043a185020e4c96682f5054d0dce1b987c2846f0e8411b83c9287545ce07484b525e519f6304862d0cfa45cc31050dd8cd643741f683051dc1465e19183ec930b261432950d580ba4352416c54d105a4b1a8cac63723e9146640f83cd0c4a0d1428c47338dce1ccc961415f8b46057a8c9c17d2211461e37287332815415607d85070a8109e613c863c9c9744647259054908f16c442343cb87520f2a29fc4ff0a7d45fe21f9234a2f319c4903481b8abe206a8bbc3610df145d60bc817720450cb61968598a2e73d9412282b105a1459632f83230d39457605382d6905b20b44275157860a0fa28aac66300860dc28a6c23f05790dde1bb834ea19f05dc86747db814a1f6a7b5c5b11ed521b6332886c905319844144685875a1a120dec5a703793ade3318eb687071bc41c1914ca19f07c48674321863e097c157431386420c4c069515197f20ea45a6514f8e6e0cd28a6c577063145262b981c0a28f2b141d78c0ea2872d341d88ac4a283085c2f74e7f9cfe1a6a6c0c5630ad2360289dc5b9258544ce05e80bf0d0d44b606680cf0d0d426e005909aa10f196c84380a504c62702895c00b006544a6042808b0955449e2589080a1eb0e6490147ed810e1fb2843c65b0da6098c18f8e37210e11ca872c61508360ef2855c18302ee3f92843c6c320624392504c3b71411301e32d86d3180e)) (q (ReplayFast.packedGroup 6 0x740a54b05960a04740918aae960b2c1408d8ba09f132cd408d8be29ee73ca45e44ea59ee6326a4e6c9cd1779149632f85248ec7181c3b1416182c23a927c2c41b084614a483f4f818cd21a4202bc42900ae07aa7b9c3a9174d3da620284570fb50d761df833302ba156c1ae405f8d66017a794c3a9197d3c5610685de84d709ac0a483508e5b19943964e378cc6098c71b4a1782ea053c4d94a099412285c1dd83bf14310dd60ea837499a313d466892949deb1fcc1f34cd189ea16ac27c427b86b209ea4ccc5a906c50ff61fe8998801b003413d4c77813207aa4bbcc77074e25da62cc65f063e1e2a0aac15519a20ed462c4ed598a634b41da8cc89d873b0c60583bf18d93b0e1dd83b717e93afe0aa83bb076e2fda50bca0920ba2912059c0b3055d28265048a169d4b458c809818121f93a7e8208fcc9d3b30241df8c6a9d2706040c38189216d3a2e06f93ba9cdb240453241bb8b4e06ea110c22114320eb44f84e599dae412a726ca25075227f260dcfb31f1a18dc78a4b0380ae1b4c36a8c1a9557178c2bc45d19d263e1473685d100f116464f28b0302462aaa0e1c2070b22070a504ca09141524064808e8b156538961db83bb17e538861df888a9b4713fc1f94d0f9862325c1da8cfe994b329461f83b51a1d35ee3788f728fdf1fbc0104b23888610ec8354a7f803600c4215492d828e24b252bc405077924b62d88efe8f1f136c2f8451789fe153428b402b8cc200aa0b3c085011224b20a6c2671e5104ce04280870f1d00ae2d7841d2251007e0748166802f368c00f80850056009c00b8029029a05442d3813288bb0314060808b010e11724e3c31f0d3926be332928692ff0e3448246438d821b2c3214879a2b605f488748338fb21a8a047cec3011d093e360824e906302dc00b82b28187030c06083d49047149c215480b8bee4a4a210c66108411fd6018802f067d188e27e86ab0c46088a1dec66107791fa60ab82d68fcf097c83a40438b5e107402188288fc71b7c3e447cb805e143c3f491b307e11f264118e0a895312b4254840508ae20c23e1c13b03f11ebe331883284df198c211826e81db03b4053478b84be0b423c4c4151c151c7671a871d1f411e1ea2282768f0b115c7dd475193de283409289d68e3b110c7c643c9903e189203cc3c900f21c7409185630da229c238ec5630e390f2603c86d10daa40446bd40d787922c8a03cc0d700f21d4436a86d308560fe47a9817505460a6c0cb8f8d1f323d047718f151d42020c25c82dd0fe91d467bc843d1f19035e71a80d708963de2226c2dd03f5035e3a8844d0daa1b4c212849d08ee10140ba844501ae3b54726873f274217ca226c5470e221b4436a86031b09035e36986d500ea113422280d71f023db4726849d08491d4601c8e348e9b12743f3472f875242fa38ec6d10dae15945024699960e048c558464b93f227840928a568ba314e429b8f888b9b3da453f8a8a8b3f183433489c68b2b0c1433e45218daa1f2a193c32707dd139649c891e89670ea4511449384c6198c239447b8b5e10741b54435881a1f8a1f0c0e101ca03a480e437587c20b7c3c443678daa1c2474f43658b723afa1a5c6e51f2a1c7218bc4ff0dca502c2de85491f290bbe85883f900210b6e706856310450b1e02d836a85234aa427f92b6851b19ac32a42278f2e4f142ce87ad0521089633083a2844716c41b1420986ea1f0a0e8c6710dc64ac20dbc4eb0f91069e38881e482ab34cc63783bf181904a617d82bc81fb0de414682a681ef16bc1b740b18d5e150a057c5710e01023e84490d3039a431a01bd0d721160734865402383aa07448a24005a2ee1a52001c3db0b52178c36a808d2216076407b85270bfa008c0018e9d02c205540f387150412001407e803707ca02bc0944037a21603dc2938023000616a474e86d50bfa180c26391b707d9001678181610c0617f426380d907b6178c1f282930252197c163808f044602c40f88191000a00dc31c40059fc63fbc0028ff883230c04343408f858e04a406c87852742064404782db05ba00dc81541918f161cbc09480d90611055688580f70a4e008c00181611d3a16a40ec83db0bc61b5438a866502aa064407e41938446058e2cf87ae82ab0364020808f0e9a167c11181ed03de055480441619cb206240be9116825304a40c4817d221904a60948fe481fb03f40c49192815f036405787890e9a02c42cf8222825305fc82240fda04e05fc7f04003804603dc0ec80d9221602341ed85e3044e1e1c3c29361274203f409481610006058c999801082c70584048c6d50901000e2d485270c0603d436a85fd098e0ca427a84770122000c38a82ef28960a0c15f853902c5058609480fd02c203da0c8c05b0696189c75241618b52149c2fe86d50c06131c38591b707da08342908153234904a62d480f70a4e17f409a808d03ce1b5430184c7040e4b6c8db90e907da0fbc24d865f09ea02f410393ae81fb16a407b85270c0603e62448ef4804716a407b85270bfa442c011820b020e064a011c5a90a4e180c01185a90a4e180c2fe84c70daa1c5434c83ee80471c242ed8011086a0c0c01183ee81ef442c2d481a702c203e40c280f70c0617f48da8ff281ef058407c80d92216076401f85130bc60f6c11281b7034e01f436a80fd0bee03dc08691af0322) (q (ReplayFast.packedGroup 6 0x2f84372800f178616f414e835502ba17ac27e845f100e44fa2f5cbad02ba003c5e18be10b7a0d2c1df8b64862705747ec420f8daa16bc94a412782ba1e42073d4150bd5011e8cb8683175a003c5e180e7176e011c2de8be0808f003c32f88c717be40045cf81c9175a0f6c0238bc281cf2eb4189800f178616dc07385ed09a23f92073cbad001e2f0c1d9881124ee502c5f0404789fe1b7c2af86fb1036213c4268857079a1fdc39385172552150482a85ed008e07c40bb812701ce1d541074313801e15445e1429d975a1a6c500829d17ba22940078bc30aaa0c4c5f0429d975a003c5e1869b053a1ef45ef429d801e2f0c26f8a0117c20a742ef84cf098e490c5ea828116f608748c2429d801e2f0c26f868d0176082c1069293230a1e8c14e8b4c8f47003c5e1821d108a2dea3c8c3bf0666461a34dc69b17ba003c5d685d717862f842a887bd17be1d5c5bd879110d61c9c4689141173e2ab42848f6a8f232f84007900717851d5e0078bc309be0e543ab886b1e7224145ea4757801e2f0c2a887908d37003c5d68bc317c21d5c3d18bdf0aa61a6a3d1c00f17864b246bd8701072a2d342a3857516f62e7c76288d110d51d5e0078bad17c22f0c35e8757173e15243d18bdf0dde2f5421b8291080a10447398bcc8f47003c5e185490bd6234442b47578d7e003c5f08bc30aa21d5c5568f6b16ca2f7c40483b3076e0efc5bd8f9116991d5e34d8bdf12d61e8a34dc00f178617ac02288570cce1c9c32f85ed09a21a6a189d1651fca199c2688ef0853b057489c400f975a2f843ee831317be0a742da800f1d0a0a0438080af169a2dec2a38577173e368c500400f801e1d5c5ee47dd86262f7c0078bdd0dde2f843abc0a917aa19c421b924a8e970ccc6e144758b5a11d2354c573108d0c4e1898be08bab199429045d38d521be21cec5ad0c050c4e14e85b511f623fc1e98861109e0ecc4018b65076e2dec1f6839d0ba60c4c2ea874a8ba70a742da85d30e972eb495e8bb68de304547bb430788761bc214ec853001e2f745f0829d0a8e1d2c5ef92c710aa1cd434a8305286e2dec1838a01175a0fbc1bc8b4d06ba2d923a5c8a5175a1d5c0078bdd17c21b9441d92770e961c6c1d98f628eaf003c5ee885317c21a443a5c67108ab0a045ea43f58eae1d2a1c1c6710dc62362183cbad07060fd45bd899b17c21b94429800f17ba23643388bd5060e2f7c2bb86ef162d0c1e0078bdd17c20e0c1fa8b7b1336214c37288d90ce22f5433a867302ea23e447e8dfb10c221542e4862f0e6a1a5418393891c6e4ef45e68557130615cc5cf87dd0822264422a4983930617f21facbe10dca260c42985fd0a8e15dc5ef86f710aa1cd41c8800f07ea2f721c1c853001e2f741c18bdf1bf6215439a943716f60dec1fa4dfb97c21b9470c4983930646ac5bd4b2f8ac63c8a4c1c5ad075e2ab2429c853171e13442d585fe90a7003c26c8bdc853b0a742fe482d8ab63ee2007cb65074e003c5bd44358ae2210a007c00f1e762f7a007c00f053b16b4341400f8d062f8414e85fd0a8e4b1c42a862f0cbe0a748438e07179a1cc42688b8f081e10d422a8b9f001e0242299c11d0a66145a3fec2571fdd1cc62d58852853b1cc42758b8f0ffa2e7c206829d17be2f844168bac8ffb1b5439884eb0cbe1ff42ea820d1e9e004424047fd8cbe1cc427483670bc11cc632f869b053a2f7c2da86670ffa180c2a387308ffb199c14e8bdf0b522e7c5d6854d17be16d4398c04517c10a7632f85b5175a0a742fb8571173e1ff434d8be10cce260c3f5888125562f34202873093071b944c147fd975a0a742b88b9f09fe17dc2a385b517aa1ba421b92cb0ff21ff41e6867b165e3ac44408bcc965f2f542fb865f0cce1bc47158bcc8de3181c31d429d85ee2eb432f8dfb179a2cbc3838e2b09d21bc414e869c8de31c0437882f717aa10dc8578e5b108628045bd855913364842715ceb1099e39fa6fdcbad1bf62e3c6fec5ab09d6180a6fdc2f717aa10dc303865f1c0a20943828335173e16a46fcc6d11f1e1c526f9c663063638aa6f8cdf11be619dc6fc4df18cd619c46f84df79bee37f43348dfa90f321e48244227a2d244740be905881b708ac06d8041044d35f66be856714e51dfe30389730efe0e1a4bdc66b12f6382a46cc8d90d211d8e33887629ae3155c80c4a599e923d2c52c85591ae140762d7836a973b149c5ce482380b6208a809c15d06bd054602d8527254e0542808c34d0d820c62805c3330e81401e5d68b7b16ca0edca05500580164014803820d06020f641bc8326a0132f8c1d48cd8a00f0c0410683d4a00b08343d2808703ce34642d393ec9933046c0918ae4837f06fc0e2820707e12e7602d8c99085510860168031084e108421545918b222e7408e812513fd2e7652e811b17393d963358f64887312fc29d8438a003197c1b34fff918a09b41cf4f8584da41fa60cc26d0e263e1460c83509ffb27b48b14ff9a0de30127f8cda11bc13eb60cf85f49d2b0e2c83a45f98dca3a0c7d685f910d605dc74a4fef918a0e7a708c4db0d21188640f87b31c2218824e0c5af1d95098632f826113813f9632f83230d453f8e84b83509fc3105430f4fdd883e02b27ecc6fd03161dd442b4fd1822a26c2104c25f04113f3633282d69f9316a43014f95875e0e9c569414b805e) (ReplayFast.packedGroup 6 0x7e00f8690a04f0e4423a47e187221f825d6c65d1759409649681c2a03f051c49681c30381406605285b303cd401e32e81589fff05748c34fef828220fa02bc057014a40e270dc66b0b2921762d58e1a88eb346423a885c9d873b0c43041e98b6607a27f1d12120be05f48b64dfb828237ea715c3631d0614342858e2a80af16c4231836f0a16015a108c2e104221a6e10d92f28ca31a6c2ec44298ca210a2422c59710893f560b581e49f9b055c3ef42cb82ae0b2c1544205840a3e2470384a11ab1354e10281e481d716c4354813b0ae617f407581e48017002c6a94033801600ca0e1c00b038504c600581308f23002c3c84475801611d2023c00b008d3e160058f849833002c60c4fc780163f8a7dcc00b1ffd108600584208203002c080432b80160caa7dac00b26950ff600583fc9f63002c86a48c580162312097c00b025d3e5e00590789f23002c84b4f8f801640d23f0c00b0fc11e9600587a481a7002c0694f8b801649aa7c4c1ab1c0d3e0e15883051ba91e1633387849eef04e40fc4f6b8d563f8246ac6650f3d139620a84e50d4a1a9c46a861e923f3a5c48f4f4f880a26fc2f8458f8ace21ba0f4c0a50fb607a422b858e9e97091474a4f498cca029416a45958e6a165434949c78cbe271a1c2c31b070a0fba437ce9710dd1ff600587fc9e73197494b4f23882e4072778c00b02864262081c1030ded3b563068fb08627156c18945cb8b96370a761c5b510b93a0e74183509093051c42486cd0445056e0ad820119553a3674683509d7310fc8be4e918a9e4aa2746c6cd03812cae2d18b2a9d1702bc2b886bf03813a0e36683629cff198c2904e7384be2122736c55b04260c4a72dc6dd0cd2174a288c5112245039e2a980e69c8f02947e6491d8fe2181c48e47378e6e145a720c14704461b341a746298c0e10dc30f8629070d26ae32f89aa9c7b14448904e2b80163e0a6fdc3911a2137de0b2907d22fe4902591cbdd244905960b28b2320e537c626b84df19090416330841d0b5e0412336c66d09aa1a426f7c5b106dd377e334847988f21a426ecc11d0a2d368e8fa91ff0886415a6c8d44705a12e2e5cd840d171535ee36a8d851f51358691c924708764952486c6df1219354e93583628a23144429d8537242114469098539243900ce38486cf0a2200ca287c5ad03c900ce28780328b3f1b742cf4a859c7a0eb45424ab187560ea455847ad8ade155c53740d59bb636cc2de8dec811f10dc047400d86b2035416f800d0f5931862a69024987f35142088d6094c702ec06784f886d30da45318ae0987b3ae46ee447988f2194a617d26f24f226da40cd2d110323c2a5f0d2c90afd28569049195234d283e58289e9024a280a506ca0d17c228542a68a0e97c3153c2b38c3c941b2834612855b185d2f7e07a84f897bb37c46fb41c38d9a142c2868f831091054e07581530386118a5eac5350a6e447a265c20709964b6c0179492979b02943328dd6971f181c7024b5988f61b2441441cb89b61a52011c023213e072c84a4b0984c60c7c6f7862b0e9a0b5a564c17f1f8d24064808e6d1612046c5d2436986d2298e5648af5077e2ada4f5c9eb171e27c24f5c11b023a2d6234cc9eb0d32047408d8ba293d7298c4f5812514092f0e1dd83b716752eee8798b6a952f3e2454b4ac9876e0ed45644bb7a1ae45d48834af1842a2bc25d6c4eb0d452e7e10e821315a92e3e5c78acf024627625c7c125023628725bdcd2b074e3312571d447059d2a161d88ae28eaf1d5c68f8b1d04262a1259aca871482085c4f447939bbe1e4c59a4b659d863b525a6cc6d075e2b5a3ccc6c10d721b1c366914c8c8b1e641d483b115b908fe36586c10d8e1b3411f9447025219120dfc1bf08b12ab62de8eba94030efca05499b97520ea464e499193222d6c1d58aa293230ec41d48ad0931f0ea4650498387522eea486c6e10db630fa47fc6d51c8d23f67d286ed18c123ee6d08dd8827f137c26c8d52826304c409f803291a3152c468427b85d209ea47cc6e51d051f2e23587ca914b07c4745468b8cb61a2a237c02d08dd1eee25c87ba9117067c3bd48638b5e3e5a3f3c38b0fcd06de32e81b690bf0c8c7c541b18dea06c2429c65f219921162d1885e90771aec361864901511d36077874c9037197c86243158cbe0c52236ce9108d9204636f8e808fc315cc3f0446f803211ba404c6e51f6905ee0bd901e83631b6c0d847dd9ae23f52059c0b3055907f60ce85f4801b4d849e2800d03f91e8e74691ee8f23051409a81008eaf1d5c10a821d15dd1d5e6c88a3e89cb10542af84e489f70f8c27d47558e123902395c4ff10c51a6e18284d10d29003e00788a48d031a0493145eb8b7a222a22ac65f0a410a761da874a808f198420e90e51ce61b2430b8223121a263a007c00f17862eb402385530aaa2f7c3aa8a00808f011c5ee8be1053a2f7c0078bc3175a16f437287bc853b2f845d6804717ba003c5e185bd053a2e3c26d85ed102249dc79c8454853b1d545008bad0d362edc281829d06fa17ac5a6429d975a1d54500869b176e140c0078bc317c21b942de804717ba0a7437783190af6137c395888b08ae0ecc008820e853b2eb40078bc317c21b942de829d008e2f745ea80a922f11d565d68be1001e2f0c2de80470eae2f7234dc69b259a2d3234dc5a5175a)))) (q (q (ReplayFast.packedGroup 6 0x18608586f7109a1fdc427882f103e14c401a8e0b1a9620843048405009228d45288a5f14322ba479b80611de22562574cbe907562ada50cc9db07562862030c6f710ae1dd4426884f02ba0c4c0c6821500c23f745654a5f95d20eac6354a5183fe319a51ac3af074e2b5455a8ad113b23cdc5cf8f951de20c4a506c92d1f1d0cb627f832d1ee10d762b78a34850f1984239401f84be35dc00f410b8dbe1b8477c83a717dd040664883a719f100d65368c7107562bba00fc2091c6e007c0808287006a042a080cc610202403a143c90d0dee213493b8287141a1bdc427881f0f9237fc7e18c69074e337a143c90d0dee21343db884f079a0d741438dff066a36c2143cd9514be30aa00fc01f0412243412f8e37203639cc80f892d1092059c2a384050df2213493b8287139628365bd8b65169a0e246644287921a0a1c7ad835d9ada29446a88c8306ba307a143ccd3074e34d200fc209121a38dc2988afb003e0b6c10c41018dea29945068f191fcd007e12f8d77003e04041434afb94da28fc69c8c711a120d74607401f803e15bc2ab81ff143d29b61d783a715b507662b7855714d9007e93685a91c6e14c4104890d04be007c1a88e83080a1f247ad8afa803f082448686f7109e207c71b8115003e076257dcafb19d53d6e37b88550e6a242c3338642803f49b471b853104123f0c57d8cef003e300257dc3af074e2b320ecc90d0dee21343db884f0eb6207c0ec926c8d5b197c04841d98d5a07648a346ad964e0ebc69441d98d5a28fc6758fc515de1364207848703b23f62356c3af15f6279c5998b111c0a0eec3568dc285170a2c18882a4863b199404e831c946f4854831843f241d042e332825f1a2220ac19d83f50216028c1acc2d706b20b521facf491c8e0d6618882bc850f199441586c70fa5059e3668349146d025e23b81c9014a42cc02083f5012d016e02d842c806b19940b39045006909ee1e98e1b10a900d61048e370dea097c1a087dd0afe467c8df822b006a48e4143804906a2092c0d7878d227a4ce413d83d1243d00d637a87dd0afe097c1048e37080a24341ac8035003200bc0da8fc6880f10442078a46850f012436b8341067a08fc1a4816f238e43dc89e8081045a03ec031824b0f1a14bc20384091eb50406822866502ce16bc12f8d770dea37d436b82871d0605240808f5d206e40727aec5811eba191a822c25f288e0a5c0b44f5da2661f66159807b082f1f646fb42878cca059c12f8df5041238dc2028417083e44ac7e382870a4e0d660b7890d006a15bc2ab8a6b139629b201ac3d1227a46fc90f835916ca1f2401a4d778cbe0c7c3f48d909a1f1b5c1358f5c9a0315fc9014c698822103c63c4a358aae28d2617cd0f208e0eec1d38bec8a0f141c02481fa94bf30bc52f4a3790c635da4acc6e11a0231a451b89591fbb0ccc8058f358a0e07ea6bbc33b026e3f747c8401f8dc21bdc42a8735109e20bc7bd860910ea19ac7db828d077e007a617cc911aee1d2e1df874a816305740588dc2969b2d9482241e9880a07a2298c53116991e5e682851719e9183e1d78b128a630e9c85d45058cd623e20fdc7b702ba370c1af822b05d207ec3cb85310c1e14142cc4bdb8cd630ba138c00f16f23cd45ed425d828e2124111827104b91dae3b5800ea0ab05bc0d7850d0381074e0e9848498c331846bc856714dd272602589c89de304545954e3f968e157c5a04de78cd6379a4d0c9a1076238fa594cb291a15363e2648686987b363c61e4c6f87520eb46374ebf87520eb46364261813e098273ed0551cf936466c882a89b4f006c129915c82ab3afc0aa4a839b4e05745414b5b96e20e9c5ad4d7f8ac635fa58dc3b117b509565e083b11635050e0a1826504aa3bc20a1c34d06a6050c7c84ef19de23e441a7432b817a02ec05f83d906550bd632f8c5904be0c7c17a82d705520a9c1c5815680ab01541684b098cbe2c2286ad47309e5097612e8f8aa1a7184c85f4e9584ce3a5220dc41b067604da5fdcb4f07522fea4d5c9ab18b24e6400841a181de1d34053836303424072866c39902ae0aba864d4471c11177e10385dea18f44b41ec50c58d8e02e2861c40d1ac943063a78c0a8833106c7cb43bd88320ef285fc41d077942f6286826886ef1aa475e426984d2095c8954339867205041bb44f7817a034427b505389ae35f27c2c1371f092c062b18b00842f468c10982171505015602a82d29d8f0ecc1f28ec725b913b682990df0306458a273c6a309da139c0695091863e02e432f87090d463a3c8485035a0ba40d285dc3ab15d542de1d78b0c99930e9c66450af875a2eaa6dfc5a10e2930f661e8dbe837f14242d181bf02121162798c0bb1e6142ae1d78ad09f3710149544d7f9f3635fa09bc149026d427e2d7850b1f1604c420f836ea133177c1038458858f0b1c2314d7d8db616e49574a659afa15342ad8a64a12f0ebc551509586f224da845c3a918cd3a9e2e28ea68de70404379508987522b7283fc3a9145531ce639907d875a0e9c5b3502b875232ea639cc7307522df2594c3ad175d04de09b912a95af0ebc5944aa9a0562aa41d48ad6a0f30ea4664505fa0aa2baa82ec3ad074e2d8281ad03518d941661228e469cfb39f45755055875e0ec45bb50459a520e24696503587522dda815c3ab07622d82592c3af1649) (ReplayFast.packedGroup 6 0x2de407f8b7c882f1e1434f436d958e2af407f8ac28293004c37a81490cbe0c7c1b6826305ae0bd4866436d80263c3437b884f103e1bd4236839908de16048b18757082e1e843048e0b080a0db41d887b5156d0db675484fd06da06bc1d883ad222e2b9c0ae89da88df11b40a4831f0cbe004c78686f7109e207c27291430ec22d245a58b430c123f0c408846f167d139637a814908da0e640098f0d0dee21343db873b09ca09147bd8ebf16c22ea45bb829d13f9139618f865f05ae02440ab809488df13ac731446d8292004c17a42178cbe097c18f82d70b5202441e8801113564e720a4c6f5042e0e640a480131e1a1cec4b082630dee215433d89a104d718342cf86691cb60ac431e8305059e09cc7d142178292098c10b41179bea045c1cf86cb04d5085e6e9866321ca3adc1d184231f0905260098f0d0dee215433d8149042e11b459383b1001d085e37a801302920e64786873b042e26845948307886e47d210bc6f7109e207c70588550e6a19ec18389a08293004c37a8f0d0dee215439a867b109e207c12f82170c1611bc2c091890eae382c7e1840509ca0c7407b81490a5d182e6288c4d189e03fc61a446f8b52097c78686f710aa1cd433d884f103e0c4c7058fc3080a3a0c0a484e5063a11bc297c2b3224d1396610830718390c4e62a8c5b1872181c76c8c5c842f097c6fa816f00261bd478686f710aa1cd433d884f103e0c4c2c09189227a1d5c10b84178fc6383c3e78d1a842f382c10b8417060e34845788a40882f28f457682151505085e10b8307166a08740ae8da88627097c6fa816f00263c3437b884f103e16a420b8313240644f427286091c1610141b584fd0e820d5c893829b237d13966fa816f227a3f14210815d152610dc92344179e1a1bdc42a867b082e11b623684d59a4e34ac07f8d0488db3c3437b88550cf642dc56b80ff1649105e69483a719850c4e2d4825f1bea05bc0098f0d0dee215433d884f103e11b47058fc3080a3a0c08a846f0626338467680ff19d10c4e37b884f103e3f0c18984170c1d11be2d4825f1d06052436a831d0cca1f6220bcafd1cda294a189c6f7109e207c70584051f86215c3ba88550e6a19ec5ed83071b722a5436a815d06263a8c0c6821300de2be43328416860f19a41838f8088db37d40b78a6d1a1234bc7e28437226d10861d38ca087c715cc81343df8abe13921dec6df11f908fe35c823e845f00a4117435f941a0976496825c85cb13ac79c42498b4a1f2a123c02f08dd01a63868068847318541de42378a16218a06dc2dd01b508be00d842083f70b9411b412ba92611b2023c02b008d047e6e98c18822f374c7dc40ff8dd23b52033c6091c16352c7e182db080a09140398b8280c306bc7ea40138daa004c03086f503f60e6490185811eaa02e2009ce37002607ec37e80610c66019c81a8093875a3be4427882f103e21343048e0b1a963f0c4108249080a09141a180730e8230045188ce1129a3cd2033c6fd0d6e024c033903481271adc37e88570eea21343fb87b701262f3c5a489fd17522ddc0ae831307be06341f180b1088608e2049c6fd109e20bc40f86091c16352c7e18405048a24e4039cf491f7e1f6a033c115109a1fdc427882f103e144c0e486091c16352c4108409080a012411184fd0b3208bc07f812b0ebe14bc03180670a86238a009ce3703f6003c37e884d0f6e213c40f80610dea0e6431983ad1df234d47e28d29147e303c4b38409065e0d7c0398115068a047c3118233002501ce1978cab05d209cc37e88570eea215439a884f0f660d1c7ec818d048a091c0f9806f00e61df415284d51641004e37e884d0f6e3be47e28a3f181e259c4b28cab06be045c00982e901251026204860b0c3d01860fd806111771bd41cc8d008fc72bac4f1821d16311ed655f821d13ad1e863d08a9d13e608545ba47a1875e1e845534507953a2abc5ed8ab280c307ec37a83990c6638dc39d850700c21bf4427881f10aa38dc3da865f1eaa0242283c6fd109e207c42683ad07623be457388bb117a2bac55b89db0fc618246a5832f0a0e3aa23dac8731cfa3f0c54286651c361ed249ccb9116da2cfc5ed8b9483ff2c042af855315fd07ee1c28121803e04841c5825f0fce2c7c0e1c5630431063e0ff90ab14a1048600f838b1c6e097c3f38b1f006a0864298811985b61a9c756410b94320ebc1d389d8820304cc0a381c31f39007e00f8f010412042c12f8e37003e18cc37a86f7109e21341e687f712b215f451a818f0202346c6828a3b181625744ad87971a5233d4636815d1e6e045409081190666344c0fd85a71faa4422080c18f003e18cc71b820912b2042c37b884f105e207c42689390202382c6a588210c120cb40248c65180628cc4a88fdc8203042c37b884f1bfe040249cc20902161bdc4278dff19e1063e51a8633003e38dc104895902161bdc42b8727109a1fdc42783cd074e063c65a8c8f144a2fd464e92a909fe08740ae8543087617c20c7c3a702161bdc42b87270eea2134427881f137e24e4705832d191a28745f6821d02ba17c4224818e865b18241964939874e32e40808a2909ca24e410e8f4f190526fe1d3881f1942287c6458c9b1c16087474b84050be226fc63d4a358c66007c71b820912b2042c37b884f0a6237fc10c49598dea01840a3858100ad)) (q (ReplayFast.packedGroup 6 0x97637086f710ae1c9c42a8735109e1d6c0e4817504ba253c670894d19da120e33684df0f7a1a4434a85f10b7e12d212ec5b102761b8437a84d703d602342438483080a116c1bb825d16562dcc27e8d171d52193c08144b58cde4c92237c6e10dee213c40f85b102761bd43048f7b13963f0c122840506ee212459584fd0a163aa45e68b6c88db11b4601435d875e2af2009c35d08de12d400983af09d90d761ae80128a67155c52444ed8aae2782272c3af1ca512d637a80130a8e12d408087dc89ab27dc2af89fa896b0884237c56f002503fe19780fe884317c495781f526410db64648c9914650c960a2813511890c4e306900a853b197c05e83250f320b4213cc6511c8d099e0b688c1167909363358fb710ea3bcc25a8690838f283c5828a6082d3136424341498ed626dc5f240ff86662d5204bc7210021024e7e18cde803f137c6ad40138026024c23780ff1856284c61c8533158a007c1338096803f11bc07f80931872004c6158a130a662b1493a884f003e31547868c4f1d2e307c12f8e47060a0c7c62d85d30ce2317207fc09301fe108468440ff8026024c37a857f04f228fc1d38a28812705a4237801f1e1a1bdc42a867b109e20bc1e680930026198c17a814901fe30ec0e38c3681ff099c07f8a111bb2025c1b640ff8c1a204407f867718bd071e72d8f0b060a0ac43c5416988de007c78686f710aa19ec049801305ea3c3430582db029330946148f111859005627f86e10029024e049866308de099c0b486e1251611cc20286cb1fa222aa04bcdd30cc611cc365824c812711bc00f84d502d2024c93788550cf61b8400986f50afe0b6c0e39203068249bc42a825f012e0524189815d0539071e21281c7218648e204bd19f1c8e025c14b822b237d071e2129239081a30fc07f8d4c82d349bc42a8735109e20bc40f80130dea15fc237801f09aa05a413c81c689ab11bc00f82f488df004c45d446d875e2aea1cccf7b0c121f241afc245080a01ca1abc3ad16810bc6178828e862719941d78b13161e2c34334859482d335e46ba860d0b3e396c158830504be05a43c58d410cc6377c7058d72829349bc42786e1075e27a44f289e30b3e396c7bd8e9705620c141228148838f2974530860d0b3e396c158830504be05a43c58a470cc6377c7058a5a81273be400986f50dee213c40f83cd0afe024c6018a0b180a37647068ab71816071c6028ef90dee215433d8c0d01fe421c608409380261bd42bf8093038f048487a409380261bd477c86f7109e15fc42a87350cf6207c0e38cf11a0e383468283130682099c17a8d0b0126467a189c6f521e9071e0098ef90dee21343fb88550cf60c4c5198a3d09fe00563068015086e18fc1ab81c68627004c37a857f04f3057414e8278860f33dc07f8cfa853b44f40da919d21ee42040c1918884f309e48ce882c849b3d1c84d40938126167c72d8f81045a03a41848ee7049909e641681af09d909ae36b9030839f0ebc1d38ab482db0eb41d78a9882cf278c1d889fc829305a44ee40938c1a19e413c401381261bd40a483990026059c1838c0482cf024c00986f502920e641d683071685004e049814900262d2c1d68c0c829305242d880131e1a1bdc42a867b109e207c36a86f5204a051c058822308c610142c08fcd02ce05b470584e50c1505b642a867b109e207c61c8c4f086e0c4c5c782bf0352307a0b3cc4d1c163152058c26706bd024e0a485b100263c3437b884f103e213436a86f502ce02c414e839902da197c18f90870126183413584371d02073c33b8a4484d734146a58fc3048a391c67040939e1a1bdc5bc80931a4d05b637a80131e1a1bdc0a4816701620a741cc884d0fee215433d846d065e11bc00a84fd04d603fc21b85031482345c0ae85450b6a06ec0de816d222509ae685852f04d511be0098f0d0dee215433d814902ce02c437a829d18de11b214ec5b110aa19ec427881f125a051c12f84e51c560d7c2028e0b09a902c678686f7109a1fdc3db8a3f1f8a342469784370162150c2a286ab1d021c5c69c4167829216c40098f0d0dee21343fb87b710aa1cd433d884f103e1b5437a846f02ce0e6414e865f063e421c30a860d075a188c21b88110cee281c0e7c7f70f6e1bd40ae85430162140c0e790310c1d188e5d4862320b2352a311cba91f862e1230ac3ad1845183e2c0806110590a7614e86f500263c3437b884f103e215433d8735109a1edc3fb814908de059c1cc8615165214bc3074615875a183442a867b01fe1dac408460f84d62ca2297c59f1f06396a135c60d0dee215439a867b0cd23e04135863b02060914131843b139e353214ec6f500263c3437b884f103e215433d8735109a1edc3fb814908de059c14e83ad13fd0a7629780130dea3c3437b884f103e215433d8735109a1edc3fb814908de059c14e83ad16c514be37a80131e1a1bdc427881f10aa19ec39a884d0f6e1fdc0a4846f215e059e4969025028e39cc12f84e5044634441af840502ce382c297860f01fe10dc6628a8f076a02c2307cdb31a9a19a4485452f951a36bc14e8cc088df052437a846f287213962d89025028e085c7c3446f8292004c78686f7287221343db88550c5e004c4969025028e39cc12f82231a220d7c202816708de00946b18db120ca37a2237cdb715260a74665446d96e2) (q (ReplayFast.packedGroup 6 0x1afc07b86d71d1a09641fe85571329011e2a386f5008e3614024c141083a03da023c6e1008e35fc3049285048a272c20286f9109e20bc03983af03fd011e2a386e10282047c07b401580260244021814900921f9c08b83a70242011c1d780148093010c0a486e101221be4427881f0026063c02481d7075e0e9c567854d15ee1e24586418f8292010c048801300920ebc27681fe829305240218049031e1b8413840e784da039a00ac6e10df221343fb88550cf62b4400a8ad8831f14c437086f9109a213c10c832d031d09c637c884f079a09b410c818f01cf039c95441d78282452436686c50d7e16a42b98d0f06dd05262a280428093004c3f3804384f2010c02480910026024c0a481d38ac60b9a0a4c377075e155c55140938ad2155c5d340478aae322a021c0490122010c13c8b09008d010e0488049008609e48438e370dc21be44269277029214bc138404380861b8404886f9109e0f34049827903a62a141d783351545074e1d78aa081270244024804304f2421c37086f9109e0f3449c809317b62ecc19a8ba481272ebc19a8ba080cf019c2978e3703ae2f02033cbc5175e2e8427f8c44808f0ebc283404381220124021801306ee1a12021c27900921b840488013008e010c27281d710e5010e033841d00561bd409d8ebd008608dc85e40678dc20e9c83e8b5f1be2074a023c279009202440338047075e1b8437c884d24ee2a9c5518ec51565019e024865b04f2024403383af0dc21be44278803154e2a8c54f836711722a92033d08700930244009809300ce0eb40248ba90a9a2e6a024c6e10df2213c417881f02ea18244e5928510421014024824505ce15347f08b8500e60b6a173c557172d019e0498091002605d403382790f8e1b8437c884f105e18243e48f7b1042012416dc6e10df2213c1e6884d075e1f1445882db1545019e033903485b713fc205851705ce1662033c0930dc2024437c884f075a20bc40f8066823f10144e5811e81ff04ec07f4279875a02420ebc4df03a713ec002411f8aae15a46d2409381261a1404840938122004c37086f9109e0e9c09d81f9103e0eb482e8fc316ad024604980910732047c00986e10df2213c72a838b068906de335890a81cf145c202811503ae0e7a048c0e71a0a074c67a86e10a9a1bdc42783cd0a2e045404884b50025039e37086f9109e20bc42a89cb03a6039c2108665036e0b6c13c8cfa836f10140db42799c3633fa0e9c09101ce024c0098573028216a4231836f1fde1b84202850b09fa050437c89cb109e257c5758d1303a6107c84f82591f8d074e401875b19ce116c0e9927c8123024404986e10df2213c40f905f0c120c1c13c8e0d16dd06de332831f036e13ac20b42798dc209e437c4307879a1b841838b710a2e2dba048c0e70026024c04844238c12187c776859881231b8437c884f103e16a42b9905f13963f0c2028a8506d619943628090868b0f34136891506a6101408a851b0431039e049818f01ce0e6404986e1023e09b493086f7109e0f341a289b10d9608647cd839e868b498437b884f079a045428b821883af1b2c4d8411f8026045e0a0811f1ba609b408b89b12206108c7c840e78dc249842c586f7109e207c0738d051c1a33c2073c0930b160e64370926109061bdc42783cd0b2a346c3cb81d7068a039a2cac6f7109a213c19682188b170e642a2c01309db050425ac38b1a21120e37c884d109e2b9c575832d15c90e6604987610c990d162de8d2c860f0cbc1d887411cbe1f1213cc84f103e09761a28d4a81ff16b40f5809f03f21aa42b98e131bdd024e12e80130dc21be4427809306ee0c1c72a908704f23a542d681eb210e0ddc72a808d0eb61b8433181f904c603fc6858ce1081a05a207fc3cd09fe4aa44cb860501fe1d0213cc6e10df2215439a884f079a1ecc08a81390a2e22ac5b88d0b080a10341a38ce1048a09e2183c3770dc21be442a867b19e2421c71b830686ef3464354813b0ae637bc2118eb71f15024e37086f9109e200c40f825d00260ddc049839903f2108672a84b487331b8437c884f105e0f3440f81150f2e145c3048e0b1a9610541af8ce08127004c12e86e10df2213c40f880306ee20bc67a8e550732024a1bbc5ad0d5204ec2b9883f09fa07ac0f28def035a10147058d1324fa162c67385b5093a180212ec25d1e2e1b8437b884f079a0ddc6798d03066a339428b811503f10dde1bb86e104ba3c5c37b88570e4e21343db88550e6a07240098175090613b484380a518661abc27f902912ae342c33684df08421a42276c01306ee3a5427644218d2a19bc2f880e5084113b6370825d1e2e1bdc009817510aa1cd442b872706ee120c276908b16e113b637086f7109a1fdc42a867b109e0f3419a80151c6e33a2241c1c919e2254c4a89087090633ea237ce9500250dde370825d1e2e11bc1bb86f7109e12d61e684b519ea341419a8ce6896b207c08c809288df1b8478b86f7109e33cc6818d1b09fe18248058c6a86ef3c5c37b884f105e0e640528cf51a0a13fc619425da4c2097219bc509066e057a12ec01302761b8412e837708de421c6728d21020619ac692446f8b62440c20e8b2b17990dde2378d1a84bb16c436a80130dea12d4843825d083a19847008376896b004c09d81f90dc21bdc42b872708de34146968aad19cd) (ReplayFast.packedGroup 6 0x392c487892f0482252a0dfc88f075621f2043cd15010a021c4d98a090e7221f209bc385002a20ac3608137037e0c6423741bf8af604de41586c704be1b34360834506420cec6888137082e0d7c79181bf06321b3479184f103fd06fe2cb81be882f3444415833b026e1b1c12f86cd0d820d1429381bd10561b1c12f86cd0d820d1419086cb082e0aba237c06b07a2476c8208ffc883703cc1a9435f8d961b3420d835e882f13c420b8bde868b1b5c1a9815701e202f418341ff805e05bc0ff858102c23c8c1a2445d8492169422e912a88db50fc6e544698cd2379a226cf0908bd108682b916702fa446a20bc4690805102e6d08ff111f616dc6de43538f2a0acc0268352860f453416742efa25e10ec89b42838e1a1c24385801105de0c1a13fc3ed05720b6c9ed41ef83de07c413f92f505050ff62c3907687334614221918286ef2edc0c18fd284db09b489343678892110c8e6435f86d61c4c1b8435da2f617ec8354205841a081217dd1751fed090e30d864704860bec6c743458bae0d142e69252868b0d1454384d9149909e67e782790e4a3fb21abd01d00563e2a1a2c4d709be294a0ffcf0103fd0cde82b8ecd1dad0cb627a84c90c8d0c568c4908102fa44f2183c4ad293d0c0697284f485cf05b453192e509f10b6e18090c6853b40f421d903e84f3112421f913084db12c47164267898e17f211dc66b11b106f63d181bd1d9241420ffc1ff0ad6154453841ff951215646d540db8456036c22641d78cc21f4a0e7c6cb080507063349392837b399421d904a82db03449d64141841a3c5406883d8824315bc2ab8a6a8233207c4178e0b094e3eea08bc509066e0fe422c40ff8dbe1b6c5d940a78dbe3ad201ace471baa1764396823b1f6206f46c64015806a00548a380138026029c7bb81c0814f00d400a8c1f014e31740098c3901fe0ddc0ff8c2a81ff00d400a8c39183e029c7678013189e075c07f8c2a81cf0ea400740a7806a005461c86df1892154c37b8857014e30ac4688c5c814f00d400a8c391892004c09d80a703f2307a053c6df0aa61bdc42b87271d7616f462e4067853a029c18a40358242045c01a8067002a11b4073835d0dbe09b2073cef90232039c6024121822e11bc0334117802a099c08b8035002a0b6c37c81f9109e04541e68120822f00d400a890d0df2213c1e68116824304841d68b430a2e2d02090cc030a2e301208bc117075a2d0c59f83351681045e6018c05066a300201ac067006a00540098377022d0466601854d1809019e0338119002a004c7bb81ce80cf00540338c0b074e2fd2033c11900ce0054009812102821b7c1ae8ef882831be44e5884f103e05b413c83af082a2ae2090c119002604843048f4b2509046600a80670232430413382db02810b9620a8b3e85b73be41d686b682db30043c48c028233430408c856306ae300a08cc6fd0232213c60b8149903e3f0a033c01309da004c00a803501fe099a01ac067006a0054009816d029204e40e7416d80ce00d400a80130a8a05b413c855f05b505b60b682db98120ebc3f38abe84f3300c1d787e7157505b637e884d109e05b413c82db075e2b0455e86df06590b6e6058ef9065a301213cc0a5188a1cac3538141186905b66018c27184a0ebc36f81411575019e17282e7006a005413c816d075a1adc033416d860e3012033c2db02da0eb48438066860f2cf460183b109fe311455b42e78026005401a82e5083a16bc08b813b0fb617648818b2b1ded0b9617280150ad209e2172c035002a1bf4427882f103e43043048e0b1a961014122807304cd00d600a81cf038211bc01a42db84f238fc2af83ad180509e660483ad168d070600a81c1167a0ea45f44117822e099a0e7c1cf15d104860908f0c806b09e400a803505b60ebc55f8ab915820f7c55d42db9812300460583df180500d62a2803484f3004c3f3803484e32fb45f98bf507be2faa01ac035002a07061d683a7167500d600a8c01181630246028ef90aa6103c3e44015802a070401a426d8a9a039e96a80e68383004c3f381c1002a50e212ccf6b0a3107a626d8e110f1e164c34a915705c207d499241c1802a1b840098d09038207e408a813b0df21cdc67c41c1802a34240e08d1f002633ac0f4837719f234e40ffc54d229e4b1a0f4c01519d634240e08d1f0dc2004c69480ff19f2075e2a6891e838300540e08d3512ce25940e486e1002605d42a986f710aa215c39a872703ae33ac052872b19f21f0c00941d78f1e136c2c98e1103ea1a542dd82e12649070600a80131a12070484380eb1a5233e480181c319d6029427582e503f237f439683f91045070e370891e8383005437080131a3e154c37b81c119d602943e1872b19f1070600a8d1f12ce25940e4801302ea34e437085530dee215c393884d24ee16f4a0588f91d5e17bc1e383c522ae1374990418f9b92008408a81e88113022404282d4829309b4332835102921b2c78e414984da374c1a88fc70d9621b20a0c6f9109e20bc40f811f8c12272c1af8d4a81ef197c0448085063e0b4a048ccfb19da2cbc68b40498752318a023c9d116e5010e33186d30ea90056009804302920054023854700921f9c0e14047802602440218149002a011c7bb83af074e08642a68ad0808f011c2a386e1028203dc20289cb0a8e070428686cd0d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x49dc42a873512ea35ac6ae8d450abe09320a3cd8102d2051c6a3429d99b632146579053197509be137841883a7074c72a42998516092c2d686d30cc60a5400984710e2a004416d829786361c8214ac043049509965dc8b9117420994007428ba10e092a13ac5b1073e0c948aa426b97422ee45b38bd70a020c4a132cf210de2372212fc6b716a61bdc1b08f1e849f0ec41d48ab4834b2d1c5a78b3f1696003c0d28b4481e303c416b424b8432198c43b8df31c6e0c6c4e44249863638dc33186d30902031423880a9012d04fe126800e82071a44081813f09be00846a142438ad21de20e9c3ad03a509063c387c0847f00cc21b81548433005c34b421798f24aa463d420999c63b9467041ff8ac600820e7c567123d06fe05d8f50829b22640f48a4680832fc45f58041029a2fe20d2c60d034906a665d8c85198a0f7c64941a58cd2116c26d898482b3322c4378c7a829b116c13a41478042355a0a1c5b3179904f682183670539005e104801682671fe42a1410b9966079a00fc4d9003d03b6275857881871a44033c4d1023101068348bf2802f005c020814d05e9005e00b838d070a019c02080c3070a0f4400b838b0dae097c18f865f05ae085c0768157043214c4085827d082215940d4842510664832076c6d704d61d54008827d1d1e0a8c35140c38082005c1c68385002a3a7c0998c590562511c06183a717fa331c66e86e710e2199c32380ec81870e1400b838d002a0e2c0618e9f182634fc63a813d1a4501168ab85c1008904f61998fff1a1904e60df8e251d3904de4728e9908923ae2099cd37074e3352047c08f031205fc7f4408fa02a060487f4041802e0e341c2808f002e010415082a30716055c09981431b3904ce00b838b00820a6c02682b32266191a020c017071a0e14099825f026e0d441e886c10d96004c74f86431e0e132402041378266005c1c5838d070a051c2bf87dd00260f4474f921e8267005c09b81330e9a097c09e8139028708fc1a84139802e04dc099874d027a097c1a48138827b097c16a8d9d09360a5c07a832c8273511c154824305860d62099c017071a04cc1c283d11d3e28da09bc133002e0e341c283d11d3e0102099c385002903061bb82fb1fb5023e054801507a2023a058ce150955023e74f8b2281170da4019808f02a9005e12f801701161b5c05890c5069902c64158f33016202a400b838500260f4406040b1870a25fc00b80131d3e02c41a7814710720f443ee857f243d02c604580170b5a02c409c907503ca201c0d28295049d02c6321801712fe44cc19e816f06a60e140098e9f07a221e4061408b802e0e1404581430fda004c2d985a7026602c44e989ad12f226ec79389868117022c4158c59047e0bd2058c707259202c42bd40eda0f63372045c08b002e00c4076412f827a244c4aa40ed84be0fd2058c6c11071022e1c283d1002e004c045813701da02c44658e951d3e2f7409740ed802e056407641378c8620aa076c0ed026e20aa0acc425028e344209bc6cd039d04be2c1806b244103b6045840101da25bc00b83ff006220ac12f87e70d8e1b041a2812e81db0fe407680168203429490d847d241d03b672084f10af203b2045c38507a2005c080808b0022401c09b897f015104de1c283d10116004400b81010b660564009912d1d3e04dc25280170202022c2d987ed0286079c01783fb03fe4b6209bc017026e20e409c86cd0d963bfc2018142826f005c720857d026d022e00b808b028600c4094810118b2005c045814308d600bc2668687225a0bfc120883b02b1090696c84971ab1040608092c90d8220aa0ffc5a71eea116426785de837f32fc69283b51895040600b87e7002e16040df8101210e1094136841b01d906fe2c084f1022244cc1a94033837e329200ec01d0062022c019949e837f3fe41df906f18cd04f66cb88971b2903b66b080ed246a110491640ed888e10f4920401790561b2c24980168083418c90d84432429009e83092130886486200bc82b0d824b24013882b0d8e217412f8017063e197c7214017804e344408a801704be2c7c1c283d1084a06fc00a816100822f74054923c808320ac19d86c10d8e1b34688825f027a05d436b83410c6603b4020918e81db390c07681ff060d03b638980bd01a20a2c292819f0c05010618880ed057a428c8e18041045a092c3c6859d26721cfc17187c123520a6482d41ff80960aba033c0151d3d009e4158067070a005c09e833b004e097c58f8d11022a0f440df80150af236142eb840b243906fe5b28e9f185e07fc208851b0fe21c1431688570dee1a9430f4067802e097c58f882b06760e141e8813d002a019c74f842509e209040b0c161037e3622120d20b1abe1e4c8b541ff9d3e158c617413d84ca04f2097c2af05e20aaa013c45d0492009c09741bf881a10446b34161881e10446a4413780d6476a00bc01706a603cc05f83851f7a055c14180bd01e21b5c415825f0d9a1b041834017870a0f4400b813704be344480881af02c21f748ed416182c2282209bc01710561b045f040c58e1236fa060ce9f17ba478200bc385002e030482a81610215030606080168187290c1d38a2c81830e142b88d11035e0f4400a8e9f10f2042a043d063242a111490f4017870a04dc05b80c306a6021c00b8d15018a03042ee81bf10f2) (ReplayFast.packedGroup 6 0x178437b82f5109e207c1148245059e077408b8279027a04dc1f0830903e2064a0eec1dd16561014705825e854f0c6c1f691ab054d032618180c903c90a9e07b83b3012e0a742da886114ca0c1c37e884f1bfe0ea464b429d82da381c7c4830084eb37fc5c142618afe0e7207bc0f7012e16c41948f7f2002197c22a908500224ffc1ec8d531fca17d403d4229903e352c12f40f7845203dc13a42298c3a109404b832307da178c1308f7f01ee072419582b31fca459403d822901723a847718f791c6a104c4c0427586560c8c32f84f284e709cc3234097802e025a0a4d2150c6e46b204bc697002e025c13a82fa812f005c14e83d310aa05243328e1b0c8a0a9c1e9884f103e0a746a582450292199441788550646217c33e82b10cce1ffc22b8e0d0622025c47f431187621dba153c29d07a621540a486651c360a9c8448aae854f1994191867d0cce459214ec0170d05093e33a856909be0f4c42692770db63acc42b872710aa18bc3de85f10b861c5c07287530eba32ac3c187d1114a10e42294149802e05220ffc41103fd0526188829d049e0ec40a482450d6e0a9a127c149048a0c9412786e1054d0c9654c86e102920914153c6f9109e207c20786248293005c0968696804b0f4c42a87350cf6181c0128edf08760e1a096c01306320a9c00b8149025a1de42b68321843205a2096c0170dfa1a0c4278609103e3814096829d87520a7218cc01715510a9e1c8831b055e0a9c0258ae286271824335886885f72acc1d58b6a85e30b84984421797922e941ef8b948387293c2068a5a829346ac0a483790636205c19382af0636012c15982cf003614aa07ec32901f905268d5801302923df418d86f9109a1edc0e183b113c62b04586832f0b95070e00b86b08293070c18983b10b52243437c884f109a207c10b890d0df2213493b88550e6a0bc4189814907b60bea0a4c3b11f822bf437c884f02922cc2189c01706231adc37c884f103e003c7e1812c838746ac00b801315520c4c1d483b1049e0c443bb81c315990c4e00b812d02d2163c3b74307940e2e942c78b94842f151c10b83071a950c463bb856704310c1e1a1842285f70ec41d482751c4e1d9c45a824c85eb0acc01e804d16550bc6194865f10a646ac0ab8d908253369c09442e3883a0d5a08bc5a3022d0b6e00d82da859b142c79142cb859a0b2a16dc0290ff90b563688d7a85831b942f542a5839227aa14cc1e703d6042486d4207840e2e4213ac3b104df0ea45704259875231fa048c3d3109e0244125c3a91919024640f809084330ec43c041ad8fe6356207fc1c9120e24241ed817509a603fc0d68bb30df220342a9885510ae2ef439a8727200207a45f2421793ce156c588420b87a6215439a8e1124f62d7c1df8b4684130d947338d7c839f2e640e789fa840f2f141ef8ba0836319ac23c416993aa0eac4f8412d953e0eac5ab410b910621fc50181e913f5040e5c785691d76135c2078fc30b7216f423f87cd089d02ae1ef891f0dc2312a048c41504b102362b48eba81131fd470e401380263974021c2190416004c843808d0b6202a43318e7f0086022404884710d861b1c00882750a4e09bc39093ff02160b0412540918b62198c73f804308e200449ff8d5307a9023610586f5011a08648438017012201ac0218c73040e25da048c20b011a08648438013002e198c02180910dfa213c42a8089079a1cd46398977020610141b882db0d921b0c3658617025a02aa081c6db020604bc338866b00423732055c0ab0f5e077c1ac40918dea33f2046c21905aa0234048820b002e05a44bb8017041606c437c885518e61cd41038041053206dca1c420783621be4426927710aa1cd4331820b002e385c7db866b060a0b441588819121608241528d4e82d3010c10c4091a20a1aa42b9850d0122134a046c20b002e074c0464091a5b206ac1038600811b198c1d18219002e082c16a80430cc616b4202842706b202340d886f9109e0f3440180910eb605a410b42db8cc60e7c30b88c5013e0d62132c5ad0f5d024604883ad04c90b56843821884cf099c3014217842e0ea4161c3a716d90a6614c902c854b32047538d548533155c14c429d87622b3214ccd0b1a0e190467042958aae15bc539421984160862145c37f24050a1636483250445082e18d820a84d715a46d6425f801e0ea466b424b850a3bf2124d4470549082e9838012834b0dec1f741478416057a020c56f0a65004e1258017028e01040099087049245445fd81a507522fac5f98bff1dd63c7a0d2c1a504bd09268438248834b15a45a34041828e092c00b82990516010c5fd8e37034a0ea40208bf684bf2cfc12f8b4683c70ac42cf41478496005c37082990cc6004c14a8147210e1be4427875b1c6e37cc43b81e30562023413a840504d60a742cf8169171a0ea4640429d801e05a41d48c8284d71b8437c884d24ee09ac14e83a917ca23746e7429d999a32bc65d8cdb0cee0d92135c00f0752334a0a3c2950496004c1ed866305321b8400b8e371be61a2c43b82b1011a1be4427882f04d6051c1cf8605053a167c14686590586116c6e8429d801e36041d48ea91922140465641479c6e101442783cd0eb60b540a3426b8dc21be44278e37002e360c14e83a904d6003a16ac59f05861214243845b09b63702161c1db109a)) (q (ReplayFast.packedGroup 6 0x28141b8c28104410d262b8834905ee27fa1a4c9f90dca16a40ad85b50bf9045e11086f500ce045c4ff800f0c120d245018a070fae091407e4349940e003c30486db07a609ec4e5884f10aa19944178735036227d208bc00f140a045c4f98a070cee0d2208bca07140a39a442a8735109e20bc00786090dba4a1412283db110621fc33b86550562217c501811713e10d9e26c822105023d8c4ff83b3070507a60f488550e6a0d9a0f4c1e913f10d9e4fa800f036e281a1b2c591086e192a1afd0871611041e0ca8106829719ac2d9866502950a1600b8b42805742fc20e802b05090d5e08e811b168103be077852486a7055c084435186060c92000c351064a00021a8c645060600065e78001041631ca000c00118e50d3e3358eee84fb09f474289ee84fb281c1aa8bad069e1aec4f892c9077e0a8ca09827c869f16ac7654349869227c21a6ceb113f9079e2d980a503ce0e4418d8ef51ba9063e280818e86930edc93d424b802e092c5cc434582ea296219ed1bb24b218dc920433b8e8e1182199d0990bad0cb62c285da820f041c15f43279cf639e438a414b8c12029425484d102950a5e1408f3b1ec602a414b432584c6004a188c6ef0afd089636986630602098c1128eb70e2a128c1ac43078a9639ba144c31b0d2d097e12f8fd6848305d412042178602085a0f7c1ef05110c0e05286631d6e098c1ac43018d86124a17cc9a525b50bc666783a905e10bd63f7913a85e3005c5ec42ef8dca19ac76d4239847238f216cc55925950b362de8e4911f10afe2938dc6854f0bbc89c429d82ea44dc0da919d230643bc0c19072850f153c2a489fa810b1e94042900484f316142eb42759612073e18d8263039d045e4ce86710d2249ec08b8ee084e3184c143801284d714d429d913c84bf3ba487642598732408a084c1eb03ce04248d0423b8e26258a111c7910445060611d8c3d1b6905fe0bf81812045093e2a485bd09fe17e2124c3d10021085e3698216847730f42364185891612320bdcff31d2608ec0bd81851fbd08ee7498ac91f95023e0478fe284732f54288422987a209f411f82be842f19849404211952a10dc539404380861074112420b86f2216a103c1c7120219c42c841e98dbe38620eed185231a1a3c8ac41cf9c8e004a0a2c14511522da2082c1050c2e42fa098c6e31199041611c81310209072e1668b59217a11ea0d4c5bd032717b4453897282b719c495841598ce237aa0a6d27f1ff5052e4bd8f691309051e7278e70816302c42784145874e0ea45bf413f89b20e0a09ec2dd0c7104de0a58236822f0f041e19172812f04340a38096821710445c141038aca398207fc40f0d022e3a07bc2cd1f2e107c0a2836e81b313fc2a58eac81872ac45b483b115bd02ae2de877e8137157437184370b7a0a4204bc5a30a12113203dc66b018501b612482d080af02942d981f900ae079a034c0d90f51019e00a8045802e0002012c66b071208ec033886480134c6c1f54001812e000402286d50f860294332802500f612040368069001101ee0008097008a029403d80690ba901ee04b80010bb21f6c2628bdf09f2375472380bd26590026818807b00120aca036c14500d9015e0848dc6808b025c00080a50b66079c02287f306363752022c097000202942d98665063621dc1f383911379009605285b303ce0c8c8cb87f31ba90026079809a8003045c000826b000200240128b94801303dc08b80010012025c02280570dfa215c39388550e6a213c3ad83db0156164c3c781cb104e38441d484c303ea0b84072894525e502ae07b81170002002404b8f290089015e1d48cda808b1bf442b872710aa1cd41ed8909120e2f245f280ff0b261e3c0e58e11140e130c108400981ee045c00083db042e0024012c3a91911002637e88570e4e215439a8097039202ac6cb89891316361c61885930f1e072c70881e9065e130c0ad82f0800301142b48009012e07241ed83d3109e1d6c42a873510ae1c9c0228057109a49dc36d8eb300021edc40f8409004a137c348800502060cbc1d49029124a093a081c3a917d5002604b81c907b60f4c427875b10aa1cd442b8727008a015c42692770db63acc0008b3f16ae28045c240018b261e3c0e588271e3e38442dc85c301ca0b8418492f30f56000400484650c72119c407405781ee015c5c883a91909015e1e9884f008a215c39388550c5e1d6c40f8102808b011408b810b0126025c30e854700ae15bc09d84b28217045c09b825901ee045c09b902b021634ea09bc11701ee0f4c426927710aa1cd41ed8bc511d623bc09f410b87a6215439a884f105e1b6c4a3404582160c6c07b8117106e0112048c8570e4e215439a884f0eb6209c0f44045808a02442b6855f07522872022c3db01220f4c42b8727109a1edc42a8735109e1d6c36d80970392187402283a9035209c41979029026e31e450d843102b104de43781cb104e38442c9878f027a0532048c09104b1042e07b811707b646ac36d8137021615b426a410b840e1b6c09b83d3109e09d41e9884d24ee1b6c75988570e4e215439a884f0eb6025c0e4886f0396042c413820b0b261e3c46f813d85c2170c34d4137839e2e2208bc31b23560a9c07b80970b5a0fb41f780c90766178c1ed81c902da0a742da820d10c20f6405e82d905f213d41ce8547121a) (q (ReplayFast.packedGroup 6 0x28842dc8a2701ba286c07e80a70a8e1b8c38c886b0e4e17b42688865079a02d45158007005618ac9648a1d05460084202816482b7037450d8a27016a28ac32e88c7000d03f651780fd144d03765138a2f01ba03f633b8a2881bb01d402184d700ea010c51780a70a8e0b3450f40b580ea010c51780b5145e01d402186e309be056a05ac5bd143d029e00b82211086001a03ac193000e029c2a38571143a0e1450f84ff01360c845148ead144a0d7c1818a2b1436103403a40a7800e005c1c98475064101d695487eb014e49dc3848a2f05de288201ac01706e2001e07e884d24ee215439a862f006a28ac50f8a2d145e1b6c44688890aae28a47798389036e19b4177834f1f6e172427082df0ea61d7439e80b504321eec06e846108a2001c03a4219911a03f442a8735006a28ac514866d145e213493b8a2d0db60e2450f85571f6e0b7c77985c911120d3c27094110f4e19ac427882f0ca6195c308943a806b0d7c51280fd109e00d410c8a28806b28bc5168043006a28a210cc81f063e2eb47e18a1a8327005c11040fd945e0f4c51640a784ca086201ac0351c52207c053806707a6352c42a82450cbe0be419183730cfa026c07e867703250be6714882f014e207c36d8167023e352c12286090c3e1014110884905f20f7c50e83a714650be650d83a71461059e00b8320814f029c19280171c99045e1d48a24814f005c04d83a9144a0c0c190403585f2005c1e98855109a1cd493b83130cd63d3478f8ef30d220c142da84d1014e293c01a8166814f0be418983d310aa1cd442692771e9a1b6c335871b07ba3bcc34885e5022e178c70d8665014d0c4e00b907f0135045e51d8891022d0be600b809b20fe026c1e9884d24ee215439a8f1f0a0a0ea41d889d90606292216dc2811d0a0f42057c65f05b616a402f80ae85b73cec14e8e850c3a10942038a0907a2483a14ec31f17590a1e5ac80128353137c0d442758e120be207bc5b101ed089601682da83c700045f140b7816e0caa0ddcfff0d5e0fca0d9c263044a004a0a6c3a90085009606c8bc7114200945e28275177e425402240d99142009479d8bc4804b003c5e4866b004a2efc30480d910d22e2206ccbc9004a0d345df40259c6e2f0401288a11be64b34158859f178d00964508025177e03645e38e371be6078c5e040d9804a2efc450831b1be6098c1d04025968e2e9c06c8bc90dda00941898b88804b19942d78bc900860efc01240d9974e0364125413f8dde38ea082d0f723ae4204859921f0366462204bc14d03c9010e0218cbd012e005c5af83b115aa0d240e78c6a8087005c14e804310860e4c1438f428087041465e80971c6e098c02141059d0a025c71b8097020a0cd404b4105820a32ea04bc01716be04fc00b8cb5012e32f410581ba869b052c3bc4097996a3a1404b41b99ce2207c41e881d24ee19c441a876312e606e48cd869283772d7c022813e812f06ec00b8b5f069a0e4c4218287012e15ea1a6cc6b0693005c1d68b5e8377019c65e4097944606ec04b429d96be04fe1d68c6a820b2fcc64d892f196e10dc14e8a2312d6041463f8cbf027204fa14ec15d053a47d219ac01716be0ec456a85b104c6301a198c32321aa3f92143cc9b0aea092c1c28b5f072a4b3448292c917e632dc35e82870fd6220419a92ab196a295c63f42879936092c27f89a90c1a32e204bc09717e6326c0ae8175235e0a1a04bcc9b17e605740ba8815197e326c2d88097194e17140309118812f025c143d10f07d604e20ddc33114462fcc64d815d07661e746e187b908620ec41258ad50282446465f83d10b8a329c28481bb001106ce0ea81b284fb38d4116cf8d087e3de2101d18322f610fc81141e98cd60b320e5ced11e6d06c64148012825b0ea409641938752289a0b4c3ad025b005c04d41178db61bdc42692771d66213c417881f1a960d3c7b28ef31f6e0e24271822d0736170c3a240a78dfa213493b88550e6a213c417881f07b618247058d4b1042091409681c9022e06c40538a8a822f22541268a54814f215439a884f105e06c44568090813705a45018a07013627ec4fc82030dca1864007409b814e026c0b48a03140e15c408b89fd032627fc0e586bf085e27e420286288397029c04d8571100208820c9c6ef015d045e04d80a70ae205a45018a07110a0d240e584d913e9029e04d8a0702d2280c502811713fa07a486989ff13f219c4053800e8137026c4fa8a0702d2280c1b38a05013605a40f48a028137026c5028117044a27f204dc9f913ee3fac04d89fd0822064c7cf88248327026c4fe89f71c1a003a04dca07013627e471b89ff086e19842d58df882d3281c0b4819304fa0d7c4fe427d8136045c13e8a04832705a44fb89f506be27f41bb89ff13f222044d38b8e82d305a40c989f482d305a414382030cba0d344e088c70bae3eba1a6ca05210e045c4fe42878b5e0d7c27589fd022e28142b886028327064c4fd835f13fa045c5028571108608820c9ca071e0a11dc1c189fd09ae27e471b82cd13fe19dc007409b832627dc4fc8287040627ec2bd88d110ae026c9638a048137234443588f90cce0bdc4ff809b1c721044268834c832727dc4fc8287040627ec501838713fa137c0c98e3713fd0e1e501820313ee380c4fd438393ea18741bb89ff01fe27e21bbc9fd022e) (ReplayFast.packedGroup 6 0x1b5438786d706a603841934107833a39d2070c03b0daa1b5c0ce814e812f041c36a809701c107ce0d18fa8820f3d4c01d82410e221c3c2fe81a305421fa2076d0cf0fca17ca070c6d50e863ea201dc03b0da61b5438e8e3501c223b421284eb05a9038636a86d304fa1b4438e803b01da109202ec0df04e9016e2a5807880771c7402e803b1c6a016c7d4403b8076017412082af01c20904096883707a103861bf812c80b7090436986d50e1e112c2228f6d084a127416b403b80ba38d477d8f671f1a08b471a803b04823d0416f87110da61b543878ee303e6038425c8f9916060fe42448e5700b60dd419340e19c6a09047a080e104ea1114083405d9ea60a4c35986b50c921b4402e82f10152306a02ecf5304fa0a4c35986b500ba192418084050da61b540548f8d1f3238d47d984b907ee04bc2b181d9084a213c23b849d079a395c010833b04ed0c0636986d507f212242164241860201bc36986d10daa08b421284771f1a1c74222849d1f52395c120857e860338d41518f52820f1c4438786d71c6a3b8c7d4818302fa0c9c0838ea085f3337466c866b19a905660ac86770cd237b2177cde308d237920acc1591bd10b8e0ab877b0fbd0b661808264850f005c81a4049802e0a1c1d68048859f247495442c397260ea464342bd808a0c620ebc1d7002508e611c8283029305249124129a0e244d40be918080ab04a402a4283802e0a0c5d542b389be092a14ad2230bce45c209fc29b027d0a361818696850f0b0c5ab42838752327a126d09d050501f603e824c84eb01f4a38426980fa127a12dc07d0921090e03e9410844301f43be421980fa0c32100c07d25e5042e207810a83f7197427341db802e315a0e9ccb1002e260a0e5cbb5075232a20dcc017008d066e00b89cc82d713c488a412d8daa1b442bf40d9833605aa065c6af0695020e05287de800f04b40034081802e046203fc1b900fb01fc00b81d300f901fe1d6807d81b2076403e807f109e005c0e5882f1042076a03fc07f06be24fa03fc0170752036437a835f03c501f606581fb109e036402287bf00fa245c4e2893300fe02041d2407d81b201144278083092a1efc03e801700fe02044698909074a235a03ec84f0eb60ea410c807d0401020e41780830102195c00b89090752252210cc3b1116d07ee065837910b6032a03ec07d03f50806369830320622494413804283b3010437e40d981b207620edc0e71275076600b853d11b6074e1d388d6839724cc1d488f2819724841d4801711b501f6041807d01021c2406581cb1c8a076c72841cb819642d438480a5039614ac15e801101a2527a0e5c0cb25ea020c0408e871e4a1d242658f2a81b303640ec88430aee15c41c281d30b5a0d4c041808103961c240658f2d05da076e6c6827483a703640ec8843070a15dc2a381d303f6076c1c7809b11661e7c08e85a1134623a20edc843070a15dc2a381da83f7031c06541db8da20c2c06281db10f6387c44f41db8246268c1d888c283a703640ec88430ae20e1445f88e083970c2c81d40d981b2074c0ec80171086151c03f82010442072c44e85030b6e51044028765259607ea0e5c1cb010601fc0ed92650b1a267a0edc8050eca0ea414081db1252140c2db82d8839701fc041809b11ce140c2db944103962014469876506fa0b6410c42018402088647483a9125508064218575072a08041d4824284030804402876511ce08844704243840220143b28927125208862db8307043324140ed420180fe020c3fd926512f903664dc8017029a03620fdc28103b5076600b81d883a7005c0e981d992060ea44a041d3802e1b440e9838f0eaa388a0e9c01706161b443aa8e26836f319c1d4801716e106b600b889a8327516416b4189808a2aa2078c15701e20aca0bfcb87075231f2090c31502fe04820bcc5b30d2d059e7d283bd1b79056e8d785fc827702f4a2f41219fee06248834103881a040a08cc09b075200aa07ec75106ae2aec0918a9880b30b5c0d682ce8083155c07e8059008204641f18dfb1321046607e80590082005419c855701d6264207ec01703a6016402080fd0a8e409a07ec0412356158c3e2405980b2025e00b86f50e5e3c4a02cc01700b2154c049c14d0049016602c8067002e01042a38569004a36944c983b11616211c286850b04d20a1a02cc0170082151c02c837b0126090c2d88097108d024e02080170276090a02cc01701260eb493040419ae204640ad81d9023235c42a38121050e059c02c825b05c60a5407e804107a60d840db41678a8e0a1c2d486d506de118c3138e0082430464090415b8a8e364c1318286823307646b88f010b520464304806706aa151c14a86db07a619ac7a68f93109e213493d881f105e108c10083dd03f60a3208ccf010c121bd46b885470b5204646dd86f9250a213c426881f08460d0c00b81e2823304644e586db052904662a38dfd081e010207ec7ad06be048206ed101202e05e486840b58cbe38ca053c3ad004901d626f855103d100d66a5800e8057001c517802b0dde289c51486770c1a001c01580750dde289c0218a2f143e1b6447c88670eda221a015c03502ce289c06e8a1b01fa02d4515865d145e1b8c053854700ea010c2d9815b144216e438c886510d61c9c2f684d10056289408c8a28805701d40218a2f02b6)))) (q (q (ReplayFast.packedGroup 6 0x4332827b05f5018e1f8800880bf057c0044059800a1c2c384870d0012016418d8e4705a2017c0d283ed07de05b43f98231293e07940ce877080bf0164385831b05ae027c07880590e160c6c168944707b60ae415a82b700ca0b7411581ef07da4e9c9ed82010ed20ee202cd1ab00b20a7c15083ee80b30254219870d0e121c2c1ed829907ca0a4c06481ef0132029416282b901c64fbc9ed93a7010a3ebc02c868d210a086425d82ec80b3038c1ed8191095e0802002c2d904160c6c1f6816d04160c6c1f692e700b20c6c1f6820b10b6018c8d582e3000a01f4800865f210a501c25e8009041a1dc2002c85b0726082c00280c50b5a018c00b831b07da46ac68c82c3081e0b8c13f84f500b6381c10280d30bc20bf402f82cb0fbd017e0318247002e46ac1ce82bf10b602042d6831b07da03241ae405990b646ac2d6831b07da0e4c105801700c60014212835302c20aec048805f00b2026407084f504c103862d683930afe099a06ac11d12da153c39440c5998e0ea400b8bd0817310ec8c1405f80be26f2044c0090e120182006c00d011102de0068428812700340c24091801a212a00ec00d00390236006883281070034848407d801a02e203cc00d19a1018600689ae80bf00343cd405b801a1c52023c00d0d9d01161528acf02462a6a01dc6ed2025007e891916f02fa418200dc017012500565d8811b1629004e00982630009004e00280130606001400a81b10d86075a00ac00504e2006c00a81d910aa1cd40978013002e007c10b82b30d21007e37a893503c50056002801b002e09c478685630dee213c41780150dea007c0f183b11be62cc45968b3705623c6a00fc2711e1a158c37b88550e6a00541ed8013042e37cc158801f001e0ec459988cf00f22c7200fc5631032007c3358b1b0381007e34884df04a9006e1af800580ce0a1c1c2818900b6006c022800503ce364c02f83a900864b1c4269277008e007c26f8cc4803f1b6c95785bd1939001602d801b03921bd402283db000a314c6ee89c31ad21b842b484d70df64abc42783cd003e05d47bf80911bd9007e2da8d691522040c6c58581108a0602002c00d0036011436d80050cbe3dfc3aa8d9300121bec42692770fee011c6238a8110123692002c01b09e201141e988570e4e00146ed8d6501aa0232002c05b00360f4c18d81c9008a0f6c00f80611b2601f40028d5b12e201e2002c3d310ae1c9c42a87350db6242c00286730cea053401d83a9126100ee2c9878f007607d4100407d9146293c0488a8080c307241ed817507220f9c8b091c907660394430927b03ea19d410f81630611006e15e806100c616b400d81150fbe31dc18d83ef07da0ecc0b688611d8616d42a385ff01de3b1c27a401b80c20f4c42787b300b601141d48bf519860d1c86e8245198a217c40d80b7288e006c7044063801a199404189af014a406485a93e31e060d62030c05b00bf011483c405b808a0e141ed88f116922f4c370805b179e017c37b8855109a1cd493b807d001d017e47a856f0ad2158c04d80250fc22e6a02dc385008a2f4c1e9884d24ee017c012832900b62f4c0238aa880bf00341c2804517a60ca41e9884d0fee016c32f8b491efe031404d800910122ea202dc56f106e026a023c00d0646197c10487550013002403181b88013016c070805f02ea011c42180090af616c403080f301d231046cc815d01f6136479d8dc481f700240798477008e0e4c79d816a81d3066c00485d701e611dc02384d701d203ec2de83931e7613c48fe40fb808e002407984771b360d7c278839323fd03a607984d70336011c20780e905023cec14187631b3d03a60798047033600242eb80e10b7a03fc0748281188503a602d80e100be05d40238843001215ec2d880611da5017e00480f3008e210c2a3805f01d225ac48c824b1ade0ecc26b82c1033503a653380f3001229d423b80471086151c1408a7901fe29dc074819a80bf002402388430a2646ac2bd4009808e3cec023805b01c216b41c983eb0012081402f870281e703cc02d80470b660a5c46a40f3870a05fa074c35f14ea299c53e8a4b09b607a453d40e19d0a011a031c3ad03b5011e00b804718ae018c5794047802e011c031c01700c6072c0e980978416011203cc6db07a6213493b8eb310ae1c9c2b484df0e461ef400285f10cea170c072820080c7074c0e7805b802e016c1d489b480b72b4c1d88b5c807703a410d85f0801b016c006803b0da23d4c744829b0082306c178405b80b600ec36886d51f5206642bf405b9f52016c006803b04821c3c34e8079001a090436986d10daa3ecc7508f411f423e3417084b700c61a3c074843b1ef2109423b8ee303e22aac12d407981e6202a02dc05b025a3ea202dcf53001a090401d81750346067402d8fab1e7a3a6c7d38edd01f60b8426182690a76174202dc03b0346041a006cf5300761c443878097033a0c9c04b8f5307221b540d680971ea600ec070870f04820e441bf829b05a206740cb81a302ea01e436886d700b63b7479e8e9b1e1e00347b083cf034e2632070c2a10075025e03c8f5300761c4436886d50dae0d4c34c80e10e1e1c441934079845a01e404b85b51ea6199c01d885103e600ec38886d50dae0d4c48040798aae01e2116cf5300761c44387822d033a0c9a116c03b0e22) (q (ReplayFast.packedGroup 6 0x1662058c55d05e902b607b87f0813b10342ae8020812b005c0384079804a137c0f140758f8601d202fd0f121f2161c8654003a356000a004c10f0011000e0028003002e030a02dc3a90139013620381c280073cec21a8393002e000c2d6835307de0fac04a805b041608141794003886a0e4c00b8003008b053c8704015877e0052001c005000601141c982811236005c48085910dc624dc1f783eb040e071c18283b3108101160018005002e46ac058402b81961cca00ac0450055000e21a800b10b604542d48391000617fc1bc8015021a4674087817100be0d8c05d80cf01fe01e200ac5a9000617fc2688435022a0e44003801701ba266435f86c90062040c056804d002a02e414d864903a20382081c9990b5217fc36287df0a42079425081ab1ff503762d480030bfe10d408a8391000e014c0604015802a171402640b9825202e47fa8177204102e608a843f0306037203bd08307fa4032001c39100060de48d74003822a000c1c88435000e040c2fb807702ee0a9a03bd185017245ea001c115072210d400381030bee005c083803d02ae01dc3d887df015a000c89981dc800705dc001908e820f04541c884350182001a081c5a906de180c2fe8053236a05ea026c04f0236013207cc0f9066503fe07c877081f7014c2ba8b1680c7034c03140f78c623d7a079c5510599028e2aa85bd077606ea024c017009101ee2bf8311259101ce05180730b6e01ea078c5850389002622f800881df0c3c00440e38b4e0022069c5a3001103262d08008818f1c2400440498092038a041c00501050076200801c80e301c402481e280e3013c06180d3000a00940388046812f152416640758b0203da038c075013901ae90f85392249016613591370a6e491a02ac88b06c615e42bd81a32591012600580d28023005c069400b8cbe002c00283231fca45945d684ef00a9002e005832306be0f6c32f8f7f000e160c035801103920164030805b0192109402481e103be055c29640498646474449b83db10a6429c150829320ce46c4038813c80230e147bf8937001601ac2c1835f0cbe02c40a78e7700b6004487384250946126442982a104bd00461c280010822025c1d88048801742540059001070a2164191865f018e1ab48d5801125ce1c843d2873100a900460089085115e04dc85840c79efe465c49b80c701de214c0ab8323055208f429540efa32e24dc99880c7a32e4004004800b0646197c42f82d305423f948b28331091e08d410780c70ee103161dd82c08003000406240e980020be200ac0010029039e00090a881cb00040b340e380024022070c00105e1034e00081448187000406140c980020582058c0010d3102b60008a9681470004760409f8002328a04ec001176102660008b50812f00045d140858002337203dc0011b7901ce0008de080db0004643406780023362032c0011929013e0008be6809b000459c404980022c1a023c00119aa005c0734013a296488c2c392168003004c000404182b20bba01ac665014a391c2ec831d063e02c2018c5090011004e1a880310416004a000c1b3002e0004554403180020a1a017c0bf04990006033820b03b2213c40f801700023f0c70b4001812e0002014cb2b0011006611180468017016422a400180920004005898f00020ec40ec884f105e182440f8d4b048a382c202807300162b441d48000801700040ec884f105e207c00c802f001618247058d4b080a0914039826e8017006400081d9109e002c31083a90051002e00c81d9109e0f34440800b00020454018402f8032076442783cd1102002c000881f005e045412e8031875232440148065165500be00c81d9109e0f3444086df0016169400088550e6a20bc40f86650c420ea4014811f00f62b748008776805300d456d401987620002005c0010752000403381d9109e00bc08a8621048a002c33283ad0032319c1bc806c8033006401781150002076442786090c42002442686df0a06010200cc00103b2213c00c80290ecd00be0ec884f000200640148341103e00bc0008031003207644278029068202b4341860900020d044c884fd0002076442686df00830d0c2cc403183b2213c000801900520d0440f8d4b0d0500a62d780a503d602942d7881f0cca0454310824506b200c46eb84051c1600d2005c06703b2213c000800b022a01043108245005100be2028e0b0d0500a6026804f033e0a2a00cc1d9109e0f3400481ff000220bc40f8c91192e1b6c08f87768017002c0ec884f079a00240ff8001005200bc30e80190856050c3bb404f8cca03c2005c029003200b4000834103b2213c40f86650016101470581f90d0500a603781d910aa18bc427881f009e10140288e0b010a010422880290002019c1d48ca1086e1bcc665408583b2213c000881f1c160f3400481ff075224f464882372255013e0ec884f079a00240ff8001103e19940428245009e094c6a583a900163242042c0010cca021405180a5013a026404f90c905a1027e0008341014a1a5a04cc3410511021600083410cca21dc0bc86651bae00c41ac400b8b5e44a4005406d863601b2032c405079100d61228e47063650c2000c001002e0764427881f006a0914417800f0c12382c20280730d2d000600b81d9109e207c18d80011c8e091401a4001802e003c0338017212a) (ReplayFast.packedGroup 6 0x10423986bd01ed01063318015802e0044022804100ce00540af82830356266c1d68411050a238c03f4015802a011403380410022018c00b804d014e013400585470b7a01bc0d48437052214fc208871f18a221ac762406f8016151c0378de5189a137c062406f8016151c00b84110eb20eb407d404d8016151c026806f020e042c208875880df16f40d4843700f6052a026c16b009a0512033c041002201140058063002a151c033815f012a01bc0b5814501e6181c2088f5880df16f40378411021610dc29f871f10d6067ca0540958016151c00b8025026e04bc2de843700f71044148406781ee1aec0208045002a005c0338411075a009403d8285077602c4048c3af0122038c551407b8016151c037c75900d3134405a4067802e1d3c0208011008a002c03180150a8e005c1d6802517962ea421b85bd1d8a19fc29f406181c60242020c041006d014e61481231695012e1d6810480830104025800b01960114008801500a601840af811b028604fc21b80aa80c3012c00580cb02d1014e00b800b0196012c726404181ee1aec00b800b0196012c04d8011002a12cc029800b019611540204053828247d40df91de8097459c00580cb00c2019c7d68045002a014c014827902ae01a484690b92232075481c804a80d3002c03080671f5a05dc8704067a3fe47d4005843b2236459c8f581770a4e4382030c0170016032c4d98b9d066d011602283ad008a00540058547002e2f4c5a980610136032c5d28bb309fe1044755800e80c3019c00b821d1766057487e4045808a057a02bc3a901290116008800b0a8e005c02280e901c204b4073813d065e181c065803708223d5a026c00b0a8e1044167404581d200440ae80e1086e444a020d167240a00fe0c88188806b029402b89bd0069005603d800b0302030c00b8041008a178c00a803f009a026c1b2904d0072457c4c08125006d013600b800b0186010450b403f802a0114020800b0186060400b9113142e0d9200ac00b0302030c00b8041008a005402680410016030c0c085e32226055c03791d921424b9c01f81c122be05dc0ea81f113be1034034404d8b2210dc4c84045802e002c06181810082011200ac0170016030c0208181029e4384480801501f90106038804100160604084804d00c243840e485e303364124887825122b501860058181002e05440dd8b9c809b0424210404180f604240d98165001606f42fb85ad01860604048826500c2070c026800b018602a402082268387002c0c08e592222478c8f4853b04220a0c535876314dd0426005818102ae16b40618017021101ee00580c3030201ea083c10709be05aa0e0d1e3007a413207dc02509be2f5a02cc07100b101d603a8bbb0259016611c815500660164488408b8b6e1714033405b84ae016a024c0490115000607d8000805f012401741bf809208fa0ddc049051906e60248248836f0b6c00040af815e00020d9c049045104e602481388067012401941b180920db20d6c0490d2d06ae0248b28834f3a2c00041a580920da20d1ce850001067e0248b6482ab01240aa419b809228220cbc04912ed064e024890e832301248cc4189809227b2095c12b0001061e024902e830b0bdc00041818aee00020bfc701000105f637f800082f71bbc0004179809233ba0b6c049156d05ae0248d1c82cf0124631416380922bd20b0c0491245057e02481b682b30124672414d80922db20a5c0491a5505160248d1a82870124520413f809228e209ec049148904de0248b78825f01245bb412d80922e0208fc0491a3d046e0248a3c821701246934107809234c2082c0491415040e0248b3c81ff012460540f7a5920002079c049181103a60248c1481cf012469640e5809234e2070c0491a6503460248968819715d400040c38ae2000204fc049159502660248be8812f01245aa4095809231b2043c13f000102161cb800080f301245ad407380020124039800123fe0e0400b921b00eb01245e19032801300041c0839701b246bc0044073a3fe0e041e8407180920f42020c041082204ba036c8930001011e06780bf01a2131c0234067802e3dca032c0010ae23f2201bc0490359008e011803680c71b8c372828280b708bc112404f82162e2a025c5c50b722c2a024c3e90001011e7da8004808706d40878362802324140004007800e413c54540078b8a16e45344003800216c438086bf0e0e001c00088430b520e5c1c0852901a616bc13c801100a61d341968043063e0f440018105021a017c03b8013030e2822021c001108606fc27b83d702e2000a008c11100960a8411d400786d638bc80e800b000e09b4025823a80171c1c0004007854209b2001c1211412021a000c0110006005c003805b000e005c00083a9009d0006003800100e6082c072800b002e0ea4012809900f2154471040078016019c021809f010a137c00340018016005c03880c307520004021809f010a37c4003c0e901e5000600080d30cca34f405280750636064a002c03100c5000604a83410186012400880050752010c042806500020c0c71b80cb01c219c404b809e8003004418d8001106e001a000c00107520194023806d082a01240088005010a010c2b08e61079a204c0738592808f00041d480850092052c02340dd881a4aa2065c04309b601b205cc4ff0dca))) (q (ReplayFast.packedGroup 6 0x3dbc0078285172e0eec2b088cd0b72031c048400f80020024016809b004a068c0518b41049e199c4e34009800a000401b802d0136003c01285610012271c0968667059a057a008c5b91e7d003e00081a3020600b404d8037025a001414e815f030e053406e87eb0f6e1d2c04b400b86be0012004c4d1016a0012003c0c700c100160168081002e00040048005000d00260088197001600640ae800f002605d41aa802b0b8a0324004807122490066000800f02ea001c08a8b97023a2a8c2d68019021a143a00cc00102ea0d4c0604013800215942ac8b96801f00940058355000e003c10e807122e1003e0008345004a00dc096801302bd002e003800f0346002a009c31702ee23da005c001004a04540ba8b4f16a6040c07e8b41043a158400588cd0bde04c4353881300a60f3471b851503f20b945a4400b804a16e407184df001601ca007c013001e068c5a1401383462d4a007c001001e068c5a0400f801e1b94009838903462d3a009c54f000e04740ba8865079a004c00c81a3169e2cfc2c48e31018e09945a4401981ba2a7a009c00110ca004c0d180fc8027200c1e6818f0111001e00080070346005c0078075032e3dbc0098b4f16822d0c05083888027000401b80170346001c0078075032e3dbc009815d12861fac93b87b70e360d6c333827311b9004e00b800700f100460d18074801b00040274007875a001c0d183a901310026004815a800f000419783ad006e001c068815f02ba1bb427f854f08621dcc3dc87f9031606346e1803b0a82150c0fa80df05d212fc12181130795002e000803509e1001e00387eb00020eb401b894302bd001e00086e7075a00dc19787b70fee001c0af80b902ba370c01d84ff086215041e383c50466150c3b985c70c6a062c0c680df0441001e0008565006d0016091803680071e0404d4001834600442f180710006018c065800b0036001403d8001005200340cd80072445003600880030016018c002800100f600a400d801700e200340af8033043a065c2dc916e801b002c00180cb000a018c000807b0052055c00d80110b6e462c10e821520720062002c01b0016000c0088071000a149c291800d01820024042832d00be004c03b8033030616dc8c5400d8006005c0658118800b006c00580030196018c0388203001a066c91180110bc6001c002803e801b000c00582030036032c03180110bc601c410e821502be003400c85b1000a010c2db801e8033027c0b1812702d900360d280030196066c0088203003208740064019803600cc00885e30006018c00580050b6e3ebc06585b10086066c00b8129037e3cbc00c851f018100662d88363003204d419f400d83260582002c017018e011c002800d0256011200dc0110bc6002c13c80c71e624a4c47f90928017000c06580630022178c00582791e62034c018801b007a015200dc003001600442f18279019646bc79880171bee149c08c803101a60d8c01e80c08017000c06580110bc601c4005851d0a3e043c28680310036066c0608157004e03c401181a4804f000c065800b0a3e055c81c401b8072055c8528101244645c489290e3011603b2005c017001616c40d6400b8006032c008801b004e066c00582591bee085429381a5018202140f2400b8006032c00d801700c600442f1805d00da002c323802f00aa02d489940278c66000c065801100e2009c02e815700b601b4024402f9062055c028803d017a02ec05f802f016e07ec3434027804e096200dc00301960044038805906c6006c12c8027037e066c020906d030643aa020c5e9009a060c8384027a43617a4013401b81960044038804100ba006c01e40598196018c00885e300e201bc2938df700ba015400dc05b02ae01b405e80bf0d421a1c00d81490091006e0198155037e066c19e8911226e057426f85bd18bd000e00885e3000605fc35f817b08c601bc00d811100ce0174036877b017a02fc79886a10d12016200dc17f02f6000c35f836b0022178c038808f003600cc0df8551248d006e14a921e8023004409c8065034e01ec03780c30b5217f40bf86bf02f60b1c0df91830242066c075807f034a054c85681cd22a5004600d8011010e069a00dc06500230044035801a811f131c07c406b80e201aa043c017018601c4037807b011e00b408c406b8186069c90a806f00d5002e043800a8087010c00540098012002a042c0d9001501fe0d0800a80f707f4005406f836a002a036c29b0015019e0ce800a80c705f4005405d8546002a02dc2a100150076363801d037101362e78fda809346b4852919101b6472a01cd20f24361124831401d803a42c2016c085001500561d481668023005c752400b80da00b400a800b007206640088049063e02cc17f89c680930c7c1564039805a004400a800b008205c4066831f016500b600a800b0072060402d8a6303ee13c417387d5027600440168195100e013415682ab01ea0b240fc8fb50092004c077405b809a368a016c0110016005401c8181009a016c0b9802d051e04ec6d1405b80160604065804d019a298c14791ff00b629fc0b24039802a05bc016817103da033c066879d035e013407b817b051e1a248d38a1502aa478482490d923b2456c26082eb0072060c02e404d802a01040054045812613c2020c1992339005600a8263002a) (q (ReplayFast.packedGroup 4 0x241d681ad000a000c000802d0b660a7401a4003800e00140008425001a00dc2088003001e000432f8009005a0c7c0d8814f21ce39ac046400f800200340018069006e104400481a302be4aa43f88631002a11fc22b81b900f9000e00080370006151c2b28185005a046a003c00500d2000400680370822000c004800f02d605640c28547023e0ec406b8007015a0082007c001001a00dc208800f000200dc0088178801f003400483b1000200dc208800f000e058c008cf4502bd003e00080370aba02743f886311ebe0044072400d80ae0022001c001006e003c0048411000615940a34003801e003420886070dd6001401680af0006000452c400380120cbc1d8859b0a02001c001400f8002002c009800f0aca15646b940138012002c0168116801f000401b8009001a0eb40af86eb09fe057421b8431026500360d1800b001e003407f400f800200dc0078005005a004c2b280ae802700040168a58801f002400781a3005a012a007c411028d00361d68009832e002400780048013068c00280b5053a13a4004808300fa05ec0db801c80130004016809b0346002401b800d16a62ecc559821301a9003600490970002068c7b78005053a00dc1af800d138e199c016809b1d221fac93b80750e35003e0008009005a026c012821d0346) (ReplayFast.packedGroup 0 0x170016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36522 : (runProg 6 (evenMask 217) (s36522,get4 s36522 0) p36522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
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
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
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
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h80 h84 h86 h93 h99 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,Z6770,(R u1 Z3 1)⟩,⟨(R u7 Z725 7),(R Z4795 u117 117),(R Z7763 u28 28),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5432,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2505 u80 80) u128 128),Z5958,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3986,(R (R Z6879 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),Z4883,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1946 u46 46),(R Z5537 u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2850,(R Z6176 u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z398 1),Z4306,(R Z7194 u80 80),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),Z5014,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R Z5617 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6408,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z555,Z4566,(R (R Z7471 u80 80) u99 99),Z555⟩,⟨(R u84 Z1429 84),(R Z5351 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5770 u117 117),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3458,(R Z6634 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R Z6790 u80 80),(R u65 Z25 65)⟩,⟨Z780,(R Z4818 u93 93),Z7793,Z780⟩,⟨Z1757,Z5461,Z1757,Z1757⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6000,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z291,Z4022,(R (R Z6994 u28 28) u99 99),Z291⟩,⟨(R u84 Z1010 84),Z4942,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1966,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1966,Z1966⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z6226 u52 52) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z455,(R Z4371 u93 93),Z7261,Z455⟩,⟨(R u86 Z1222 86),Z5040,(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2171,Z5635,Z2171,Z2171⟩,⟨Z3318,Z6464,Z3318,Z3318⟩⟩,⟨⟨Z588,Z4622,(R Z7592 u28 28),Z588⟩,⟨Z1458,Z5379,Z1458,Z1458⟩,⟨(R u126 Z2377 126),(R Z5794 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,(R (R Z6682 u52 52) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,Z6833,(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z4835,(R (R (R Z7825 u52 52) u99 99) u116 116),(R u65 Z856 65)⟩,⟨(R u36 Z1823 36),Z5481,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2639,Z6048,Z2639,Z2639⟩⟩,⟨⟨(R u71 Z324 71),(R Z4086 u107 107),Z7050,(R u71 Z324 71)⟩,⟨(R u86 Z1105 86),Z4960,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u7 Z1996 7),(R Z5572 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6284,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z482,(R Z4415 u93 93),(R Z7298 u80 80),Z482⟩,⟨Z1288,Z5317,Z1288,Z1288⟩,⟨Z2212,(R Z5708 u107 107),Z2212,Z2212⟩,⟨Z3353,(R (R Z6526 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z647,Z4683,(R (R Z7630 u52 52) u116 116),Z647⟩,⟨Z1568,Z5398,Z1568,Z1568⟩,⟨Z2409,Z5818,Z2409,Z2409⟩,⟨Z3609,Z6725,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,Z6853,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4865,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1893,(R Z5508 u127 127),Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6120,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4275,(R (R (R Z7135 u28 28) u52 52) u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R (R Z4978 u93 93) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2049 36),(R Z5599 u107 107),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z3022 57),(R Z6340 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,Z4450,(R (R Z7448 u28 28) u80 80),Z514⟩,⟨(R Z1366 u28 28),(R Z5334 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2255,Z5738,Z2255,Z2255⟩,⟨Z3413,Z6586,Z3413,Z3413⟩⟩,⟨⟨Z696,(R Z4742 u107 107),(R Z7740 u28 28),Z696⟩,⟨Z1614,(R (R Z5414 u117 117) u127 127),Z1614,Z1614⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5852 u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3674,Z6750,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,Z6775,(R u1 Z11 1)⟩,⟨(R u71 Z748 71),(R Z4799 u93 93),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u71 Z748 71)⟩,⟨(R u36 Z1715 36),Z5436,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u57 Z2512 57),(R Z5970 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3993 u93 93),(R Z6894 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z948 84),Z4887,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1951,(R (R Z5541 u93 93) u127 127),Z1951,Z1951⟩,⟨(R Z2876 u127 127),Z6192,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4311 u127 127),Z7211,(R u65 Z418 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5020 u127 127),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u121 Z2115 121),(R (R Z5621 u107 107) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6424 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z564,(R Z4585 u127 127),(R (R (R Z7484 u52 52) u80 80) u116 116),Z564⟩,⟨Z1433,Z5366,Z1433,Z1433⟩,⟨(R (R Z2316 u46 46) u61 61),Z5777,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,(R Z6642 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R (R Z6804 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z811,(R (R Z4822 u93 93) u117 117),(R Z7799 u99 99),Z811⟩,⟨(R Z1761 u100 100),Z5468,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2607 u116 116),Z6008,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4038,(R (R Z7014 u52 52) u116 116),(R u7 Z304 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4946,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1974,(R Z5560 u93 93),Z1974,Z1974⟩,⟨(R u57 Z2941 57),Z6240,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z462,(R (R Z4387 u93 93) u107 107),Z7267,Z462⟩,⟨(R u84 Z1226 84),Z5044,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2180,(R Z5639 u117 117),Z2180,Z2180⟩,⟨Z3322,Z6480,Z3322,Z3322⟩⟩,⟨⟨(R Z597 u80 80),Z4632,Z7597,(R Z597 u80 80)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5384 u107 107),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2386 126),(R Z5799 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,(R (R Z6694 u52 52) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R Z6839 u28 28),(R u1 Z45 1)⟩,⟨Z884,(R Z4850 u107 107),(R (R (R Z7830 u52 52) u99 99) u116 116),Z884⟩,⟨(R u36 Z1831 36),(R Z5490 u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6064 u28 28),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4094,Z7063,(R u71 Z328 71)⟩,⟨(R u86 Z1114 86),(R Z4965 u127 127),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u71 Z2013 71),(R (R Z5576 u93 93) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z6300 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z486,(R (R Z4419 u93 93) u127 127),(R Z7357 u28 28),Z486⟩,⟨Z1317,Z5321,Z1317,Z1317⟩,⟨Z2243,Z5715,Z2243,Z2243⟩,⟨Z3373,(R (R Z6542 u28 28) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z652,Z4699,(R Z7692 u28 28),Z652⟩,⟨Z1574,(R Z5402 u127 127),Z1574,Z1574⟩,⟨Z2420,(R Z5822 u127 127),Z2420,Z2420⟩,⟨Z3620,Z6732,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3884,Z6860,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z906 84),(R Z4869 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1898,(R Z5513 u93 93),Z1898,Z1898⟩,⟨Z2826,Z6138,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z344 7),Z4283,(R (R Z7150 u52 52) u116 116),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z4984,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2064,Z5603,Z2064,Z2064⟩,⟨(R u57 Z3032 57),Z6352,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z522,(R Z4465 u127 127),(R (R Z7452 u28 28) u80 80),Z522⟩,⟨Z1384,(R Z5338 u93 93),Z1384,Z1384⟩,⟨(R u36 Z2259 36),(R Z5742 u127 127),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3422,(R (R Z6596 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z703 u94 94),Z4748,(R Z7745 u28 28),(R Z703 u94 94)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5418 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2463,(R Z5857 u117 117),Z2463,Z2463⟩,⟨Z3696,Z6755,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R Z6782 u80 80),(R u1 Z17 1)⟩,⟨Z765,Z4808,(R Z7778 u99 99),Z765⟩,⟨(R u36 Z1726 36),Z5440,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2525 57),Z5980,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z269,Z3997,Z6923,Z269⟩,⟨(R u84 Z997 84),(R Z4893 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1955,(R (R Z5547 u93 93) u117 117),Z1955,Z1955⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6204,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4330,(R Z7249 u28 28),(R u65 Z431 65)⟩,⟨(R u86 (R u84 Z1209 84) 86),(R (R Z5025 u107 107) u117 117),(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,⟨(R u121 Z2128 121),Z5625,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z6436,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z574,(R Z4595 u107 107),(R (R Z7537 u52 52) u116 116),Z574⟩,⟨(R u84 Z1437 84),Z5370,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2325,(R Z5782 u127 127),Z2325,Z2325⟩,⟨Z3491,(R Z6652 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,Z6812,(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4827,Z7808,(R u1 Z823 1)⟩,⟨(R u36 Z1767 36),(R Z5472 u127 127),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R Z2612 u116 116),Z6018,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4057,Z7031,(R u7 Z314 7)⟩,⟨Z1023,Z4950,Z1023,Z1023⟩,⟨(R u7 Z1981 7),(R Z5564 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6256 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z470,(R Z4397 u93 93),(R Z7273 u99 99),Z470⟩,⟨(R u57 Z1242 57),(R Z5051 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z5644,Z2187,Z2187⟩,⟨Z3328,(R Z6496 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z609,(R Z4648 u127 127),Z7608,Z609⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5388 u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u126 Z2393 126),(R (R Z5803 u107 107) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z6708,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R Z6843 u28 28),(R u65 Z65 65)⟩,⟨(R Z888 u20 20),(R Z4855 u117 117),(R (R Z7838 u52 52) u116 116),(R Z888 u20 20)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5496,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2735,Z6080,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),Z4114,(R Z7074 u80 80),(R u71 Z332 71)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z4970 u93 93) u107 107),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2030,(R (R Z5580 u93 93) u127 127),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6316 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z490,Z4429,(R Z7379 u99 99),Z490⟩,⟨(R Z1339 u94 94),Z5325,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2247 36),(R (R Z5721 u107 107) u117 117),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3380,(R Z6560 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z657,(R Z4711 u117 117),Z7708,Z657⟩,⟨(R (R Z1601 u93 93) u127 127),Z5406,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2427,(R Z5831 u127 127),Z2427,Z2427⟩,⟨Z3651,(R Z6741 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3931,(R Z6866 u99 99),(R u36 Z156 36)⟩,⟨Z910,(R Z4874 u107 107),Z910,Z910⟩,⟨(R Z1921 u117 117),(R (R Z5517 u93 93) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2830,Z6148,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z366 71),Z4289,(R (R Z7161 u52 52) u116 116),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z4988,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2077 u100 100),(R Z5608 u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z3048 121),Z6368,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z544 u107 107),Z4529,(R (R (R Z7459 u52 52) u80 80) u116 116),(R Z544 u107 107)⟩,⟨Z1393,(R Z5343 u107 107),Z1393,Z1393⟩,⟨Z2280,(R Z5754 u107 107),Z2280,Z2280⟩,⟨Z3428,Z6612,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R Z4785 u93 93),(R (R Z7750 u28 28) u99 99),(R u7 Z710 7)⟩,⟨Z1659,(R Z5423 u93 93),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5864 u117 117),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3712,Z6759,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R (R Z6786 u80 80) u99 99),(R u65 Z21 65)⟩,⟨Z775,(R Z4813 u93 93),Z7788,Z775⟩,⟨Z1744,(R Z5455 u107 107),Z1744,Z1744⟩,⟨(R u121 Z2547 121),(R Z5990 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u86 Z287 86),Z4011,(R Z6937 u80 80),(R u86 Z287 86)⟩,⟨(R u84 Z1002 84),Z4937,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1961,(R (R Z5551 u93 93) u107 107),Z1961,Z1961⟩,⟨Z2920,Z6216,Z2920,Z2920⟩⟩,⟨⟨Z444,Z4350,(R Z7254 u28 28),Z444⟩,⟨Z1217,Z5036,Z1217,Z1217⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5631 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6448,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z581,(R Z4603 u107 107),(R Z7549 u99 99),Z581⟩,⟨Z1443,Z5375,Z1443,Z1443⟩,⟨Z2344,(R Z5789 u107 107),Z2344,Z2344⟩,⟨Z3501,(R (R Z6666 u52 52) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,Z6821,(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z4831,(R (R Z7813 u52 52) u116 116),(R u65 Z840 65)⟩,⟨Z1791,(R (R Z5477 u107 107) u117 117),Z1791,Z1791⟩,⟨Z2633,Z6028,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z319 71),(R Z4068 u93 93),(R Z7043 u28 28),(R u71 Z319 71)⟩,⟨(R Z1047 u22 22),Z4955,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨(R u7 Z1990 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z6268 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z478,(R (R Z4405 u93 93) u117 117),(R (R Z7285 u52 52) u116 116),Z478⟩,⟨(R u121 Z1265 121),(R Z5056 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,(R (R Z5649 u117 117) u127 127),Z2198,Z2198⟩,⟨Z3339,Z6512,Z3339,Z3339⟩⟩,⟨⟨Z625,Z4667,Z7624,Z625⟩,⟨Z1558,Z5394,Z1558,Z1558⟩,⟨Z2404,(R (R Z5810 u107 107) u127 127),Z2404,Z2404⟩,⟨Z3574,(R Z6716 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R Z6847 u28 28),(R u65 Z69 65)⟩,⟨(R u86 Z895 86),Z4861,(R (R Z7848 u52 52) u116 116),(R u86 Z895 86)⟩,⟨Z1876,(R Z5502 u127 127),Z1876,Z1876⟩,⟨(R (R Z2744 u54 54) u61 61),Z6100,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4260 u93 93),(R Z7128 u28 28),(R u7 Z336 7)⟩,⟨Z1129,(R Z4974 u93 93),Z1129,Z1129⟩,⟨(R u36 Z2042 36),(R Z5584 u93 93),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3018,(R Z6328 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z496,Z4437,(R (R (R Z7442 u52 52) u80 80) u116 116),Z496⟩,⟨Z1358,(R Z5330 u93 93),Z1358,Z1358⟩,⟨(R u36 Z2251 36),(R Z5731 u127 127),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3386,Z6572,Z3386,Z3386⟩⟩,⟨⟨(R u30 Z666 30),(R Z4737 u93 93),(R (R Z7734 u28 28) u99 99),(R u30 Z666 30)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5410,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2449 u107 107),(R Z5837 u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3663,Z6745,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3973,Z6874,(R u84 Z181 84)⟩,⟨Z935,Z4878,Z935,Z935⟩,⟨Z1925,(R Z5532 u93 93),Z1925,Z1925⟩,⟨Z2838,(R (R Z6162 u52 52) u116 116),Z2838,Z2838⟩⟩,⟨⟨Z387,(R Z4297 u117 117),(R (R Z7170 u52 52) u116 116),Z387⟩,⟨(R u71 Z1169 71),Z5007,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2081 u100 100),(R Z5613 u117 117),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6392,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4548,(R Z7465 u80 80),Z548⟩,⟨(R u84 Z1425 84),Z5347,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5758 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3441,(R (R Z6622 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),(R Z4790 u107 107),(R Z7755 u28 28),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,(R Z5869 u117 117),Z2491,Z2491⟩,⟨Z3718,Z6763,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z6771,(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4796,(R (R (R Z7764 u28 28) u52 52) u116 116),(R u71 Z742 71)⟩,⟨(R Z1706 u99 99),Z5433,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5960,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3987,(R (R Z6881 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,Z4884,Z943,Z943⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5538 u93 93) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6180,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z401 1),Z4307,(R Z7198 u80 80),(R u1 Z401 1)⟩,⟨Z1177,Z5016,Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R Z5618 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6412 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z557,Z4571,(R (R (R (R Z7472 u52 52) u80 80) u99 99) u116 116),Z557⟩,⟨Z1430,Z5363,Z1430,Z1430⟩,⟨(R Z2294 u100 100),Z5771,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3469,(R Z6636 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R (R (R Z6791 u52 52) u80 80) u116 116),(R u65 Z26 65)⟩,⟨Z782,(R Z4819 u93 93),(R (R Z7794 u52 52) u116 116),Z782⟩,⟨Z1758,(R Z5463 u127 127),Z1758,Z1758⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6002 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u86 Z292 86),Z4025,Z7001,(R u86 Z292 86)⟩,⟨(R u84 Z1013 84),(R Z4943 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1968,(R (R Z5557 u93 93) u107 107),Z1968,Z1968⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z6228 u52 52) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z456,(R Z4372 u93 93),Z7262,Z456⟩,⟨(R u86 Z1223 86),(R Z5041 u127 127),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2173,Z5636,Z2173,Z2173⟩,⟨Z3319,(R Z6468 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z592,Z4624,(R Z7593 u28 28),Z592⟩,⟨Z1461,Z5380,Z1461,Z1461⟩,⟨(R u126 Z2380 126),(R (R Z5795 u107 107) u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R (R Z6684 u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,Z6834,(R u1 Z42 1)⟩,⟨Z859,Z4836,(R Z7826 u99 99),Z859⟩,⟨(R u36 Z1825 36),Z5483,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6052,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4091,(R (R Z7051 u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R u86 Z1106 86),Z4961,(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨(R u7 Z1997 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),(R (R Z6288 u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z483,(R Z4416 u93 93),(R (R Z7300 u80 80) u99 99),Z483⟩,⟨(R u30 Z1293 30),(R Z5318 u107 107),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2213,Z5710,Z2213,Z2213⟩,⟨Z3355,(R (R Z6528 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R Z649 u93 93),(R Z4689 u127 127),Z7652,(R Z649 u93 93)⟩,⟨Z1569,(R Z5399 u117 117),Z1569,Z1569⟩,⟨Z2411,(R Z5819 u117 117),Z2411,Z2411⟩,⟨Z3610,Z6728,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R (R Z6854 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 (R u84 Z903 84) 86),Z4866,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1894,(R Z5510 u93 93),Z1894,Z1894⟩,⟨(R u126 (R u86 Z2816 86) 126),Z6124,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4277 u107 107),(R (R Z7143 u52 52) u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z4980,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2050,Z5600,Z2050,Z2050⟩,⟨(R u57 Z3029 57),(R (R (R Z6342 u52 52) u80 80) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z515,Z4451,(R (R Z7449 u28 28) u80 80),Z515⟩,⟨Z1372,(R Z5335 u93 93),Z1372,Z1372⟩,⟨(R u36 Z2256 36),(R Z5739 u117 117),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3415,Z6588,Z3415,Z3415⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4745,(R (R Z7741 u28 28) u99 99),(R (R Z699 u80 80) u94 94)⟩,⟨(R u30 Z1620 30),Z5415,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2454,(R Z5853 u117 117),Z2454,Z2454⟩,⟨Z3675,Z6752,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,Z6776,(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4800,Z7771,(R u71 Z749 71)⟩,⟨Z1720,Z5437,Z1720,Z1720⟩,⟨(R u57 Z2515 57),(R Z5972 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3994 u93 93),(R (R Z6899 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z950 84),(R Z4888 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1952,(R (R Z5542 u93 93) u107 107),Z1952,Z1952⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6196 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4316 u93 93),Z7224,(R u65 Z421 65)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5022 u107 107),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u121 Z2117 121),(R Z5622 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),Z6428,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4587 u127 127),(R (R (R Z7486 u52 52) u80 80) u116 116),(R Z569 u28 28)⟩,⟨(R u84 Z1434 84),Z5367,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5778 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3473,(R Z6644 u99 99),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,Z6806,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4823 u93 93),(R Z7800 u99 99),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),(R Z5469 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2608 u116 116),Z6012,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4042,(R Z7018 u99 99),(R u7 Z305 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4947,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1975,(R Z5561 u93 93),Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z6244,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z465,(R Z4391 u93 93),Z7268,Z465⟩,⟨Z1228,(R Z5047 u117 117),Z1228,Z1228⟩,⟨Z2183,Z5640,Z2183,Z2183⟩,⟨Z3323,Z6484,Z3323,Z3323⟩⟩,⟨⟨(R Z598 u80 80),(R Z4636 u117 117),Z7602,(R Z598 u80 80)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5385 u107 107),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2388 126),(R Z5800 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,Z6698,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z6840 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4851,(R (R (R Z7832 u52 52) u99 99) u116 116),(R (R Z885 u20 20) u22 22)⟩,⟨(R u36 Z1833 36),(R Z5493 u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6068,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4095,(R (R Z7066 u52 52) u116 116),(R u71 Z329 71)⟩,⟨(R u86 Z1118 86),(R Z4966 u93 93),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u71 Z2018 71),(R (R Z5577 u93 93) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R Z6304 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z487,(R (R Z4420 u93 93) u127 127),(R (R Z7368 u52 52) u116 116),Z487⟩,⟨Z1328,Z5322,Z1328,Z1328⟩,⟨(R u36 Z2244 36),(R Z5717 u107 107),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3375,(R (R Z6544 u28 28) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z653,Z4703,(R (R Z7703 u52 52) u116 116),Z653⟩,⟨Z1577,Z5403,Z1577,Z1577⟩,⟨Z2423,(R Z5827 u127 127),Z2423,Z2423⟩,⟨Z3642,(R Z6733 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3885,(R (R Z6861 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 Z907 86),(R Z4870 u107 107),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1902,(R Z5514 u93 93),Z1902,Z1902⟩,⟨Z2827,Z6140,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z361 71),Z4285,(R Z7153 u99 99),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z4985,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2070,(R Z5604 u117 117),Z2070,Z2070⟩,⟨(R u57 Z3033 57),Z6356,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z540,(R Z4467 u127 127),(R Z7453 u80 80),Z540⟩,⟨Z1389,(R (R Z5339 u93 93) u127 127),Z1389,Z1389⟩,⟨(R u36 Z2260 36),(R Z5746 u127 127),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3424,Z6600,Z3424,Z3424⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4749,(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5420 u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2472,(R (R Z5859 u117 117) u127 127),Z2472,Z2472⟩,⟨Z3707,Z6756,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R (R Z6783 u28 28) u80 80),(R u1 Z18 1)⟩,⟨Z770,(R Z4809 u117 117),(R Z7779 u99 99),Z770⟩,⟨(R u36 Z1728 36),Z5441,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u121 Z2535 121),Z5984,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z270 u22 22),Z3998,(R Z6925 u99 99),(R Z270 u22 22)⟩,⟨(R u84 Z998 84),(R Z4894 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1956,(R Z5548 u93 93),Z1956,Z1956⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6206 u99 99),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z436,(R Z4334 u107 107),(R (R Z7250 u28 28) u99 99),Z436⟩,⟨(R u86 Z1210 86),(R Z5026 u107 107),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2136,Z5626,Z2136,Z2136⟩,⟨(R u126 Z3207 126),Z6440,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z575,(R Z4596 u107 107),(R Z7539 u99 99),Z575⟩,⟨(R u84 Z1438 84),Z5371,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2334,(R Z5783 u117 117),Z2334,Z2334⟩,⟨Z3495,Z6656,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,Z6813,(R u65 Z34 65)⟩,⟨(R u1 Z825 1),Z4828,Z7809,(R u1 Z825 1)⟩,⟨(R u36 Z1768 36),(R Z5473 u107 107),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2613,Z6020,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z316 7),Z4059,(R (R Z7032 u52 52) u116 116),(R u7 Z316 7)⟩,⟨Z1038,(R Z4951 u127 127),Z1038,Z1038⟩,⟨(R u7 Z1984 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z6260,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z472,(R Z4399 u93 93),(R Z7274 u99 99),Z472⟩,⟨(R u57 Z1248 57),(R (R Z5053 u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,(R Z5646 u127 127),Z2188,Z2188⟩,⟨Z3333,Z6500,Z3333,Z3333⟩⟩,⟨⟨Z615,Z4654,(R Z7613 u99 99),Z615⟩,⟨Z1553,(R (R Z5389 u107 107) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2394 126),(R Z5804 u107 107),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3564,(R (R Z6710 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z6844 u28 28),(R u65 Z66 65)⟩,⟨(R u86 (R u84 Z891 84) 86),Z4856,Z7843,(R u86 (R u84 Z891 84) 86)⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5498 u127 127),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6084,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4255,(R (R Z7075 u80 80) u99 99),(R u71 Z333 71)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z4971 u93 93),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u36 Z2035 36),(R (R Z5581 u93 93) u117 117),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6320 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z491,Z4431,(R (R (R Z7381 u52 52) u99 99) u116 116),Z491⟩,⟨(R Z1340 u94 94),(R Z5326 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2248,Z5725,Z2248,Z2248⟩,⟨Z3382,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u30 Z660 30),(R Z4716 u117 117),(R Z7713 u99 99),(R u30 Z660 30)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5407 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2429,(R Z5832 u117 117),Z2429,Z2429⟩,⟨Z3656,Z6742,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3935,(R (R (R Z6867 u52 52) u99 99) u116 116),(R u36 Z159 36)⟩,⟨Z917,(R (R Z4875 u107 107) u127 127),Z917,Z917⟩,⟨(R Z1922 u117 117),(R Z5518 u93 93),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2833,Z6152,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z367 71),Z4291,Z7163,(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),Z4989,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2078 u100 100),Z5610,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3059 121),Z6372,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4530,(R (R Z7461 u80 80) u99 99),(R Z545 u107 107)⟩,⟨Z1421,Z5344,Z1421,Z1421⟩,⟨Z2281,(R Z5755 u107 107),Z2281,Z2281⟩,⟨Z3433,Z6614,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z713 7),Z4786,(R (R Z7751 u28 28) u99 99),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),(R Z5424 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,Z5866,Z2481,Z2481⟩,⟨Z3713,Z6760,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R Z6787 u80 80),(R u65 Z22 65)⟩,⟨Z776,(R Z4815 u93 93),(R (R Z7789 u52 52) u116 116),Z776⟩,⟨Z1746,Z5456,Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R Z5992 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z288,(R Z4014 u107 107),(R (R Z6939 u80 80) u99 99),Z288⟩,⟨(R u84 Z1004 84),(R Z4938 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1962,(R (R Z5552 u93 93) u107 107),Z1962,Z1962⟩,⟨(R (R Z2925 u116 116) u128 128),Z6218,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z452,Z4351,(R (R (R Z7255 u28 28) u52 52) u116 116),Z452⟩,⟨(R u86 (R u84 Z1219 84) 86),Z5037,(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5632,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6452,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z582,(R Z4614 u107 107),(R (R (R Z7550 u52 52) u99 99) u116 116),Z582⟩,⟨(R u30 Z1449 30),Z5376,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2345,(R Z5790 u107 107),Z2345,Z2345⟩,⟨Z3503,(R (R Z6668 u52 52) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,Z6823,(R u1 Z38 1)⟩,⟨(R u65 Z843 65),Z4832,(R (R Z7815 u52 52) u116 116),(R u65 Z843 65)⟩,⟨(R u36 Z1819 36),(R Z5478 u107 107),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2634 u52 52),Z6036,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4069,(R Z7046 u99 99),(R u71 Z320 71)⟩,⟨Z1049,Z4956,Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z5569 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6272,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z479,(R (R Z4407 u93 93) u117 117),Z7287,Z479⟩,⟨(R u121 Z1270 121),(R Z5313 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z5650,Z2207,Z2207⟩,⟨Z3341,Z6516,Z3341,Z3341⟩⟩,⟨⟨Z629,Z4668,(R (R Z7625 u52 52) u116 116),Z629⟩,⟨Z1560,Z5395,Z1560,Z1560⟩,⟨Z2406,(R (R Z5815 u107 107) u127 127),Z2406,Z2406⟩,⟨Z3575,Z6718,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z6848,(R u65 Z70 65)⟩,⟨(R u86 Z897 86),Z4862,(R (R Z7849 u52 52) u116 116),(R u86 Z897 86)⟩,⟨Z1879,(R Z5503 u117 117),Z1879,Z1879⟩,⟨(R u126 Z2809 126),Z6104,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4263,(R (R Z7130 u28 28) u99 99),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R (R Z4975 u93 93) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2044,(R (R Z5585 u93 93) u127 127),Z2044,Z2044⟩,⟨(R u57 Z3019 57),(R Z6332 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z499,Z4445,(R (R Z7444 u28 28) u80 80),Z499⟩,⟨(R Z1362 u28 28),(R (R Z5331 u93 93) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2252,Z5732,Z2252,Z2252⟩,⟨Z3388,(R Z6576 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R Z674 u46 46),Z4738,(R Z7737 u28 28),(R Z674 u46 46)⟩,⟨Z1606,(R Z5411 u127 127),Z1606,Z1606⟩,⟨(R (R Z2450 u107 107) u127 127),Z5840,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3670,(R (R Z6746 u52 52) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3975,Z6875,(R Z189 u100 100)⟩,⟨(R Z938 u20 20),(R Z4879 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,(R (R Z5533 u93 93) u107 107),Z1928,Z1928⟩,⟨Z2839,(R (R Z6164 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u1 Z389 1),(R Z4298 u117 117),Z7184,(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z5008 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2082 u100 100),Z5614,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6394 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z550,(R Z4554 u107 107),(R (R (R Z7466 u52 52) u80 80) u116 116),Z550⟩,⟨Z1426,(R Z5348 u117 117),Z1426,Z1426⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5759 u107 107),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3443,(R (R Z6624 u52 52) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),Z4792,(R Z7759 u28 28),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5428 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u128 128),(R (R Z5871 u117 117) u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3719,(R Z6764 u80 80),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,(R Z6772 u99 99),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),Z4797,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u71 Z745 71)⟩,⟨Z1712,(R Z5434 u107 107),Z1712,Z1712⟩,⟨Z2507,Z5964,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3988,(R (R Z6883 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z945 84),(R Z4885 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5539 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6184,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4308,(R Z7199 u80 80),(R u1 Z402 1)⟩,⟨Z1182,Z5018,Z1182,Z1182⟩,⟨(R u57 Z2097 57),(R Z5619 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3120 u128 128),Z6416,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z559,Z4582,(R (R (R Z7481 u52 52) u80 80) u116 116),Z559⟩,⟨(R u84 Z1431 84),(R Z5364 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2295,Z5772,Z2295,Z2295⟩,⟨Z3470,(R Z6638 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,Z6800,(R u65 Z27 65)⟩,⟨Z783,(R Z4820 u93 93),(R (R Z7796 u52 52) u116 116),Z783⟩,⟨(R Z1759 u100 100),(R Z5464 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6004 u99 99),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u86 Z293 86),Z4030,(R (R Z7007 u52 52) u116 116),(R u86 Z293 86)⟩,⟨(R u84 Z1017 84),Z4944,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1969,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2939 57),Z6232,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z459,(R Z4379 u93 93),(R (R Z7263 u52 52) u116 116),Z459⟩,⟨(R u86 Z1224 86),Z5042,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2175,(R Z5637 u127 127),Z2175,Z2175⟩,⟨Z3320,Z6472,Z3320,Z3320⟩⟩,⟨⟨(R Z593 u80 80),Z4630,(R Z7594 u28 28),(R Z593 u80 80)⟩,⟨(R Z1473 u61 61),(R Z5381 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2382 126),(R Z5796 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,Z6688,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,Z6835,(R u1 Z43 1)⟩,⟨Z864,(R Z4837 u127 127),(R Z7827 u99 99),Z864⟩,⟨(R u36 Z1827 36),(R Z5487 u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2661 u116 116),Z6056,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4092,Z7059,(R u71 Z326 71)⟩,⟨(R u86 Z1108 86),(R Z4962 u117 117),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u71 Z2007 71),(R Z5574 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),Z6292,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z484,(R (R Z4417 u93 93) u127 127),(R (R (R Z7305 u52 52) u80 80) u116 116),Z484⟩,⟨(R u30 Z1305 30),Z5319,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2214,Z5712,Z2214,Z2214⟩,⟨Z3357,Z6532,Z3357,Z3357⟩⟩,⟨⟨(R Z650 u93 93),(R Z4691 u127 127),(R (R (R Z7671 u52 52) u99 99) u116 116),(R Z650 u93 93)⟩,⟨Z1571,Z5400,Z1571,Z1571⟩,⟨Z2413,Z5820,Z2413,Z2413⟩,⟨Z3611,(R (R Z6729 u52 52) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,Z6857,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R Z4867 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1895,(R Z5511 u93 93),Z1895,Z1895⟩,⟨(R u126 (R u86 Z2818 86) 126),Z6128,(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4278 u107 107),(R Z7145 u99 99),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z4981,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2054,Z5601,Z2054,Z2054⟩,⟨(R u57 Z3030 57),(R (R (R Z6344 u52 52) u80 80) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z518,(R Z4453 u117 117),(R (R Z7450 u28 28) u80 80),Z518⟩,⟨Z1373,(R (R Z5336 u93 93) u117 117),Z1373,Z1373⟩,⟨(R u36 Z2257 36),Z5740,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3417,Z6592,Z3417,Z3417⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4746,(R Z7743 u28 28),(R (R Z701 u80 80) u94 94)⟩,⟨Z1637,(R Z5416 u127 127),Z1637,Z1637⟩,⟨Z2459,Z5854,Z2459,Z2459⟩,⟨Z3677,Z6753,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R (R Z6777 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z4803,Z7772,(R u71 Z751 71)⟩,⟨(R u36 Z1723 36),Z5438,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2518 57),Z5976,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z247,(R Z3995 u93 93),(R Z6907 u28 28),Z247⟩,⟨(R u84 Z952 84),Z4889,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1953,(R Z5544 u93 93),Z1953,Z1953⟩,⟨Z2878,Z6200,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z424 65),Z4319,Z7244,(R u65 Z424 65)⟩,⟨(R Z1206 u22 22),(R Z5023 u107 107),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u121 Z2119 121),(R Z5623 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),Z6432,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4590 u107 107),(R (R (R Z7488 u52 52) u80 80) u116 116),(R Z570 u28 28)⟩,⟨(R u84 Z1435 84),Z5368,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5779 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3488,(R (R (R Z6646 u52 52) u99 99) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,Z6807,(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z4824 u93 93),(R (R (R Z7801 u52 52) u99 99) u116 116),(R u1 Z817 1)⟩,⟨Z1763,Z5470,Z1763,Z1763⟩,⟨(R Z2610 u116 116),Z6014,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4045 u127 127),(R (R (R Z7020 u52 52) u99 99) u116 116),(R u7 Z306 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4948 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1976,(R (R Z5562 u93 93) u117 117),Z1976,Z1976⟩,⟨(R u57 Z2946 57),Z6248,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z467,(R Z4392 u93 93),Z7269,Z467⟩,⟨Z1235,Z5048,Z1235,Z1235⟩,⟨Z2185,(R Z5642 u127 127),Z2185,Z2185⟩,⟨Z3325,(R (R Z6488 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z599,Z4644,(R (R Z7603 u52 52) u116 116),Z599⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5386 u107 107) u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2390 126),(R (R Z5801 u107 107) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,Z6700,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R (R Z6841 u28 28) u99 99),(R u65 Z63 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z4852,(R (R Z7835 u52 52) u116 116),(R (R Z886 u20 20) u22 22)⟩,⟨(R u36 Z1836 36),Z5494,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2665 u99 99),(R Z6074 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z330 71),Z4103,(R (R Z7072 u28 28) u80 80),(R u71 Z330 71)⟩,⟨(R u86 Z1121 86),(R Z4968 u93 93),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u71 Z2019 71),(R Z5578 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z6308 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z488,Z4425,Z7372,Z488⟩,⟨(R Z1336 u94 94),(R Z5323 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2245,(R Z5719 u107 107),Z2245,Z2245⟩,⟨Z3376,(R Z6548 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4706 u127 127),(R Z7705 u99 99),Z654⟩,⟨Z1584,(R Z5404 u117 117),Z1584,Z1584⟩,⟨Z2425,(R Z5828 u117 117),Z2425,Z2425⟩,⟨Z3644,(R Z6738 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,(R Z6864 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u86 Z908 86),(R (R Z4872 u107 107) u117 117),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1919,(R Z5515 u93 93),Z1919,Z1919⟩,⟨Z2828,(R Z6142 u99 99),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z363 71),Z4286,(R Z7154 u99 99),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z4986,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,Z5605,Z2072,Z2072⟩,⟨(R u57 Z3034 57),Z6360,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4468 u127 127),(R Z7457 u80 80),(R Z541 u107 107)⟩,⟨Z1390,Z5341,Z1390,Z1390⟩,⟨Z2261,(R (R Z5749 u117 117) u127 127),Z2261,Z2261⟩,⟨Z3425,(R Z6602 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z4750 u127 127),(R (R Z7748 u28 28) u99 99),Z705⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5421 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5861 u127 127),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3708,(R Z6757 u99 99),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R Z6784 u80 80),(R u65 Z19 65)⟩,⟨Z771,Z4811,(R (R (R Z7780 u52 52) u99 99) u116 116),Z771⟩,⟨Z1729,(R Z5442 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z5986,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z271 u22 22),Z4005,(R (R Z6930 u52 52) u116 116),(R Z271 u22 22)⟩,⟨(R u84 Z999 84),(R Z4897 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,(R Z5549 u93 93),Z1957,Z1957⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6208 u99 99),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,Z4342,(R Z7252 u28 28),Z440⟩,⟨(R u86 Z1212 86),(R Z5027 u107 107),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5627,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z6442 u52 52) u116 116),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z576,(R Z4600 u107 107),Z7541,Z576⟩,⟨Z1439,(R Z5372 u127 127),Z1439,Z1439⟩,⟨Z2336,(R (R Z5785 u117 117) u127 127),Z2336,Z2336⟩,⟨Z3498,Z6660,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3808,Z6815,Z35⟩,⟨(R u1 Z827 1),(R Z4829 u107 107),(R (R Z7810 u52 52) u116 116),(R u1 Z827 1)⟩,⟨(R u36 Z1770 36),(R Z5475 u107 107),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2629,(R (R Z6022 u52 52) u116 116),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z317 7),(R Z4065 u93 93),(R (R Z7034 u52 52) u116 116),(R u7 Z317 7)⟩,⟨(R Z1044 u22 22),(R Z4952 u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1986 7),(R Z5566 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6264,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z473,(R Z4403 u93 93),(R Z7275 u99 99),Z473⟩,⟨(R u57 Z1250 57),Z5054,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2194,(R Z5647 u117 117),Z2194,Z2194⟩,⟨Z3335,Z6504,Z3335,Z3335⟩⟩,⟨⟨Z620,Z4655,(R (R (R Z7616 u52 52) u99 99) u116 116),Z620⟩,⟨Z1554,Z5391,Z1554,Z1554⟩,⟨Z2401,(R (R Z5806 u107 107) u127 127),Z2401,Z2401⟩,⟨Z3570,(R (R Z6712 u52 52) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R Z6845 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z892 84),(R Z4858 u127 127),(R (R Z7844 u52 52) u116 116),(R u84 Z892 84)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5499 u117 117),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6092,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4256,(R Z7078 u80 80),Z334⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z4972 u93 93),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u36 Z2036 36),(R (R Z5582 u93 93) u117 117),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6322 u80 80) u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z492,(R Z4434 u107 107),(R (R (R Z7409 u52 52) u80 80) u116 116),Z492⟩,⟨Z1341,(R Z5327 u93 93),Z1341,Z1341⟩,⟨Z2249,Z5727,Z2249,Z2249⟩,⟨Z3384,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z663,Z4735,(R (R Z7725 u52 52) u116 116),Z663⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5408 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2431,(R (R Z5834 u117 117) u127 127),Z2431,Z2431⟩,⟨Z3658,Z6743,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3939 u107 107),Z6869,(R Z162 u20 20)⟩,⟨Z928,Z4876,Z928,Z928⟩,⟨(R Z1923 u117 117),(R Z5519 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2834,Z6154,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z370 71),Z4292,(R (R Z7165 u52 52) u116 116),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R Z4990 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2079 u100 100),Z5611,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3071,(R Z6376 u99 99),Z3071,Z3071⟩⟩,⟨⟨Z546,Z4533,(R Z7463 u80 80),Z546⟩,⟨(R u84 Z1422 84),Z5345,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2284,(R Z5756 u107 107),Z2284,Z2284⟩,⟨Z3437,Z6616,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z714 7),Z4788,(R (R (R (R Z7752 u28 28) u52 52) u99 99) u116 116),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5425 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,(R Z5867 u127 127),Z2482,Z2482⟩,⟨Z3715,Z6761,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3775,(R Z6788 u80 80),(R u65 Z23 65)⟩,⟨Z777,(R Z4816 u93 93),Z7791,Z777⟩,⟨Z1755,Z5459,Z1755,Z1755⟩,⟨Z2560,Z5996,Z2560,Z2560⟩⟩,⟨⟨(R u86 Z289 86),(R Z4015 u107 107),(R Z6943 u80 80),(R u86 Z289 86)⟩,⟨(R u84 Z1007 84),Z4939,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1963,(R (R Z5553 u93 93) u107 107),Z1963,Z1963⟩,⟨(R (R Z2926 u116 116) u128 128),Z6220,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z453,(R Z4368 u127 127),(R Z7256 u28 28),Z453⟩,⟨(R u86 (R u84 Z1220 84) 86),(R Z5038 u117 117),(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,⟨Z2164,Z5633,Z2164,Z2164⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6456 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z586,(R (R Z4618 u107 107) u127 127),(R (R Z7559 u52 52) u116 116),Z586⟩,⟨(R u30 Z1450 30),Z5377,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2346,(R (R Z5792 u107 107) u117 117),Z2346,Z2346⟩,⟨Z3505,Z6672,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,Z6831,(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z4833,(R (R Z7817 u52 52) u116 116),(R u65 Z849 65)⟩,⟨(R u36 Z1820 36),(R Z5479 u107 107),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2635 u52 52),Z6040,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4071,Z7048,(R u71 Z321 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4957 u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5570 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6276,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z480,(R (R Z4408 u93 93) u117 117),(R (R Z7288 u52 52) u116 116),Z480⟩,⟨(R u121 Z1271 121),Z5314,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2209,(R Z5651 u127 127),Z2209,Z2209⟩,⟨Z3351,Z6518,Z3351,Z3351⟩⟩,⟨⟨Z632,Z4675,Z7627,Z632⟩,⟨Z1564,(R Z5396 u127 127),Z1564,Z1564⟩,⟨Z2407,(R (R Z5816 u107 107) u127 127),Z2407,Z2407⟩,⟨Z3579,Z6720,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,Z6851,(R u65 Z71 65)⟩,⟨Z899,Z4863,(R (R Z7852 u52 52) u116 116),Z899⟩,⟨Z1885,(R (R Z5505 u117 117) u127 127),Z1885,Z1885⟩,⟨(R u126 Z2812 126),Z6108,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4271,(R Z7132 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R Z4976 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2045,(R (R Z5586 u93 93) u127 127),Z2045,Z2045⟩,⟨(R u57 Z3020 57),(R Z6334 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z503,Z4447,(R (R Z7445 u28 28) u80 80),Z503⟩,⟨(R Z1364 u28 28),(R Z5332 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2253 36),Z5733,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3390,Z6580,Z3390,Z3390⟩⟩,⟨⟨Z683,Z4740,(R Z7738 u28 28),Z683⟩,⟨(R u30 Z1608 30),(R Z5412 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2451 u127 127),(R Z5842 u127 127),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3671,Z6748,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3976,(R (R Z6876 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),Z4880,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,(R Z5534 u93 93),Z1937,Z1937⟩,⟨Z2840,Z6168,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z392 1),(R Z4299 u117 117),(R (R Z7192 u28 28) u80 80),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5009,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z5615,Z2083,Z2083⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6400,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R Z4555 u107 107),(R (R Z7469 u80 80) u99 99),Z551⟩,⟨Z1427,Z5349,Z1427,Z1427⟩,⟨(R Z2291 u107 107),(R (R Z5760 u107 107) u127 127),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3445,Z6628,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),Z4793,(R Z7760 u28 28),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5429 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5872 u127 127),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3721,Z6766,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z6774,(R u1 Z7 1)⟩,⟨(R u71 Z746 71),(R Z4798 u127 127),(R Z7767 u28 28),(R u71 Z746 71)⟩,⟨(R u36 Z1714 36),Z5435,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u57 Z2509 57),Z5968,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3990,Z6892,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z947 84),Z4886,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5540 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6188,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4309 u127 127),(R (R (R Z7200 u52 52) u80 80) u116 116),(R u65 Z415 65)⟩,⟨Z1202,Z5019,Z1202,Z1202⟩,⟨(R u57 Z2099 57),(R Z5620 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6420,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z561,Z4584,(R Z7483 u80 80),Z561⟩,⟨Z1432,Z5365,Z1432,Z1432⟩,⟨Z2310,(R Z5773 u127 127),Z2310,Z2310⟩,⟨Z3471,(R Z6640 u99 99),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z6802,(R u65 Z28 65)⟩,⟨Z784,(R Z4821 u93 93),(R Z7798 u99 99),Z784⟩,⟨(R Z1760 u100 100),Z5467,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2605,Z6006,Z2605,Z2605⟩⟩,⟨⟨Z295,Z4031,Z7012,Z295⟩,⟨(R (R u84 Z1018 84) u116 116),Z4945,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1971,(R Z5559 u93 93),Z1971,Z1971⟩,⟨(R u57 Z2940 57),(R Z6236 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z461,(R Z4383 u93 93),(R Z7265 u99 99),Z461⟩,⟨(R u84 Z1225 84),(R Z5043 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2177,Z5638,Z2177,Z2177⟩,⟨Z3321,Z6476,Z3321,Z3321⟩⟩,⟨⟨(R Z594 u80 80),Z4631,(R (R (R Z7595 u28 28) u52 52) u116 116),(R Z594 u80 80)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5383 u107 107),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2384 126),(R Z5797 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,Z6690,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R (R Z6837 u52 52) u116 116),(R u1 Z44 1)⟩,⟨Z873,Z4849,(R (R (R Z7828 u52 52) u99 99) u116 116),Z873⟩,⟨(R u36 Z1829 36),Z5488,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6060,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4093,(R Z7061 u99 99),(R u71 Z327 71)⟩,⟨(R u86 Z1109 86),Z4963,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u71 Z2012 71),(R Z5575 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),(R Z6296 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z485,(R (R Z4418 u93 93) u127 127),(R (R Z7355 u28 28) u99 99),Z485⟩,⟨(R (R Z1312 u28 28) u58 58),Z5320,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2242,(R Z5713 u117 117),Z2242,Z2242⟩,⟨Z3372,(R Z6536 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z651 u93 93),(R Z4695 u117 117),(R (R Z7683 u52 52) u116 116),(R Z651 u93 93)⟩,⟨Z1572,Z5401,Z1572,Z1572⟩,⟨Z2418,Z5821,Z2418,Z2418⟩,⟨Z3613,Z6731,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,Z6859,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z905 84),(R Z4868 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,(R (R Z5512 u93 93) u107 107),Z1897,Z1897⟩,⟨Z2825,Z6136,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z343 7),(R Z4279 u107 107),Z7148,(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),(R Z4982 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2059,Z5602,Z2059,Z2059⟩,⟨(R u57 Z3031 57),(R Z6348 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z519,(R Z4455 u117 117),(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),Z519⟩,⟨Z1375,(R Z5337 u93 93),Z1375,Z1375⟩,⟨Z2258,Z5741,Z2258,Z2258⟩,⟨Z3418,(R (R Z6594 u52 52) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4747 u117 117),(R Z7744 u28 28),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5417 u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2461,(R Z5856 u127 127),Z2461,Z2461⟩,⟨Z3689,(R Z6754 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R Z6780 u80 80),(R u1 Z16 1)⟩,⟨(R Z754 u80 80),(R Z4804 u107 107),(R (R Z7774 u52 52) u116 116),(R Z754 u80 80)⟩,⟨(R u36 Z1724 36),(R Z5439 u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2524 57),Z5978,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3996 u93 93),(R (R Z6915 u52 52) u116 116),(R Z268 u22 22)⟩,⟨Z969,Z4891,Z969,Z969⟩,⟨Z1954,(R Z5545 u93 93),Z1954,Z1954⟩,⟨Z2888,Z6202,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),Z4320,(R Z7248 u28 28),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),(R Z5024 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z5624 u107 107) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6434,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4594 u107 107),Z7531,(R Z571 u28 28)⟩,⟨Z1436,(R Z5369 u117 117),Z1436,Z1436⟩,⟨(R (R Z2320 u46 46) u61 61),Z5780,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,(R (R (R Z6648 u52 52) u99 99) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,Z6810,(R u65 Z32 65)⟩,⟨(R u1 Z819 1),(R (R Z4825 u93 93) u127 127),Z7803,(R u1 Z819 1)⟩,⟨(R Z1764 u100 100),Z5471,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2611,Z6016,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z309 7),(R Z4046 u127 127),(R (R Z7029 u52 52) u116 116),(R u7 Z309 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4949,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1977,(R Z5563 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z6252,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z469,(R Z4396 u93 93),(R (R Z7270 u52 52) u116 116),Z469⟩,⟨(R u57 Z1239 57),(R Z5050 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,(R Z5643 u117 117),Z2186,Z2186⟩,⟨Z3326,Z6492,Z3326,Z3326⟩⟩,⟨⟨Z606,(R Z4646 u127 127),Z7607,Z606⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5387 u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2391 126),(R Z5802 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,(R (R Z6704 u52 52) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R Z6842 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4853,Z7837,(R (R Z887 u20 20) u22 22)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5495 u117 117),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2731,(R Z6076 u99 99),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z331 71),(R Z4105 u117 117),(R Z7073 u80 80),(R u71 Z331 71)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z4969 u93 93),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u71 Z2023 71),(R Z5579 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z489,Z4427,Z7373,Z489⟩,⟨(R Z1337 u94 94),Z5324,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2246,(R Z5720 u107 107),Z2246,Z2246⟩,⟨Z3378,(R Z6552 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u30 Z655 30),(R Z4707 u127 127),Z7707,(R u30 Z655 30)⟩,⟨(R Z1600 u93 93),Z5405,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2426,Z5829,Z2426,Z2426⟩,⟨Z3645,Z6740,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3923,(R Z6865 u99 99),Z141⟩,⟨(R u86 Z909 86),(R Z4873 u107 107),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R Z1920 u117 117),(R Z5516 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2829,(R Z6144 u99 99),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z364 71),Z4287,(R (R (R Z7156 u52 52) u99 99) u116 116),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z4987 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2076,(R Z5607 u127 127),Z2076,Z2076⟩,⟨(R u121 Z3046 121),(R Z6364 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4514,(R Z7458 u80 80),(R Z543 u107 107)⟩,⟨Z1391,Z5342,Z1391,Z1391⟩,⟨(R u36 Z2262 36),(R Z5753 u107 107),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3427,(R Z6604 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),Z4784,(R (R Z7749 u28 28) u99 99),(R u7 Z707 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5422 u93 93) u107 107),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5863 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3710,Z6758,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R Z6785 u80 80),(R u65 Z20 65)⟩,⟨Z774,(R Z4812 u127 127),(R (R Z7785 u52 52) u116 116),Z774⟩,⟨Z1743,Z5454,Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z5988,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z272 u22 22),Z4006,(R Z6935 u80 80),(R Z272 u22 22)⟩,⟨(R u84 Z1001 84),Z4901,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1960,(R (R Z5550 u93 93) u127 127),Z1960,Z1960⟩,⟨Z2914,Z6212,Z2914,Z2914⟩⟩,⟨⟨Z443,Z4347,(R Z7253 u28 28),Z443⟩,⟨(R u84 Z1215 84),(R Z5035 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5629,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3231,(R (R Z6444 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z580,(R Z4602 u107 107),(R Z7547 u99 99),Z580⟩,⟨(R u84 Z1440 84),(R Z5373 u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2342,(R Z5787 u127 127),Z2342,Z2342⟩,⟨Z3500,Z6664,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R (R Z6816 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R u1 Z828 1),Z4830,Z7812,(R u1 Z828 1)⟩,⟨(R u36 Z1773 36),(R Z5476 u107 107),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2632,(R (R Z6024 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),(R Z4067 u93 93),(R Z7038 u80 80),(R u71 Z318 71)⟩,⟨(R Z1046 u22 22),Z4953,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1987 7),(R Z5567 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),(R Z6266 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z476,(R Z4404 u93 93),(R (R (R Z7276 u52 52) u99 99) u116 116),Z476⟩,⟨(R u57 Z1251 57),(R Z5055 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2196,(R Z5648 u117 117),Z2196,Z2196⟩,⟨Z3337,(R Z6508 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z621,Z4666,Z7618,Z621⟩,⟨Z1557,(R Z5393 u117 117),Z1557,Z1557⟩,⟨Z2402,(R (R Z5807 u107 107) u117 117),Z2402,Z2402⟩,⟨Z3572,Z6715,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R (R (R Z6846 u28 28) u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u84 Z894 84),(R Z4859 u107 107),(R (R Z7846 u52 52) u116 116),(R u84 Z894 84)⟩,⟨Z1871,Z5500,Z1871,Z1871⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6094 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4259 u93 93),(R (R (R Z7080 u52 52) u80 80) u116 116),(R u7 Z335 7)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z4973 u93 93),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u36 Z2041 36),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6324 u80 80) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z493,(R Z4435 u107 107),(R (R (R Z7421 u52 52) u80 80) u116 116),Z493⟩,⟨Z1355,(R Z5329 u93 93),Z1355,Z1355⟩,⟨(R u36 Z2250 36),(R Z5728 u117 117),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3385,(R Z6568 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u30 Z664 30),Z4736,(R (R Z7728 u52 52) u116 116),(R u30 Z664 30)⟩,⟨(R Z1604 u127 127),Z5409,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5836 u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3661,Z6744,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3955,(R (R Z6872 u52 52) u116 116),(R u84 Z179 84)⟩,⟨Z932,Z4877,Z932,Z932⟩,⟨Z1924,(R (R Z5520 u93 93) u127 127),Z1924,Z1924⟩,⟨Z2836,Z6156,Z2836,Z2836⟩⟩,⟨⟨(R Z386 u80 80),Z4295,(R (R Z7168 u52 52) u116 116),(R Z386 u80 80)⟩,⟨(R u71 Z1167 71),(R Z5003 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2080,Z5612,Z2080,Z2080⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6380,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4535,(R Z7464 u80 80),Z547⟩,⟨Z1423,Z5346,Z1423,Z1423⟩,⟨Z2287,(R (R Z5757 u107 107) u117 117),Z2287,Z2287⟩,⟨Z3439,Z6620,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z716 7),Z4789,(R Z7754 u28 28),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5426 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2485,(R Z5868 u127 127),Z2485,Z2485⟩,⟨Z3716,(R (R Z6762 u52 52) u116 116),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3776,(R Z6789 u80 80),(R u65 Z24 65)⟩,⟨Z779,(R (R Z4817 u93 93) u107 107),(R (R Z7792 u52 52) u116 116),Z779⟩,⟨Z1756,(R Z5460 u117 117),Z1756,Z1756⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5998,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u86 Z290 86),Z4019,(R (R (R Z6944 u52 52) u80 80) u116 116),(R u86 Z290 86)⟩,⟨(R u84 Z1008 84),Z4941,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1965,(R (R Z5554 u93 93) u107 107),Z1965,Z1965⟩,⟨(R Z2928 u128 128),Z6224,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z454,(R Z4369 u93 93),(R Z7258 u99 99),Z454⟩,⟨(R u86 (R u84 Z1221 84) 86),Z5039,(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨Z2166,(R Z5634 u117 117),Z2166,Z2166⟩,⟨Z3317,Z6460,Z3317,Z3317⟩⟩,⟨⟨Z587,(R (R Z4619 u107 107) u127 127),(R (R Z7562 u52 52) u116 116),Z587⟩,⟨(R u30 Z1455 30),(R Z5378 u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2347,(R Z5793 u107 107),Z2347,Z2347⟩,⟨Z3517,Z6680,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R Z6832 u99 99),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),(R Z4834 u117 117),(R Z7823 u99 99),(R u65 Z854 65)⟩,⟨(R u36 Z1822 36),(R (R Z5480 u107 107) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2637 u52 52),(R Z6044 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z4083,Z7049,(R u71 Z322 71)⟩,⟨(R u86 Z1103 86),Z4959,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u7 Z1995 7),(R (R Z5571 u93 93) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6280,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z481,(R Z4411 u93 93),(R (R Z7290 u52 52) u116 116),Z481⟩,⟨(R Z1282 u93 93),Z5316,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2210,(R Z5652 u127 127),Z2210,Z2210⟩,⟨Z3352,Z6524,Z3352,Z3352⟩⟩,⟨⟨(R Z646 u93 93),(R Z4679 u117 117),(R (R Z7628 u52 52) u116 116),(R Z646 u93 93)⟩,⟨Z1566,Z5397,Z1566,Z1566⟩,⟨Z2408,Z5817,Z2408,Z2408⟩,⟨Z3591,Z6723,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z6852,Z88⟩,⟨(R u86 (R u84 Z901 84) 86),(R Z4864 u117 117),(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨Z1888,(R Z5507 u127 127),Z1888,Z1888⟩,⟨(R u126 (R u86 Z2813 86) 126),(R Z6112 u80 80),(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4273,(R Z7133 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z4977 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2047 36),Z5598,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3021 57),(R Z6336 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z509,Z4448,(R (R (R Z7446 u28 28) u80 80) u99 99),Z509⟩,⟨(R Z1365 u28 28),(R Z5333 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2254,Z5736,Z2254,Z2254⟩,⟨Z3412,Z6584,Z3412,Z3412⟩⟩,⟨⟨Z687,Z4741,(R (R (R Z7739 u28 28) u52 52) u116 116),Z687⟩,⟨(R u30 Z1609 30),(R Z5413 u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2452 u107 107) u127 127),Z5850,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3672,(R Z6749 u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3985,Z6878,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z941 u20 20),(R Z4882 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5535 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2842,Z6172,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z395 1),(R Z4300 u117 117),(R Z7193 u80 80),(R u1 Z395 1)⟩,⟨(R u71 Z1174 71),(R Z5012 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),(R Z5616 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3107,Z6404,Z3107,Z3107⟩⟩,⟨⟨Z553,Z4562,(R (R Z7470 u80 80) u99 99),Z553⟩,⟨(R u84 Z1428 84),Z5350,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2292 u100 100) u107 107),Z5768,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3452,(R Z6632 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z723 7),Z4794,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R (R Z5430 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5956,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3722,(R Z6769 u28 28),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36522 ok36522)
