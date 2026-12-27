import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s35314 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1523770) (lf 155653) (lf 155653)) (node (lf 58827026571307) (lf 1130511269347491872) (lf 58827026571307) (lf 58827026571307)) (node (lf 1486237360290619458) (lf 8781695091172493295628) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 2056379) (lf 7305766430581369323562) (lf 2056379) (lf 2056379))) (node (node (lf 1812127763) (lf 8412553067204515938358) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 138004280049768) (lf 12819226795) (lf 12819226795)) (node (lf 1540282755110715414) (lf 7453223278585886048278) (lf 1540282755110715414) (lf 1540282755110715414)) (node (lf 3277089) (lf 8560172060188781084734) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 119860995244116) (lf 50031738740763) (lf 50031738740763)) (node (lf 136352328261814) (lf 828750301493461000) (lf 136352328261814) (lf 136352328261814)) (node (lf 8634112179769926238370) (lf 8191264180520473935898) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3359067)) (node (node (lf 10671579287) (lf 1130507969470382092) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305118368) (lf 7969660049559096819724) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1126030764498763946) (lf 882806693040783396) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 136349911810076))) (node (node (node (lf 2483101701) (lf 1785946) (lf 2483101701) (lf 2483101701)) (node (lf 129205167055019) (lf 1130511269615927332) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832672909) (lf 7453223277486374420500) (lf 14832672909) (lf 14832672909)) (node (lf 3195139) (lf 909828291610361904) (lf 3195139) (lf 3195139))) (node (node (lf 5704491029) (lf 126456051843126) (lf 5704491029) (lf 5704491029)) (node (lf 12953460909) (lf 1103500669115629636) (lf 12953460909) (lf 12953460909)) (node (lf 12765561280206010400794) (lf 855785094336987158) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3391789) (lf 8191327254005001420868) (lf 3391789) (lf 3391789))) (node (node (lf 981871590655615122) (lf 8634103167064992415834) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9224227824150620029082) (lf 6494019600652427411464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099004218327990436) (lf 7453250305681208459296) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359083)) (node (node (lf 1335331) (lf 134702523645972) (lf 1335331) (lf 1335331)) (node (lf 13624729795) (lf 828750301761896460) (lf 13624729795) (lf 13624729795)) (node (lf 131407344877742) (lf 8191246171619522560036) (lf 131407344877742) (lf 131407344877742)) (lf 8043618171436002656284))) (node (node (node (lf 13221666949) (lf 8486322023603420708908) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786243596) (lf 1130525563401519142) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 7231979442191768993812) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 8560262124484747264048) (lf 3260681) (lf 3260681))) (node (node (lf 100066162565266) (lf 116560715481146) (lf 100066162565266) (lf 100066162565266)) (node (lf 20669825044) (lf 1130534361910591562) (lf 20669825044) (lf 20669825044)) (node (lf 1567303803656110108) (lf 8191264178321450680342) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3522871)) (node (node (lf 103914654638235) (lf 1130491476527284232) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362592311) (lf 7305766411889671651336) (lf 4362592311) (lf 4362592311)) (node (lf 135805324288199) (lf 7969876233336327274528) (lf 135805324288199) (lf 135805324288199)) (lf 3539315)) (node (node (lf 8338730055520019054755) (lf 1130507970141470742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276495052932) (lf 7453250294686092181516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023651) (lf 891813892429758502) (lf 2023651) (lf 2023651)) (lf 8486484144393913319452))) (node (node (node (lf 253969) (lf 119858310889516) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1130507971886301232) (lf 1433647) (lf 1433647)) (node (lf 119311307530389) (lf 8781650059574266019860) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162391) (lf 1071964475802632260) (lf 3162391) (lf 3162391))) (node (node (lf 14564139157) (lf 9150639005135377612858) (lf 14564139157) (lf 14564139157)) (node (lf 135802102669463) (lf 5903624711100845686792) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967062686) (lf 828753601236353050) (lf 14967062686) (lf 14967062686)) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 1130522262853320712) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 860289795624386718) (lf 8191327221019652587528) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15638257893) (lf 6272640672762163413028) (lf 15638257893) (lf 15638257893)) (lf 3506557)) (node (node (lf 30239724199971) (lf 1130507970409906202) (lf 30239724199971) (lf 30239724199971)) (node (lf 5973270597) (lf 8781505939988143390732) (lf 5973270597) (lf 5973270597)) (node (lf 136356019617974) (lf 8781541983078813581350) (lf 136356019617974) (lf 136356019617974)) (lf 125355869110316)))) (node (node (node (node (lf 548899) (lf 116561118134336) (lf 548899) (lf 548899)) (node (lf 58827831861283) (lf 1103500666699710496) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698504387) (lf 828747003763834900) (lf 14698504387) (lf 14698504387)) (node (lf 2056381) (lf 7453367404769078444074) (lf 2056381) (lf 2056381))) (node (node (lf 10134659219) (lf 7822284278442500816950) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 1130512370872401982) (lf 16040583343) (lf 16040583343)) (node (lf 991321) (lf 7010510428015306260502) (lf 991321) (lf 991321)) (node (lf 3162407) (lf 8560181067388035842110) (lf 3162407) (lf 3162407))) (node (node (lf 10404369013426501156891) (lf 126458065109076) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 32439015923739) (lf 7969714090555602108424) (lf 32439015923739) (lf 32439015923739)) (node (lf 59930430971973) (lf 6125057710773940551712) (lf 59930430971973) (lf 59930430971973)) (lf 3318163)) (node (node (lf 14966579351) (lf 1103500665357533196) (lf 14966579351) (lf 14966579351)) (node (lf 1597507) (lf 5903633720499123699724) (lf 1597507) (lf 1597507)) (node (lf 7315742765) (lf 999900283352629284) (lf 7315742765) (lf 7315742765)) (lf 94568469331996))) (node (node (node (lf 4630618117) (lf 1867876) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064430763) (lf 1130525563267301412) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7449731147) (lf 7231889370199221420052) (lf 7449731147) (lf 7449731147)) (node (lf 3260675) (lf 7305766433879904206896) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670547) (lf 8634103147273783115830) (lf 117108525670547) (lf 117108525670547)) (node (lf 483379) (lf 1103512763743715396) (lf 483379) (lf 483379)) (node (lf 122610245066907) (lf 1044936278686892054) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 8191327255104513048646) (lf 3244337) (lf 3244337))) (node (node (lf 1286173) (lf 9150639022727563657306) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 7453277314084833198088) (lf 12953559227) (lf 12953559227)) (node (lf 61029942616103) (lf 7969786161343779700768) (lf 61029942616103) (lf 61029942616103)) (lf 3506539)) (node (node (lf 3422871587) (lf 1103492969312894996) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 7969714092754625363980) (lf 15235375299) (lf 15235375299)) (node (lf 1908913) (lf 8560262117887677497380) (lf 1908913) (lf 1908913)) (lf 7822284264148849655836))) (node (node (node (lf 145136608681988) (lf 102266124582956) (lf 145136608681988) (lf 145136608681988)) (node (lf 103915460059301) (lf 138001058709546) (lf 103915460059301) (lf 103915460059301)) (node (lf 981901281160872082) (lf 7453367392674450538516) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244301) (lf 882809992917844030) (lf 3244301) (lf 3244301))) (node (node (lf 14563860629) (lf 119859250413626) (lf 14563860629) (lf 14563860629)) (node (lf 30239992635415) (lf 1130534362850115672) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810645) (lf 8781695096670051434518) (lf 1810645) (lf 1810645)) (lf 3473723)) (node (node (lf 103914386186381) (lf 1130496974085505032) (lf 103914386186381) (lf 103914386186381)) (node (lf 96111964126363120197550110) (lf 8560145008904202862600) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805189808295) (lf 8191246169420499304480) (lf 135805189808295) (lf 135805189808295)) (lf 3424633)) (node (node (lf 6778363941) (lf 1130514567211335702) (lf 6778363941) (lf 6778363941)) (node (lf 6912794691) (lf 7453277316283856453644) (lf 6912794691) (lf 6912794691)) (node (lf 2056403) (lf 1044936279760633894) (lf 2056403) (lf 2056403)) (lf 128653330300956))) (node (node (node (lf 1216014783430770704) (lf 125355869110316) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 7449485359) (lf 1130525564072607792) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 6051252714582900473878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293463) (lf 1044943977549987910) (lf 3293463) (lf 3293463))) (node (node (lf 14564139145) (lf 8634031095177303195712) (lf 14564139145) (lf 14564139145)) (node (lf 135802505322663) (lf 7453151213295266594824) (lf 135802505322663) (lf 135802505322663)) (node (lf 6778806339) (lf 855785094605422618) (lf 6778806339) (lf 6778806339)) (lf 3457353)) (node (node (lf 4228128799) (lf 1130534357481406472) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 5534689831825006821388) (lf 175926223028272) (lf 175926223028272)) (node (lf 136355080093924) (lf 7453232293481722200100) (lf 136355080093924) (lf 136355080093924)) (lf 3408255)) (node (node (lf 1324114369164140578) (lf 1103492969715548186) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5973270537) (lf 7969885229540465754124) (lf 5973270537) (lf 5973270537)) (node (lf 25233924184) (lf 8781559997477323096102) (lf 25233924184) (lf 25233924184)) (lf 102266795671606)))) (node (node (node (node (lf 1597573) (lf 126456722931776) (lf 1597573) (lf 1597573)) (node (lf 10994736881380318601250) (lf 1130534359092019232) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1663173) (lf 7969687075554907602964) (lf 1663173) (lf 1663173)) (node (lf 137455329837244) (lf 8191264189316566958122) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 10403111059) (lf 8486367065097252634678) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605713) (lf 1130525565012131902) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 8781397859094644441110) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 8191327250706466537534) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 9150611997831264501844) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 8191093033839028895752) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13134568226422340206660) (lf 7010501426313609642016) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3424613)) (node (node (lf 10625612834976808796176) (lf 1130534357749841932) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 7453160222693544607756) (lf 5033746499) (lf 5033746499)) (node (lf 61030076833871) (lf 7305766427282834440228) (lf 61030076833871) (lf 61030076833871)) (lf 6863008536317934354460))) (node (node (node (lf 9463472261) (lf 126459138850916) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 1130500274633703462) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 855785094202769428) (lf 1728595) (lf 1728595)) (node (lf 3326211) (lf 7453367408067613327408) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670533) (lf 7822284280641524072506) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 1130525565549002822) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675162) (lf 7969849206241004863510) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391797) (lf 8781650087062056714310) (lf 3391797) (lf 3391797))) (node (node (lf 15944730714125) (lf 128658296356966) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 882806691161735176) (lf 12953559197) (lf 12953559197)) (node (lf 61029808136231) (lf 909828290536620064) (lf 61029808136231) (lf 61029808136231)) (lf 3309935)) (node (node (lf 11476967587) (lf 1130534358286712852) (lf 11476967587) (lf 11476967587)) (node (lf 11953940565910645915652) (lf 7453223273088327909388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 679987) (lf 7453250308979743342630) (lf 679987) (lf 679987)) (lf 8486367050803601473564))) (node (node (node (lf 1206980094371930116) (lf 105564659515436) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 97318390243469) (lf 1130512369530224682) (lf 97318390243469) (lf 97318390243469)) (node (lf 51133264076821) (lf 8781541973183208931348) (lf 51133264076821) (lf 51133264076821)) (node (lf 3211535) (lf 999903583229689918) (lf 3211535) (lf 3211535))) (node (node (lf 12416376969) (lf 9150566947541339553850) (lf 12416376969) (lf 12416376969)) (node (lf 1396146124410372118) (lf 1130534363923857512) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6376087631) (lf 7305631313796454940698) (lf 6376087631) (lf 6376087631)) (lf 3244351)) (node (node (lf 121506840682637) (lf 1130507969201946632) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691372703) (lf 7969876220142187741192) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076843046387410583718) (lf 8560199065293870940192) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539321)) (node (node (lf 125905692565637) (lf 1130531059885998102) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302181955) (lf 882806691430170636) (lf 5302181955) (lf 5302181955)) (node (lf 1728691) (lf 7969849215037097885734) (lf 1728691) (lf 1728691)) (lf 9150620974244193681436))) (node (node (node (lf 2214731789) (lf 9150611975841031946284) (lf 2214731789) (lf 2214731789)) (node (lf 4228243495) (lf 134703329247300) (lf 4228243495) (lf 4228243495)) (node (lf 5973368855) (lf 7969714098252183502870) (lf 5973368855) (lf 5973368855)) (node (lf 3277083) (lf 999917876880851032) (lf 3277083) (lf 3277083))) (node (node (lf 972878684649324680) (lf 8634058116775067467840) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653869361651925142) (lf 6272568599774962565128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15772459235) (lf 972878684917268506) (lf 15772459235) (lf 15772459235)) (lf 3293515)) (node (node (lf 6375596059) (lf 1130488178260787212) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 6124985642184786214924) (lf 106115691421857) (lf 106115691421857)) (node (lf 61030076801099) (lf 7010528450110397169700) (lf 61030076801099) (lf 61030076801099)) (lf 94568469331996)) (node (node (lf 127005875298467) (lf 1130534358689366042) (lf 127005875298467) (lf 127005875298467)) (node (lf 7046995977) (lf 7969903243938975268876) (lf 7046995977) (lf 7046995977)) (node (lf 136905775325369) (lf 8781650069469870669862) (lf 136905775325369) (lf 136905775325369)) (lf 1490998)))) (node (node (node (node (lf 106663500726404) (lf 125358553464916) (lf 106663500726404) (lf 106663500726404)) (node (lf 102815948431523) (lf 1130500274499485732) (lf 102815948431523) (lf 102815948431523)) (node (lf 13624713357) (lf 7453205263087864905748) (lf 13624713357) (lf 13624713357)) (node (lf 25636356158) (lf 8781623050071129653290) (lf 25636356158) (lf 25636356158))) (node (node (lf 14161240211) (lf 119858981978166) (lf 14161240211) (lf 14161240211)) (node (lf 1369129474381430800) (lf 1103490773510832196) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232909840411) (lf 8191120063133374562326) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 8781695118660283990078) (lf 3244331) (lf 3244331))) (node (node (lf 120407194820755) (lf 126458467762266) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399648923) (lf 7305658325498614562824) (lf 103916399648923) (lf 103916399648923)) (node (lf 128108474425541) (lf 7305658338692754096160) (lf 128108474425541) (lf 128108474425541)) (lf 3359079)) (node (node (lf 106113677910173) (lf 1130493676355878932) (lf 106113677910173) (lf 106113677910173)) (node (lf 13356277955) (lf 7305604284502109274124) (lf 13356277955) (lf 13356277955)) (node (lf 13503516619794991923246) (lf 7453367401470543560740) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 8486322014807327686684))) (node (node (node (lf 10000375941) (lf 136355146301546) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1130511269750145062) (lf 26941055082509) (lf 26941055082509)) (node (lf 745555) (lf 972878684514615316) (lf 745555) (lf 745555)) (node (lf 3383707) (lf 7969903263730184568880) (lf 3383707) (lf 3383707))) (node (node (lf 1252030385236402194) (lf 8486367067296275890234) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 3422855189) (lf 1103500669518282826) (lf 3422855189) (lf 3422855189)) (node (lf 1810525) (lf 7453376400973216923670) (lf 1810525) (lf 1810525)) (node (lf 3522869) (lf 8781695132953935151192) (lf 3522869) (lf 3522869))) (node (node (lf 10478164982626875818004) (lf 1130484879457419272) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 35738356244535) (lf 999900281473581064) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108608643271) (lf 7453340377673756033056) (lf 128108608643271) (lf 128108608643271)) (lf 3391859)) (node (node (lf 12013854883) (lf 1130494776001740822) (lf 12013854883) (lf 12013854883)) (node (lf 15369674949) (lf 8191102043237306908684) (lf 15369674949) (lf 15369674949)) (node (lf 2007267) (lf 7453277330577507614758) (lf 2007267) (lf 2007267)) (lf 8486457122796149047324))) (node (node (node (lf 10537246853) (lf 116559775957036) (lf 10537246853) (lf 10537246853)) (node (lf 792728653582860428) (lf 1103509463463952426) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544200349672429731860) (lf 8191327227616722354196) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3326223) (lf 909834889216999492) (lf 3326223) (lf 3326223))) (node (node (lf 12416458901) (lf 136351925076026) (lf 12416458901) (lf 12416458901)) (node (lf 105015777091735) (lf 828739306377019400) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827034) (lf 6493992588950267789338) (lf 1827034) (lf 1827034)) (lf 3375425)) (node (node (lf 8117288054694580748428) (lf 1130512367248523272) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 864796144299327662) (lf 8560181037701221892104) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 66527500755045) (lf 8781623044573571514400) (lf 66527500755045) (lf 66527500755045)) (lf 3391869)) (node (node (lf 125355399856260) (lf 1130494776270176282) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630402) (lf 1044936278015803404) (lf 1630402) (lf 1630402)) (node (lf 2007253) (lf 7969876236634862157862) (lf 2007253) (lf 2007253)) (lf 105564659515436))) (node (node (node (lf 3288604689) (lf 7084387493895012302902) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 138002266783818) (lf 11879702695) (lf 11879702695)) (node (lf 6376022039) (lf 6493992586751244533782) (lf 6376022039) (lf 6376022039)) (node (lf 3522845) (lf 1071984267011932264) (lf 3522845) (lf 3522845))) (node (node (lf 32437673631771) (lf 128655746220096) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526455) (lf 5903651732698609958920) (lf 12953526455) (lf 12953526455)) (node (lf 15504007363) (lf 7453340374375221149722) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 10805829787) (lf 1130496974353940492) (lf 10805829787) (lf 10805829787)) (node (lf 106115557171377) (lf 7010429357724455305228) (lf 106115557171377) (lf 106115557171377)) (node (lf 13355929156955920744490) (lf 828759099465662500) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 1277980)) (node (node (lf 126456052375714) (lf 1130500274231050272) (lf 126456052375714) (lf 126456052375714)) (node (lf 1477237858288304136) (lf 8560262104693537964044) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 1121531563521802424) (lf 909828291207708714) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 136351656640566))))) (node (node (node (node (node (lf 286725) (lf 125356808634426) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 1130512368859136032) (lf 58827831877675) (lf 58827831877675)) (node (lf 1486246156383641666) (lf 7010438369321756573716) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 893021) (lf 7453340383171314171946) (lf 893021) (lf 893021))) (node (node (lf 5570224147) (lf 8486340043499488362550) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 138004682702958) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 8560027923010472411158) (lf 1777753) (lf 1777753)) (node (lf 3178789) (lf 7453376422963449479230) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707987) (lf 8412697198885266473044) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 7231844327605877866504) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 8560199061995336056858) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 12819095707) (lf 1103489670241091596) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305052832) (lf 8191020978444014092300) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1126030764498567338) (lf 891813892295540772) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 6862963500321660567580))) (node (node (node (lf 4630585349) (lf 125358956118106) (lf 4630585349) (lf 4630585349)) (node (lf 129205167022243) (lf 1130512369127571492) (lf 129205167022243) (lf 129205167022243)) (node (lf 120959836651660) (lf 828753600833699860) (lf 120959836651660) (lf 120959836651660)) (node (lf 3219847) (lf 972878686393663536) (lf 3219847) (lf 3219847))) (node (node (lf 10182981046450943836164) (lf 128655075131446) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105564995961004) (lf 1130525565414785092) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765570287405265141786) (lf 909828289865531414) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457325) (lf 8560262135479863541828) (lf 3457325) (lf 3457325))) (node (node (lf 981886983952629915) (lf 9150612001129799385178) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150619963546) (lf 7453250292487068925960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099005867796758692) (lf 7969759139746015428640) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3391851)) (node (node (lf 2617548835) (lf 138001058529300) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 7231844329804901122060) (lf 14161600707) (lf 14161600707)) (node (lf 1958121) (lf 8560181053094384680996) (lf 1958121) (lf 1958121)) (lf 102265050841116))) (node (node (node (lf 13221798021) (lf 8633895976193365557292) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1130531060959739942) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 7305766418486741418004) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 8781623053369664536624) (lf 3293449) (lf 3293449))) (node (node (lf 10805764245) (lf 8486457139288823463994) (lf 10805764245) (lf 10805764245)) (node (lf 1499191) (lf 1103503968992739416) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 8191327228716233981974) (lf 14832853205) (lf 14832853205)) (lf 3359035)) (node (node (lf 86322065875085) (lf 1103472077786349576) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592287) (lf 7453340364479616499720) (lf 4362592287) (lf 4362592287)) (node (lf 135805324288167) (lf 8560172043696106668064) (lf 135805324288167) (lf 135805324288167)) (lf 3252619)) (node (node (lf 1351717) (lf 1130511268676403222) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 7969759128750899150860) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 909828290939273254) (lf 2023635) (lf 2023635)) (lf 8634058096983858167836))) (node (node (node (lf 385041) (lf 8486484153190006341676) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 1130512369932877872) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 8781695095570539806740) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211543) (lf 909835988728627270) (lf 3211543) (lf 3211543))) (node (node (lf 12416458889) (lf 116561118134336) (lf 12416458889) (lf 12416458889)) (node (lf 105015642841239) (lf 828743704423596040) (lf 105015642841239) (lf 105015642841239)) (node (lf 1859683) (lf 7453232287984164061210) (lf 1859683) (lf 1859683)) (lf 3457347)) (node (node (lf 1302559) (lf 1130525561388253192) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8560262102494514708488) (lf 1581121) (lf 1581121)) (node (lf 136904835916005) (lf 6494001601647080685604) (lf 136904835916005) (lf 136904835916005)) (lf 3539325)) (node (node (lf 56628540137507) (lf 1103489671180615706) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047012421) (lf 7453367388276404027404) (lf 7047012421) (lf 7047012421)) (node (lf 2039929) (lf 7969903258232626429990) (lf 2039929) (lf 2039929)) (lf 126455380754476)))) (node (node (node (node (lf 1161964990027153412) (lf 119859653066816) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 10994520702001000833058) (lf 1130525562998865952) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 15772246211) (lf 7231817312605183361044) (lf 15772246211) (lf 15772246211)) (node (lf 2007261) (lf 7969876238833885413418) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 8043645207327418089526) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 1103492972131467326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120901717) (lf 7305658333195195957270) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 8781541996272953114686) (lf 3211559) (lf 3211559))) (node (node (lf 10404369013426501148690) (lf 128657088397396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1414164371814629418) (lf 8560009900915381501960) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 59930430971941) (lf 6272631663363885400096) (lf 59930430971941) (lf 59930430971941)) (lf 3514795)) (node (node (lf 14966841503) (lf 1130525561656688652) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 6051207673089068548108) (lf 4765294659) (lf 4765294659)) (node (lf 7315693613) (lf 1044936279626416164) (lf 7315693613) (lf 7315693613)) (lf 8412490002516081475612))) (node (node (node (lf 2483200005) (lf 1884262) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578930204834) (lf 1103509463061299236) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6375989319) (lf 7453250299084138692628) (lf 6375989319) (lf 6375989319)) (node (lf 3285391) (lf 7453340386469849055280) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 9150611981338590085174) (lf 10537312389) (lf 10537312389)) (node (lf 417811) (lf 1130534361507938372) (lf 417811) (lf 417811)) (node (lf 122610245001371) (lf 1071957876451164182) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 8560262136579375169606) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236565) (lf 126459138850916) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 7969786148149640167432) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 855785095008075808) (lf 57731273252903) (lf 57731273252903)) (lf 3539307)) (node (node (lf 6644097059) (lf 1103500665894404116) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 6493992581253686394892) (lf 1613893) (lf 1613893)) (node (lf 15973810352) (lf 8781623046772594769956) (lf 15973810352) (lf 15973810352)) (lf 8043645193033766928412))) (node (node (node (lf 1122436) (lf 8486340038001930223660) (lf 1122436) (lf 1122436)) (node (lf 95119232770189) (lf 1130507971483648042) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995625029) (lf 7969876226739257507860) (lf 51132995625029) (lf 51132995625029)) (node (lf 3260685) (lf 891817192172601406) (lf 3260685) (lf 3260685))) (node (node (lf 10805764233) (lf 8412697184591615311930) (lf 10805764233) (lf 10805764233)) (node (lf 34638307581975) (lf 1130531064717836382) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 6051252716781923729434) (lf 14832803997) (lf 14832803997)) (lf 3506491)) (node (node (lf 121506572230797) (lf 1130500272620437512) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405495) (lf 8781505937789120135176) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076870068535266394310) (lf 8560181050895361425440) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3449251)) (node (node (lf 6778298373) (lf 1103500666028621846) (lf 6778298373) (lf 6778298373)) (node (lf 647239) (lf 7969786150348663422988) (lf 647239) (lf 647239)) (node (lf 2056371) (lf 1071957877524906022) (lf 2056371) (lf 2056371)) (lf 136349911810076))) (node (node (node (lf 1433759) (lf 126455380754476) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1130531061630828592) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 6493974572352735019030) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162395) (lf 1071965575314260038) (lf 3162395) (lf 3162395))) (node (node (lf 828750302433935496) (lf 9150539929242110165056) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 135802505322647) (lf 8781316786604770230280) (lf 135802505322647) (lf 135802505322647)) (node (lf 7181492323) (lf 882806692369694746) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 6375612447) (lf 1103463281961631756) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 5682263784414951669772) (lf 175926223028256) (lf 175926223028256)) (node (lf 1925227) (lf 8191102056431446442020) (lf 1925227) (lf 1925227)) (lf 3441023)) (node (node (lf 1324114369164197927) (lf 1130514567479771162) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 7047012361) (lf 8191246158425383026700) (lf 7047012361) (lf 7047012361)) (node (lf 206716307046488) (lf 8560262118987189125158) (lf 206716307046488) (lf 206716307046488)) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 128655746220096) (lf 1335443) (lf 1335443)) (node (lf 96218878664867) (lf 1130494776941264932) (lf 96218878664867) (lf 96218878664867)) (node (lf 1810635) (lf 828750302298767380) (lf 1810635) (lf 1810635)) (node (lf 7449862207) (lf 8781559999676346351658) (lf 7449862207) (lf 7449862207))) (node (node (lf 12013723795) (lf 8633941017687197483062) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 1103509464806129726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52233044189259) (lf 7010528442413815775254) (lf 52233044189259) (lf 52233044189259)) (node (lf 3326247) (lf 8560262132181328658494) (lf 3326247) (lf 3326247))) (node (node (lf 120407060603027) (lf 9150621005030519259220) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559979) (lf 8560027915313891016712) (lf 105016045559979) (lf 105016045559979)) (node (lf 13134568226422340206628) (lf 7453223284083444187168) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3457381)) (node (node (lf 1297054836638056464) (lf 1130485979774369812) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 5570650179) (lf 8559964867118130970636) (lf 5570650179) (lf 5570650179)) (node (lf 7449960527) (lf 7453340379872779288612) (lf 7449960527) (lf 7449960527)) (lf 7084369465202851627036))) (node (node (node (lf 10000343173) (lf 128658162139236) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 134702523793446) (lf 26941055131661) (lf 26941055131661)) (node (lf 696403) (lf 882806691967041556) (lf 696403) (lf 696403)) (node (lf 3416479) (lf 7969876242132420296752) (lf 3416479) (lf 3416479))) (node (node (lf 954848892909928580) (lf 8043645209526441345082) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 1103509465343000646) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 8191210135125922136086) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424565) (lf 8781695123058330501190) (lf 3424565) (lf 3424565))) (node (node (lf 51129237069837) (lf 136354877866086) (lf 51129237069837) (lf 51129237069837)) (node (lf 12684992669) (lf 891813890416492552) (lf 12684992669) (lf 12684992669)) (node (lf 13208364209916567371846) (lf 972878685319921696) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3342703)) (node (node (lf 12013838499) (lf 1130488178931875862) (lf 12013838499) (lf 12013838499)) (node (lf 14295802051) (lf 7969732107153134878732) (lf 14295802051) (lf 14295802051)) (node (lf 203416228479026) (lf 8191120071929467584550) (lf 203416228479026) (lf 203416228479026)) (lf 8633941003393546321948))) (node (node (node (lf 1206988890464952324) (lf 8412580083304722071596) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 103915728511117) (lf 1103492970789290026) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 7969903248337021779988) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 1044939579503476798) (lf 3244303) (lf 3244303))) (node (node (lf 14563860617) (lf 125356808634426) (lf 14563860617) (lf 14563860617)) (node (lf 101717107957927) (lf 5460866824533992112136) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 7453205266386399789082) (lf 778331) (lf 778331)) (lf 3277119)) (node (node (lf 103914386137229) (lf 1103489669972656136) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309487) (lf 8560172030501967134728) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870068535266164902) (lf 8781559994178788212768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3187075)) (node (node (lf 94569074278532) (lf 1130534358420930582) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630151012419) (lf 891813890684928012) (lf 56630151012419) (lf 56630151012419)) (node (lf 9224480056518695862450) (lf 8560145025396877279270) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9150638988642703196188))) (node (node (node (lf 3288473613) (lf 8634112148975479734316) (lf 3288473613) (lf 3288473613)) (node (lf 7449468967) (lf 134703463465030) (lf 7449468967) (lf 7449468967)) (node (lf 6376071239) (lf 8560009908611962896406) (lf 6376071239) (lf 6376071239)) (node (lf 3293467) (lf 1044953873154637912) (lf 3293467) (lf 3293467))) (node (node (lf 972878685320429704) (lf 9150566950839874437184) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076626847213796245654) (lf 7453160220494521352200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789635) (lf 999900282681540634) (lf 15369789635) (lf 15369789635)) (lf 3342667)) (node (node (lf 4228112407) (lf 1130491476795719692) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 6272559594774731063308) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076604459) (lf 7305676355290286866468) (lf 61030076604459) (lf 61030076604459)) (lf 100066027552796)) (node (node (lf 127005875364007) (lf 1130493677161185312) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047159817) (lf 8191264172823892541452) (lf 7047159817) (lf 7047159817)) (node (lf 136904835801273) (lf 828759099868315690) (lf 136904835801273) (lf 136904835801273)) (lf 125356540198966)))) (node (node (node (node (lf 1089541) (lf 126458065109076) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 134702523777060) (lf 129204227498147) (lf 129204227498147)) (node (lf 1810629) (lf 7969714097152671875092) (lf 1810629) (lf 1810629)) (node (lf 210014103650366) (lf 855785096081817648) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7748434236364146507923) (lf 8486484158687564480566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 1130512371275055172) (lf 106114751783085) (lf 106114751783085)) (node (lf 50033349713947) (lf 7305703369191469744150) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 7969885260326791331908) (lf 3260715) (lf 3260715))) (node (node (lf 120409073901723) (lf 128657491050586) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399583387) (lf 7453232278088559411208) (lf 103916399583387) (lf 103916399583387)) (node (lf 128108474179749) (lf 7453232291282698944544) (lf 128108474179749) (lf 128108474179749)) (lf 3408231)) (node (node (lf 12953329823) (lf 1130494775867523092) (lf 12953329823) (lf 12953329823)) (node (lf 13624713411) (lf 7453178237092054122508) (lf 13624713411) (lf 13624713411)) (node (lf 16040943847) (lf 7969876235535350530084) (lf 16040943847) (lf 16040943847)) (lf 8633895967397272535068))) (node (node (node (lf 11074117765) (lf 7084369473998944649260) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 1130512369261789222) (lf 59926672416805) (lf 59926672416805)) (node (lf 680003) (lf 999900282278887444) (lf 680003) (lf 680003)) (node (lf 3178761) (lf 8191264192615101841456) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 8633941019886220738618) (lf 12282159251) (lf 12282159251)) (node (lf 20669939748) (lf 1130525565817438282) (lf 20669939748) (lf 20669939748)) (node (lf 6241869909) (lf 8191246163922941165590) (lf 6241869909) (lf 6241869909)) (node (lf 3359031) (lf 8781695136252470034526) (lf 3359031) (lf 3359031))) (node (node (lf 10478164980977407000588) (lf 1103464381204840456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244527) (lf 1044936277747367944) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108608643239) (lf 7969849211738563002400) (lf 128108608643239) (lf 128108608643239)) (lf 3424627)) (node (node (lf 15235080355) (lf 1130496975025029142) (lf 15235080355) (lf 15235080355)) (node (lf 14295801989) (lf 8781397853597086302220) (lf 14295801989) (lf 14295801989)) (node (lf 2007251) (lf 8191147093527231856678) (lf 2007251) (lf 2007251)) (lf 8634031075386093895708))) (node (node (node (lf 11610988677) (lf 8412670155297269645356) (lf 11610988677) (lf 11610988677)) (node (lf 846773498580123788) (lf 1130531061228175402) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12544200348022960848916) (lf 8560262109091584475156) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3195157) (lf 972885284000301124) (lf 3195157) (lf 3195157))) (node (node (lf 14563942549) (lf 8634103149472806371386) (lf 14563942549) (lf 14563942549)) (node (lf 135802505339063) (lf 7453115184498247565320) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967062686) (lf 828752501724708890) (lf 14967062686) (lf 14967062686)) (lf 3408193)) (node (node (lf 8117414157133615939732) (lf 1103492968507588616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 864796144299327646) (lf 7969903241739952013320) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047274597) (lf 8560289137286418513952) (lf 7047274597) (lf 7047274597)) (lf 3416479)) (node (node (lf 1026915284114751620) (lf 1130496975293464602) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15436669122) (lf 7305766414088694906892) (lf 15436669122) (lf 15436669122)) (node (lf 16712130791) (lf 7453376409769309945894) (lf 16712130791) (lf 16712130791)) (lf 116559775957036))) (node (node (node (lf 1204243) (lf 7822257256844736544822) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 134704671424600) (lf 12819243183) (lf 12819243183)) (node (lf 6375923735) (lf 828752501456273430) (lf 6375923735) (lf 6375923735)) (node (lf 3178785) (lf 7305793463174249873470) (lf 3178785) (lf 3178785))) (node (node (lf 32437539397651) (lf 136352327729216) (lf 32437539397651) (lf 32437539397651)) (node (lf 136902151184567) (lf 828747002958528520) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 7453367395972985421850) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 10805829783) (lf 1130500272888872972) (lf 10805829783) (lf 10805829783)) (node (lf 106115557105825) (lf 7231790286609372577804) (lf 106115557105825) (lf 106115557105825)) (node (lf 13355938164155175485482) (lf 7010555471708161441828) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 125354795368476)) (node (node (lf 126456052433063) (lf 134702523744288) (lf 126456052433063) (lf 126456052433063)) (node (lf 1663051) (lf 8781623033578455236620) (lf 1663051) (lf 1663051)) (node (lf 1121530463204868280) (lf 972878685991010346) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 105565599039546))))) (node (node (node (node (node (lf 286739) (lf 126456320278586) (lf 286739) (lf 286739)) (node (lf 32438747488291) (lf 1103492970118201376) (lf 32438747488291) (lf 32438747488291)) (node (lf 1486246157188972619) (lf 7453160227091591118868) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 25502253148) (lf 8191210146121038413866) (lf 25502253148) (lf 25502253148))) (node (node (lf 3422773267) (lf 8633913996089433210934) (lf 3422773267) (lf 3422773267)) (node (lf 12819226791) (lf 1103489673596534846) (lf 12819226791) (lf 12819226791)) (node (lf 729173) (lf 6272640665065582018582) (lf 729173) (lf 729173)) (node (lf 3195173) (lf 7969885257028256448574) (lf 3195173) (lf 3195173))) (node (node (lf 10404224882845128286226) (lf 8634058127770183745620) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638576115739) (lf 7305631303900850290696) (lf 34638576115739) (lf 34638576115739)) (node (lf 59930162520101) (lf 8781559990880253329434) (lf 59930162520101) (lf 59930162520101)) (lf 3490139)) (node (node (lf 14966579355) (lf 1130512367516958732) (lf 14966579355) (lf 14966579355)) (node (lf 869299194036617376) (lf 8559955859918876213260) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1126029114627145898) (lf 909828290805055524) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 7822194192156302082076))) (node (node (node (lf 1409392645) (lf 126458467762266) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654370) (lf 1130514568150859812) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 7453232284685629177876) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 999900284157935664) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 136351656640566) (lf 10537312403) (lf 10537312403)) (node (lf 1466419) (lf 1103509465208782916) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 972878684648833046) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178801) (lf 8781623064364780814404) (lf 3178801) (lf 3178801))) (node (node (lf 981886983818403986) (lf 8634112174264247173210) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9224218816401005428890) (lf 7969759126551875895304) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 8191120068630932701216) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 2885984291) (lf 1130507970007253012) (lf 2885984291) (lf 2885984291)) (node (lf 15235342531) (lf 7305631306099873546252) (lf 15235342531) (lf 15235342531)) (node (lf 16040927409) (lf 7969903257133114802212) (lf 16040927409) (lf 16040927409)) (lf 8412553052910864777244))) (node (node (node (lf 7231862348606289805445) (lf 7084387488397454164012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511147) (lf 1130534359494672422) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569923) (lf 7453340371076686266388) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 8560289146082511536176) (lf 3178765) (lf 3178765))) (node (node (lf 10134659209) (lf 8634031091878768312378) (lf 10134659209) (lf 10134659209)) (node (lf 34638307680295) (lf 1130525566756962392) (lf 34638307680295) (lf 34638307680295)) (node (lf 1810651) (lf 8560289131788860375062) (lf 1810651) (lf 1810651)) (lf 3391803)) (node (node (lf 103914386186389) (lf 1130493675550572552) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638576148511) (lf 7969849198544423469064) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608413863) (lf 7453376406470775062560) (lf 128108608413863) (lf 128108608413863)) (lf 3375481)) (node (node (lf 3020202019) (lf 1130512368188047382) (lf 3020202019) (lf 3020202019)) (node (lf 5302181955) (lf 8191120057635816423436) (lf 5302181955) (lf 5302181955)) (node (lf 2023603) (lf 972878685722574886) (lf 2023603) (lf 2023603)) (lf 125354795368476))) (node (node (node (lf 385055) (lf 8634058105779951190060) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 1130514568956166192) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 6051225692985136201750) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 972886383511928902) (lf 3227927) (lf 3227927))) (node (node (lf 14563942537) (lf 8412670166292385923136) (lf 14563942537) (lf 14563942537)) (node (lf 100617327796375) (lf 7010429355525432049672) (lf 100617327796375) (lf 100617327796375)) (node (lf 6913040483) (lf 7453250302382673575962) (lf 6913040483) (lf 6913040483)) (lf 3293509)) (node (node (lf 2214846491) (lf 1103509461182251016) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 8560289124092278980616) (lf 35738356162593) (lf 35738356162593)) (node (lf 16712016103) (lf 828753601907441700) (lf 16712016103) (lf 16712016103)) (lf 3359103)) (node (node (lf 1324087980348203042) (lf 1130511268944838682) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 4765294601) (lf 7969876222341210996748) (lf 4765294601) (lf 4765294601)) (node (lf 206716307046488) (lf 8191264187117543702566) (lf 206716307046488) (lf 206716307046488)) (lf 128654404042796)))) (node (node (node (node (lf 1204357) (lf 1572928) (lf 1204357) (lf 1204357)) (node (lf 10994736874783114616866) (lf 1103509462792863776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 15772377291) (lf 7305604288900155785236) (lf 15772377291) (lf 15772377291)) (node (lf 2007229) (lf 7453376411968333201450) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1130514569895690302) (lf 1450033) (lf 1450033)) (node (lf 16711885013) (lf 7453232285785140805654) (lf 16711885013) (lf 16711885013)) (node (lf 3227943) (lf 8560199081786545356862) (lf 3227943) (lf 3227943))) (node (node (lf 102815008792731) (lf 136353669906516) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629402) (lf 828752500516749320) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731139018789) (lf 6493992592248802672672) (lf 57731139018789) (lf 57731139018789)) (lf 3375461)) (node (node (lf 8191210140627843104918) (lf 1103509461450686476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033730115) (lf 6493929530858903093260) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 1071957877390688292) (lf 1957999) (lf 1957999)) (lf 8633850931400998748188))) (node (node (node (lf 4630683653) (lf 1917034) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422562) (lf 1130534359360454692) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449731143) (lf 8191120062033862934548) (lf 7449731143) (lf 7449731143)) (node (lf 3293443) (lf 7969849220534656024624) (lf 3293443) (lf 3293443))) (node (node (lf 14295474325) (lf 8634112154473037873206) (lf 14295474325) (lf 14295474325)) (node (lf 3959873587) (lf 1130514570432561222) (lf 3959873587) (lf 3959873587)) (node (lf 120410684874907) (lf 7305766419586253045782) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309873) (lf 8781623065464292442182) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 128658162139236) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107357) (lf 8560081958509419560968) (lf 12685107357) (lf 12685107357)) (node (lf 61029808365607) (lf 882806692772347936) (lf 61029808365607) (lf 61029808365607)) (lf 3211631)) (node (node (lf 6644129827) (lf 1130525562193559572) (lf 6644129827) (lf 6644129827)) (node (lf 6778560579) (lf 828752500785184780) (lf 6778560579) (lf 6778560579)) (node (lf 811091) (lf 8560289139485441769508) (lf 811091) (lf 811091)) (lf 105563585773596))) (node (node (node (lf 1155085) (lf 8633913990591875072044) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 1103489672254357546) (lf 103915460059277) (lf 103915460059277)) (node (lf 46734814781461) (lf 7453376399873705295892) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293453) (lf 909831590682116158) (lf 3293453) (lf 3293453))) (node (node (lf 12416458903) (lf 8486484160886587736122) (lf 12416458903) (lf 12416458903)) (node (lf 1396149973036711974) (lf 1130534363252768862) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1810589) (lf 828750302701420570) (lf 1810589) (lf 1810589)) (lf 3522875)) (node (node (lf 88521223348365) (lf 134702523547656) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405487) (lf 7305793433487435923464) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870068535266394278) (lf 8781541979780278698016) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473785)) (node (node (lf 10773348923200854310916) (lf 1130525562327777302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6912860231) (lf 8560081960708442816524) (lf 6912860231) (lf 6912860231)) (node (lf 1859795) (lf 7305766428382346068006) (lf 1859795) (lf 1859795)) (lf 8634103132980131954716))) (node (node (node (lf 1425566) (lf 128654404042796) (lf 1425566) (lf 1425566)) (node (lf 4228243499) (lf 1130534360165761072) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 828750302432985110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195163) (lf 972888582535184458) (lf 3195163) (lf 3195163))) (node (node (lf 972865490509791368) (lf 119859653066816) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 7010591510958326464662) (lf 6051207670890045292552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913024067) (lf 891813891624452122) (lf 6913024067) (lf 6913024067)) (lf 3195211)) (node (node (lf 2080595991) (lf 1130484879725854732) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 5903624713299868942348) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030211084363) (lf 6494019616045590200356) (lf 61030211084363) (lf 61030211084363)) (lf 3473791)) (node (node (lf 10847144912193109418018) (lf 1130525562596212762) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047159877) (lf 8560181039900245147660) (lf 7047159877) (lf 7047159877)) (node (lf 136905775456473) (lf 8781623047872106397734) (lf 136905775456473) (lf 136905775456473)) (lf 116560447045686)))) (node (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 1103475378200330276) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663117) (lf 7231844334202947633172) (lf 1663117) (lf 1663117)) (node (lf 25636487262) (lf 8191327239711350259754) (lf 25636487262) (lf 25636487262))) (node (node (lf 14161207443) (lf 9150449851752004452406) (lf 14161207443) (lf 14161207443)) (node (lf 1369121227842879504) (lf 1130531062570352702) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 51133398212635) (lf 7305676347593705472022) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162411) (lf 8560289153779092930622) (lf 3162411) (lf 3162411))) (node (node (lf 120409073885339) (lf 9150639019429028773972) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559963) (lf 828753600028393480) (lf 105016045559963) (lf 105016045559963)) (node (lf 13134550210374361710628) (lf 7969732118148251156512) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3506533)) (node (node (lf 1297071879269629968) (lf 1130488178797658132) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 6644392003) (lf 828747003226963980) (lf 6644392003) (lf 6644392003)) (node (lf 7449927759) (lf 7969849213937586257956) (lf 7449927759) (lf 7449927759)) (lf 8043600157037493141532))) (node (node (node (lf 11074084997) (lf 136354743648356) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 138001058676774) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107603027) (lf 891813891221798932) (lf 6107603027) (lf 6107603027)) (node (lf 3449251) (lf 7453376415266868084784) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 105565599039546) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1130531063107223622) (lf 12550824099) (lf 12550824099)) (node (lf 9224362949183415074970) (lf 8560145016600784257046) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3473717) (lf 8560262138778398425162) (lf 3473717) (lf 3473717))) (node (node (lf 18143888187405) (lf 136355146301546) (lf 18143888187405) (lf 18143888187405)) (node (lf 864795044787617948) (lf 909828288926007304) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13208364209916567371814) (lf 1044936279357980704) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3482023)) (node (node (lf 15235063971) (lf 1130491477466808342) (lf 15235063971) (lf 15235063971)) (node (lf 15369543875) (lf 828753600296828940) (lf 15369543875) (lf 15369543875)) (node (lf 2023669) (lf 828759099599880230) (lf 2023669) (lf 2023669)) (lf 8043735265026314502172))) (node (node (node (lf 1206988891270283277) (lf 8486367059599694495788) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 103915460010125) (lf 1130514568553513002) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995510293) (lf 8191264177221939052564) (lf 51132995510293) (lf 51132995510293)) (node (lf 3260687) (lf 1071961177267748926) (lf 3260687) (lf 3260687))) (node (node (lf 14564139159) (lf 126456320278586) (lf 14564139159) (lf 14564139159)) (node (lf 101717107957911) (lf 5682227753418909384712) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087583) (lf 7969714100451206758426) (lf 6376087583) (lf 6376087583)) (lf 3309887)) (node (node (lf 121506572181645) (lf 1130511267736879112) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015911309471) (lf 7453376393276635529224) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870067985174806694) (lf 8191327234213792120864) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)) (node (node (lf 125355869642914) (lf 1130491477735243802) (lf 125355869642914) (lf 125355869642914)) (node (lf 6912794691) (lf 909828289194442764) (lf 6912794691) (lf 6912794691)) (node (lf 2040053) (lf 7305793449980110340134) (lf 2040053) (lf 2040053)) (lf 100067101294636))) (node (node (node (lf 2214731785) (lf 9150620983040286703660) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 138001998348358) (lf 7449600047) (lf 7449600047)) (node (lf 6376071191) (lf 6125057705276382412822) (lf 6376071191) (lf 6376071191)) (node (lf 3326235) (lf 1071975470918910040) (lf 3326235) (lf 3326235))) (node (node (lf 972878685320413320) (lf 125357211287616) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076653869361651826838) (lf 7969669054559328321544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789603) (lf 1044936278955327514) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 6375596055) (lf 1130493675819008012) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 6493920523659648335884) (lf 106115691389089) (lf 106115691389089)) (node (lf 13355938164705535475786) (lf 7453250307880231714852) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 102265050841116)) (node (node (lf 100067236438178) (lf 1130494776672829472) (lf 100067236438178) (lf 100067236438178)) (node (lf 1477237858288320580) (lf 8560199054298754662412) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 1121531563521933528) (lf 7453277332776530870314) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 126456051843126)))) (node (node (node (node (lf 872488965) (lf 128657088397396) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 138001058660388) (lf 129205167038635) (lf 129205167038635)) (node (lf 1613965) (lf 7231862348601457147924) (lf 1613965) (lf 1613965)) (node (lf 3162371) (lf 882806693846089776) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 8634058111277509328950) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 1103492972534120516) (lf 11879702701) (lf 11879702701)) (node (lf 12765570287955625001034) (lf 7453277321781414592534) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3309867) (lf 8560181070686570725444) (lf 3309867) (lf 3309867))) (node (node (lf 120409073868947) (lf 136354072559706) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 7969741112153366380552) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099005867797004484) (lf 8191102054232423186464) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3457383)) (node (node (lf 12953329821) (lf 1130496974890811412) (lf 12953329821) (lf 12953329821)) (node (lf 14161584323) (lf 7969687071156861091852) (lf 14161584323) (lf 14161584323)) (node (lf 16040943791) (lf 7453376408669798318116) (lf 16040943791) (lf 16040943791)) (lf 7084387479601361141788))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 1103492970520854566) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 679955) (lf 1044936278552674324) (lf 679955) (lf 679955)) (node (lf 3211529) (lf 8781560002974881234992) (lf 3211529) (lf 3211529))) (node (node (lf 12282224791) (lf 9150449853951027707962) (lf 12282224791) (lf 12282224791)) (node (lf 20669939732) (lf 1103509465611436106) (lf 20669939732) (lf 20669939732)) (node (lf 6241869853) (lf 8560181045397803286550) (lf 6241869853) (lf 6241869853)) (lf 3408183)) (node (node (lf 88521223397525) (lf 1130485978969063432) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592315) (lf 1071957875511640072) (lf 4362592315) (lf 4362592315)) (node (lf 131407277777095) (lf 7305793446681575456800) (lf 131407277777095) (lf 131407277777095)) (lf 3473779)) (node (node (lf 12013887651) (lf 1130500273559961622) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 828755799320117260) (lf 15369543813) (lf 15369543813)) (node (lf 2007219) (lf 855785095410728998) (lf 2007219) (lf 2007219)) (lf 119857237147676))) (node (node (node (lf 11611119757) (lf 8634031084182186917932) (lf 11611119757) (lf 11611119757)) (node (lf 846771849111306380) (lf 1130534359763107882) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544200349672429617172) (lf 8781623037976501747732) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 3227925) (lf 999906881764573252) (lf 3227925) (lf 3227925))) (node (node (lf 12416360585) (lf 8634112156672061128762) (lf 12416360585) (lf 12416360585)) (node (lf 101717107859607) (lf 8781280757807751200776) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967062686) (lf 7010501423015074758682) (lf 14967062686) (lf 14967062686)) (lf 3440961)) (node (node (lf 8117414157133615939724) (lf 1130514566271811592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 864796144299262110) (lf 8191264170624869285896) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8121032807) (lf 8781650066171335786528) (lf 8121032807) (lf 8121032807)) (lf 3441021)) (node (node (lf 125355869642884) (lf 1130500273828397082) (lf 125355869642884) (lf 125355869642884)) (node (lf 1884359) (lf 7453340366678639755276) (lf 1884359) (lf 1884359)) (node (lf 16712130743) (lf 7969885243834116915238) (lf 16712130743) (lf 16712130743)) (lf 119858310889516))) (node (node (node (lf 1543675923) (lf 8043618185729653817398) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 138003608961118) (lf 16040468655) (lf 16040468655)) (node (lf 1540282755513466950) (lf 7010501420816051503126) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 3211553) (lf 7453367415764194721854) (lf 3211553) (lf 3211553))) (node (node (lf 50029725442067) (lf 8634103152771341254720) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622839) (lf 7453178234893030866952) (lf 16711622839) (lf 16711622839)) (node (lf 15772442819) (lf 7969876230037792391194) (lf 15772442819) (lf 15772442819)) (lf 3359063)) (node (node (lf 12819112095) (lf 134702523580428) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 7305577262904345001996) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407411765419) (lf 7969786163542802956324) (lf 131407411765419) (lf 131407411765419)) (lf 126454307012636)) (node (node (lf 1035927981531652258) (lf 138001058627616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 58829979639883) (lf 8560289126291302236172) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056427) (lf 999900283755282474) (lf 2056427) (lf 2056427)) (lf 116560715481146))))) (node (node (node (node (node (lf 548883) (lf 128655343566906) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 1130514567882424352) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175328519692063694914) (lf 8191029990041315360788) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2056413) (lf 8560145027595900534826) (lf 2056413) (lf 2056413))) (node (node (lf 5570256915) (lf 9150422830154240180278) (lf 5570256915) (lf 5570256915)) (node (lf 16040452263) (lf 1130511271360757822) (lf 16040452263) (lf 16040452263)) (node (lf 8120901717) (lf 828753600967917590) (lf 8120901717) (lf 8120901717)) (node (lf 3227941) (lf 8191246185913173721150) (lf 3227941) (lf 3227941))) (node (node (lf 10404368998033204142098) (lf 125358553464916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 34638576050203) (lf 7453205256490795139080) (lf 34638576050203) (lf 34638576050203)) (node (lf 55531981545509) (lf 8191327230915257237530) (lf 55531981545509) (lf 55531981545509)) (lf 3178845)) (node (node (lf 12819095703) (lf 1130514566540247052) (lf 12819095703) (lf 12819095703)) (node (lf 869298094524989600) (lf 8781316788803793485836) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315742821) (lf 972878685588357156) (lf 7315742821) (lf 7315742821)) (lf 8043555121041219354652))) (node (node (node (lf 2483134469) (lf 128657491050586) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981860438178) (lf 1103500666968145956) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6375989323) (lf 8191102047635353419796) (lf 6375989323) (lf 6375989323)) (node (lf 3252619) (lf 1071957878195994672) (lf 3252619) (lf 3252619))) (node (node (lf 14295408787) (lf 8486529194683838267446) (lf 14295408787) (lf 14295408787)) (node (lf 450611) (lf 1130531062973005892) (lf 450611) (lf 450611)) (node (lf 122610245066955) (lf 999900282413105174) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 7969903275824812474438) (lf 3211569) (lf 3211569))) (node (node (lf 981886983952621714) (lf 9150621008329054142554) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224227823600260169882) (lf 828759097586614280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 61029942616135) (lf 7453277327278972731424) (lf 61029942616135) (lf 61029942616135)) (lf 3457387)) (node (node (lf 2886000675) (lf 1130512368053829652) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 7453205258689818394636) (lf 14161633475) (lf 14161633475)) (node (lf 1958065) (lf 8191327236412815376420) (lf 1958065) (lf 1958065)) (lf 8633913981795782049820))) (node (node (node (lf 1122313) (lf 8043618180232095678508) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 1130500274902138922) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 8560145015501272629268) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 8781650074967428808752) (lf 3195149) (lf 3195149))) (node (node (lf 12416376981) (lf 9150539925943575281722) (lf 12416376981) (lf 12416376981)) (node (lf 34638307680279) (lf 1103509466550960216) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832853149) (lf 8781650060673777647638) (lf 14832853149) (lf 14832853149)) (lf 3440955)) (node (node (lf 121506572230805) (lf 1130494775062216712) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341815) (lf 8191210127429340741640) (lf 4228341815) (lf 4228341815)) (node (lf 131407143297191) (lf 7969885240535582031904) (lf 131407143297191) (lf 131407143297191)) (lf 3408249)) (node (node (lf 6778298403) (lf 1103492969447112726) (lf 6778298403) (lf 6778298403)) (node (lf 581699) (lf 828759097855049740) (lf 581699) (lf 581699)) (node (lf 2056419) (lf 999900283486847014) (lf 2056419) (lf 2056419)) (lf 126454307012636))) (node (node (node (lf 647215) (lf 9150566939844758159404) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 1130522265537675312) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 7453178242589612261398) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277079) (lf 999907981276201030) (lf 3277079) (lf 3277079))) (node (node (lf 14564139169) (lf 8486457142587358347328) (lf 14564139169) (lf 14564139169)) (node (lf 105015642742935) (lf 7305577260705321746440) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181475939) (lf 7453277323980437848090) (lf 7181475939) (lf 7181475939)) (lf 3408201)) (node (node (lf 2214846487) (lf 1130531058946473992) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 8781650052977196253192) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16712016101) (lf 7305658340891777351716) (lf 16712016101) (lf 16712016101)) (lf 3383707)) (node (node (lf 1324114368627269666) (lf 1130512368456482842) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 7047159879) (lf 7453376395475658784780) (lf 7047159879) (lf 7047159879)) (node (lf 25233924200) (lf 8560199068592405823526) (lf 25233924200) (lf 25233924200)) (lf 136350985551916)))) (node (node (node (node (lf 1335429) (lf 125357211287616) (lf 1335429) (lf 1335429)) (node (lf 10994736881380318609451) (lf 1130531060557086752) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 128657491845314) (lf 7453178241490100633620) (lf 128657491845314) (lf 128657491845314)) (node (lf 1810621) (lf 7969885246033140170794) (lf 1810621) (lf 1810621))) (node (node (lf 14161191059) (lf 8412580088802280210486) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622125) (lf 1130522266477199422) (lf 35737416622125) (lf 35737416622125)) (node (lf 16644776148) (lf 8560036930209727168534) (lf 16644776148) (lf 16644776148)) (node (lf 3260711) (lf 8781560010671462629438) (lf 3260711) (lf 3260711))) (node (node (lf 120407194837147) (lf 8634103163766457532500) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814563866) (lf 7453223270889304653832) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 59930162274341) (lf 828752502127362080) (lf 59930162274341) (lf 59930162274341)) (lf 3391845)) (node (node (lf 1318945) (lf 1130531059214909452) (lf 1318945) (lf 1318945)) (node (lf 5570601027) (lf 7305586270103599759372) (lf 5570601027) (lf 5570601027)) (node (lf 7449960551) (lf 7231979450987862016036) (lf 7449960551) (lf 7449960551)) (lf 9150359765465805717532))) (node (node (node (lf 4630814725) (lf 2031736) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1130496976098770982) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7453277320681902964756) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 7305793455477668479024) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 9150639002936354357302) (lf 14295408773) (lf 14295408773)) (node (lf 12550856883) (lf 1103500669249847366) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029675210) (lf 7453340372176197894166) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375413) (lf 8560289158177139441734) (lf 3375413) (lf 3375413))) (node (node (lf 51129505521691) (lf 136354743648356) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953559213) (lf 855785093397463048) (lf 12953559213) (lf 12953559213)) (node (lf 56631493189671) (lf 891813892027105312) (lf 56631493189671) (lf 56631493189671)) (lf 3285391)) (node (node (lf 11208532131) (lf 1103509461987557396) (lf 11208532131) (lf 11208532131)) (node (lf 6778691653) (lf 7305649320498383061004) (lf 6778691653) (lf 6778691653)) (node (lf 811059) (lf 828755801064947750) (lf 811059) (lf 811059)) (lf 8412580074508629049372))) (node (node (node (lf 9887652997286160605188) (lf 8043645201829859950636) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915728511141) (lf 1130511270018580522) (lf 103915728511141) (lf 103915728511141)) (node (lf 51133264076869) (lf 8191246162823429537812) (lf 51133264076869) (lf 51133264076869)) (node (lf 3162383) (lf 972881985465417790) (lf 3162383) (lf 3162383))) (node (node (lf 14563942551) (lf 8634058113476532584506) (lf 14563942551) (lf 14563942551)) (node (lf 1396149973036711958) (lf 1103512766159634536) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1826911) (lf 7231844337501482516506) (lf 1826911) (lf 1826911)) (lf 3211583)) (node (node (lf 103914654638221) (lf 138001058430984) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405471) (lf 7453367386077380771848) (lf 106115691405471) (lf 106115691405471)) (node (lf 8781695141208057757862) (lf 7969903254934091546656) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506553)) (node (node (lf 125905692565667) (lf 1103509462121775126) (lf 125905692565667) (lf 125905692565667)) (node (lf 843847) (lf 855785093665898508) (lf 843847) (lf 843847)) (node (lf 1859763) (lf 7453340380972290916390) (lf 1859763) (lf 1859763)) (lf 8634112140179386712092))) (node (node (node (lf 1140957193) (lf 136350985551916) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 138001461477438) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 7453205264187376533526) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244315) (lf 1044946176573243466) (lf 3244315) (lf 3244315))) (node (node (lf 972878685320429716) (lf 8412697187890150195264) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653869361651925158) (lf 6124994647185017716744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504023779) (lf 909828290133966874) (lf 15504023779) (lf 15504023779)) (lf 3244363)) (node (node (lf 4228112411) (lf 1130485979237498892) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421873) (lf 6051198665889813790732) (lf 106115691421873) (lf 106115691421873)) (node (lf 61030211084331) (lf 828755800930730020) (lf 61030211084331) (lf 61030211084331)) (lf 3539327)) (node (node (lf 100617059360931) (lf 1130531060154433562) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973254153) (lf 8781541968785162420236) (lf 5973254153) (lf 5973254153)) (node (lf 136905775456441) (lf 8560289140584953397286) (lf 136905775456441) (lf 136905775456441)) (lf 119858981978166)))) (node (node (node (node (lf 1597603) (lf 1736788) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 1130496975964553252) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832722117) (lf 7305631310497920057364) (lf 14832722117) (lf 14832722117)) (node (lf 25636487230) (lf 8560262121186212380714) (lf 25636487230) (lf 25636487230))) (node (node (lf 12013756563) (lf 116560447045686) (lf 12013756563) (lf 12013756563)) (node (lf 11215908654132681342992) (lf 1130534361105285182) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909905947) (lf 7453250300183650320406) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 8781650082664010203198) (lf 3195179) (lf 3195179))) (node (node (lf 102815008776339) (lf 125358956118106) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399648939) (lf 7231871349203642138632) (lf 103916399648939) (lf 103916399648939)) (node (lf 13134568224772871192612) (lf 828753601639006240) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3539301)) (node (node (lf 10805829789) (lf 1130491477332590612) (lf 10805829789) (lf 10805829789)) (node (lf 97322144410151951708749891) (lf 7231817308207136849932) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7449927727) (lf 8191210142822503530532) (lf 7449927727) (lf 7449927727)) (lf 100066027552796))) (node (node (node (lf 13221568645) (lf 136354877866086) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1130507971215212582) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 909828289731313684) (lf 5704933443) (lf 5704933443)) (node (lf 3547567) (lf 7969885249331675054128) (lf 3547567) (lf 3547567))) (node (node (lf 3691175955) (lf 8412580091001303466042) (lf 3691175955) (lf 3691175955)) (node (lf 12550824083) (lf 1130534361642156102) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956382669815962) (lf 7969876227838769135638) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506485) (lf 8560289168072744091736) (lf 3506485) (lf 3506485))) (node (node (lf 51129505521685) (lf 1130480481410842632) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564735) (lf 972878683709308936) (lf 1564735) (lf 1564735)) (node (lf 13208337187768711561254) (lf 7305766425083811184672) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3359091)) (node (node (lf 11476983971) (lf 1130493676490096662) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 7453232280287582666764) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056437) (lf 7305703377987562766374) (lf 2056437) (lf 2056437)) (lf 116558702215196))) (node (node (node (lf 95118293049477) (lf 8633941012189639344172) (lf 95118293049477) (lf 95118293049477)) (node (lf 846773498580123812) (lf 1130525563669954602) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12544200349672429731908) (lf 8781559987581718446100) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3293455) (lf 891820490707484740) (lf 3293455) (lf 3293455))) (node (node (lf 10805747849) (lf 128655343566906) (lf 10805747849) (lf 10805747849)) (node (lf 105015777091751) (lf 5903588682303826657288) (lf 105015777091751) (lf 105015777091751)) (node (lf 778271) (lf 6125057707475405668378) (lf 778271) (lf 778271)) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 1103490769484300296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7084410014100092207262) (lf 7969885227341442498568) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1908841) (lf 8560262115688654241824) (lf 1908841) (lf 1908841)) (lf 3375485)) (node (node (lf 1026915284114751620) (lf 1130493676758532122) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912860231) (lf 972878683977744396) (lf 6912860231) (lf 6912860231)) (node (lf 2007269) (lf 7453367402570055188518) (lf 2007269) (lf 2007269)) (lf 102266124582956))) (node (node (node (lf 3288473609) (lf 9150638997438796218412) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 134703731900490) (lf 11879702699) (lf 11879702699)) (node (lf 5973270551) (lf 6272631657866327261206) (lf 5973270551) (lf 5973270551)) (node (lf 3490077) (lf 1044957171689521246) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 126456722931776) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 8781325793804024987656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772475619) (lf 1071957876719599642) (lf 15772475619) (lf 15772475619)) (lf 3424597)) (node (node (lf 6375858207) (lf 1130494775330652172) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 828743704692031500) (lf 106115691323553) (lf 106115691323553)) (node (lf 13355938164705535475754) (lf 7969759141945038684196) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 105563585773596)) (node (node (lf 126455515504802) (lf 1130496975696117792) (lf 126455515504802) (lf 126455515504802)) (node (lf 1477237858288320520) (lf 8191327223218675843084) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 1121531563521933496) (lf 7969786166841337839658) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 128655075131446)))) (node (node (node (node (lf 1409359877) (lf 136353669906516) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649251) (lf 1130507971080994852) (lf 102816082649251) (lf 102816082649251)) (node (lf 1810573) (lf 7305649324896429572116) (lf 1810573) (lf 1810573)) (node (lf 3187075) (lf 891813893100847152) (lf 3187075) (lf 3187075))) (node (node (lf 1946329107) (lf 125356540198966) (lf 1946329107) (lf 1946329107)) (node (lf 12953460911) (lf 1130514570298343492) (lf 12953460911) (lf 12953460911)) (node (lf 12765570287955625000986) (lf 8560081966206000955414) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326251) (lf 8781541999571487998020) (lf 3326251) (lf 3326251))) (node (node (lf 837756402579759250) (lf 8486529214475047567450) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9224227824150620029098) (lf 8781397851398063046664) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1099005867797004452) (lf 7010528447911373914144) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3539303)) (node (node (lf 105563922088092) (lf 1130500273425743892) (lf 105563922088092) (lf 105563922088092)) (node (lf 15235326147) (lf 6051252709085342334988) (lf 15235326147) (lf 15235326147)) (node (lf 16040911023) (lf 7969885242734605287460) (lf 16040911023) (lf 16040911023)) (lf 7822257242551085383708))) (node (node (node (lf 11074183301) (lf 8412535047308448284716) (lf 11074183301) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 1130514568285077542) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 1071957876316946452) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 8191327243009885143088) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 8043735281518988918842) (lf 100615985488019) (lf 100615985488019)) (node (lf 169328146415636) (lf 1130531063375659082) (lf 169328146415636) (lf 169328146415636)) (node (lf 6241820701) (lf 8781541974282720559126) (lf 6241820701) (lf 6241820701)) (lf 3424567)) (node (node (lf 88521223397517) (lf 1130488177992351752) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211759) (lf 7231979435594699227144) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407277777063) (lf 7453367399271520305184) (lf 131407277777063) (lf 131407277777063)) (lf 3506547)) (node (node (lf 15235113123) (lf 138001058545686) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182341) (lf 7010528436916257636364) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056439) (lf 882806693175001126) (lf 2056439) (lf 2056439)) (lf 8412697168098940895260))) (node (node (node (lf 94568470126724) (lf 9150539918246993887276) (lf 94568470126724) (lf 94568470126724)) (node (lf 846773498580074636) (lf 138001058758704) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311307530437) (lf 8560289130689348747284) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277077) (lf 1044942878038360132) (lf 3277077) (lf 3277077))) (node (node (lf 14563844233) (lf 9150620990736868098106) (lf 14563844233) (lf 14563844233)) (node (lf 135802102669479) (lf 5682263782215928414216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826974) (lf 7453223280784909303834) (lf 1826974) (lf 1826974)) (lf 3522881)) (node (node (lf 8117414155484147122316) (lf 1103500665089097736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864796144030826654) (lf 8781559980984648679432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8121032805) (lf 8781695102167609573408) (lf 8121032805) (lf 8121032805)) (lf 3473789)) (node (node (lf 1368103) (lf 138001058578458) (lf 1368103) (lf 1368103)) (node (lf 15436669122) (lf 7969849200743446724620) (lf 15436669122) (lf 15436669122)) (node (lf 16577781943) (lf 8191246172719034187814) (lf 16577781943) (lf 16577781943)) (lf 1409068))) (node (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 134705745166440) (lf 11745452199) (lf 11745452199)) (node (lf 1540279456575832086) (lf 7305649325995941199894) (lf 1540279456575832086) (lf 1540279456575832086)) (node (lf 3244321) (lf 7969876249829001691198) (lf 3244321) (lf 3244321))) (node (node (lf 50031738724379) (lf 9150639008433912496192) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 7969687068957837836296) (lf 16711688377) (lf 16711688377)) (node (lf 15772442787) (lf 7969885237237047148570) (lf 15772442787) (lf 15772442787)) (lf 3408215)) (node (node (lf 14966595743) (lf 138001058463756) (lf 14966595743) (lf 14966595743)) (node (lf 869299194305118384) (lf 7453151215494289850380) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1126030764498763978) (lf 855785095276511268) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 128653330300956)) (node (node (lf 1400875) (lf 1130507970812559392) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 8781650055176219508748) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056411) (lf 1071957877793341482) (lf 2056411) (lf 2056411)) (lf 119859250413626))))))
set_option maxRecDepth 524288 in
private def p35314 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18047a483589f8f030c7e2c049003e26c27cfcf671422038c5414f99850a01b27b3cfbd03ba09445368f7300f23d9c1618a8305b2274c1048f9e9ecf3ef40ee825114da01e47b9824b14ba098c30085ff06b20d8c0c88f670cf53dde7de81dd04a229b41258a5d034e098c1618f991eed3f0e1498efd03c93f063a986889f7b26440ee8fbb1f5e2844038827b1f7a29747e08fc30316061c0c18acd13a627c409680811eba3dcc7d0806904d629140fa82c31f3f02e47cf86609f8707747dd827b0c023f0a7e0c1dd1f7609ec3008fc11f870d6c1ae4fc1932207747dd8faf1422004c7ce89f1025a3ef452e860904ba06bc522826b002e01c47b985ff0bfa062c0c3840f159a274c5608f5d01023ece24c8fb29f7f1d543364fbd932207747dd8faf142201c47b9827b045e18042ff85fd048608b45168013002e009c7ce89f1025a013c322861f0cd63ef41ae818b030e103c56689d31582020424c81069f7b07741ad8fbb8c1218042fe825b04be0a047db4fb984be3ede0d8822c9f6b1d543284fb3820e19b43118fb18ca201a27d7c17d0c0209ec1bb835c83bb07745414fad832201a47b5867a9f5718042ff81229f2b0d8413d838683bb3e547cd81dd14da3ea61b982a29f4f18ec0244f9b8c0205f41ba835c83bb3e0452e81dd046228b4119899100763e545088f9b1f4b04a402f4f9b80f23dcc1318f9b03162b347ae8fa380d23e863278f9f8c3e19ec0c94f9b84c618041ae83631f353e760c18f509f2b07747c08a5d0c02098413d8a6d046208cc51689910076017c0948f9506b20d8c1ba8a111f3701e47b981910d0218ac35582989f2b3e0452e81dd04f629b41188a2d046626441428a45034e098403582c305b23e544e94f9983ca1a2430f863b00ee3dcc7c88f97800201227cac03b03a6004c7a889f102da3e4e0408f9181723e3e0f28f8d8cce1cbc3474f8b817201247bac6610ea618ea32dc7550cb53da65608f0108f62ada7a4c37515051d963b3873686b70dcc541420980f602043b242078c5e1a420eec5ff0fba07740c584d3159907760ee85fd0fca18043eb8f8114ba081c104835b10d2161c27385ff0fba3dd42e585bf066e3d241ac835d05860a1413d8a4505e629b40f2868d0c4e194c7b4806900f201dc50880e312d13da67ae83fd0c3615d43b487238eb61c8a7a4ca8306c617f43f286010fae3e0452e82071eea0dd41b98a111ed229b20eec6010fae17fc3ee86090c0e061c7c189f101fe07743b8815b1e923e2406383869f13061c7c3c27b00d93e1634880690c5e195a7a4c6011e920d627c1c6010bfe3dc27c0c6010bfa3dfe14082289efb3b9c56641dd9ef62a0a0eac1d5001e07727bdc60105b20dd41ac4f7382c618042ff816502ce3dca7bcc1a703c93dd60b185ff1eea3d927bbcf4913a53dd630085ff02ea05c47b9c9d313e23dc604881269edf0a4c7b6c0690d4a3dae3a9864e9ed317fc03c82930d4a3d9e30f864f00d23d747b2c4dd15993d8e094812b025a26c44c88f618072017a7aec5ff0bfa10ac2138f4f956e3c04560435b86b60cdc7a7827b0fce3b2c2ab85aa9e9f3d3c300836103163d745664f5f9eae28b27aec5ff1eb7134c3ee4f57835e07d21adc35b1e9f3d5c2df85b71e9e0bf42fb4f4f9eae3d3c2f98a829eaf3d5c3f385571e9e120c19b86171eb33b1c2f24f578b8e16dc28f851d00863d5c56885c70b7e0fac55b8ee91e9615327abc04b12d13d56008801703a53d4e01b804a8ecb3d444f846398eca18e43abc7570c093d3e7a48f4e9ea318042ff81269e9f2b244e985ff08ea2b347a6c18b09c13d2e16b8a829e930b64541435b8c020d6417f8a8286b30d6c03583589e8f17f4360c2890b4118de31b86c09e533ca43614f45837206ec2e94f219e421b0a7a1c7470d631d6c35846358e9218d436e83689e830a341b44f3f879e11f279ec5d505fa17e279dc5dd0baa0bec2fc4f1f8baa3c7a79cc1b500313cde0c584de8db30dac16786d90d771d9c35d4f3589961842798c32d1e613cce19685d51e63180476c4f2f898e1842796c0ad02b53cae3b28f298ece1aba778c2bd0d67181477886b29e4f1364792c4c50c211cee39d85b28def1d2c37b4f238e0a1c2c36547018ece1c02790c7670e893c7e2b285f48dfb1d9c37e43238c020c8419182b5044d3c6678c85d29e3b1d2c3594f1b853e01b278cc013002a140278bc1bf0506089a76dc5c70b723b6a78ac3310c213c4e13f82269e23175c28e4f0f86820b32786c4851e1710cc22b4be597ca08e47194f09836606c477c4f0786423be40d88f058502089a781c1b104920892780c3a1081d3bfe14a8efd8d123bee3a986a4864b180419583249df318041924ef78312136a77ac32f0c21150639786668a730f6c29c85410ba53bce30287111de31d2c3ae41b5836606d42e94c598bfa103a603cc59180e11dc6274eef89223b9c77545fb8baa17ea776c06b033d3bae4ae849912c53ba61cc83da9dcf05fc26e4ee58c0a0da43ac875b0db53b8e2e485bb1dc3133476fc3330c213b762e485bb1db70cc476cc4cd0c213b5e24e86050e023b563b387569da70a0c1144ed1836e0892767c5e70a263b363a3870f8eb61c3a765c5e71d93185c763c7451d8b1d9c3b24ec381320482760c4410886006275fc2ad06720c2a75ec4390939) (ReplayFast.packedGroup 6 0x193c329861f0c4e19ec332904b13ea0dd41ac82c30171412e81a860101720b0c1ac836303294126161835906c60a62823c5ff0bfa10a42169045947e3c0451d50439dce2902820c07701c6251a81ac07b010240d281fc5ff08f61384520503d85763ca4186503b8ece1b0a81cc5290a622ad281bc07700e6105449b50359f3a2762819c5ff0bfa3c0420a8984a06301e403b8940a05f3d0c2f3502d81c62522815c16702da275252fc69714be0a524bac23112e940a600f8048a04f18042e585bf02fa3e6c1798360a04b28fc2988aaca0471d543234f6d9eda0a52810c2c31ef1407e2ff85fd13b227ac2988f0113cd3b562d986051daa1cda80ec64f0d2a01a408082108c7318e430c501b8a261d962d987650e19406601d805ea02f40640c38fed14ae18040b8901700d23dbc32983630c4e0d6434682c303d5406603c807713ee032c4a45017830e3fb452b849902e23e0c117862300d201dc039894912f2400480146238ca2194c31186270dda1a340f38009080140560d38ff120270834808c68b201f1d5434b46ad8d5a1a32806ca3f12ba3fc403b8efea0170594096900980d20144803c64f0ea61912802c07304720a52801c03100bd4006304860701963ffe062815a9ffb182430380310066057a7fdc429085a2ab27fcc6271fef194c0344ff58d123fc27f9c1a104593fc60d381e69fdf182430085cb0b7e0bcc1c383589fdb17fc2704feb802608b27f4c28104593f9e7e489f89fcb17fc2fe8429085a3f7e5328f0114c53f462b983910932101a7e6c23300e63f424dbcf0115611e1e33280b8841307741048787050a182430089b71fbe0e1c1ac835d05860b9c0b1818b03063f327f1c9e71e0227aa7f0c0810c553f7e1428fdd82fa01b27edc049000202e27ebc03500953ef63238a5f8eaa1a9a4dbc1dd0412297c3c3cfbb1f020a1430486070c0217fc2fe82d71f360d840fa81630316060c00b81a1035e057420789b713f227744bd8a19148e29a4532812d093208dc3c349b79f7a3f5c4db8231046625d27ebc269140e261c4f58abb00f204b42178fa29f7b1824303815d0bfe25e450b89db13ee295452b8239025a12643c34209850a08240d78fbd03ba18243008f9902c6062c0c3818302fa0e1c1ac82c31fad3f567ea80688c5718ac0344fd98e8619927ebca5f1f9b09a44df89fd13be020403c80b91f9a3f5633286ad8e86194a315c62b0ca918be31786ac9fa73f4c4f6817513653f4e0b6817113993f461348f6e9f9700ec0e94209850a08240364fb393b605b44dd4999829a3d82319c7530cc108263198609050a082412b81dd02c6062c0c1817d1f6609bc7e58a1913ae27cc5148079085e3e8c094812b00be00e44cc4fcb83ba0a1410486331f66060c0c585ff0bfa3f2c4ee8a69082a29942b98499104d3f3e01080751ed701240348f6b0c753f2e0ee8285041218cc7d981a502fa060c0c581630c12095c1188fbd1f9601e44db8415140d3f2e1378fcb0d4a187c3278fcd94fa10bc0344fcb84de0a527e1c2851f7b0b5c0fa4fb3850a07d416b8a4894431cbc33849b784de17fc2fe84290ae6219410686970c461944034807913aa126450546338c120a14104825703ba18cc16b81f1136e28845128a48944326dc00b800f0bfa171c2db841d00960f6c2908a21039220ca510ca21128a0f945114a258c02080c402c58f100926de2fe87e50b1e1f8a319c0131f3a005c0078609050a082412b81df0c0217fc2fe833706b20d841b1805f02c6062c0c3817d0252103c31989bd137626d44e689b704d23ef2319c60904ae17f47d98a250ae618cc3fb4a2584de29945128a0715763ef61188079085e3dba319c6010bfe17f42b987e5100e209c15682cd0d7a18cc362830d093228a41188a689f6727dc52389db14ae295403c8269010210bc7d942098c0217f47e141dd8c1218042fe81dd04120d6c1428fbd04ae3f0e0db822c9f7b0d6c7c88a829f3f0d8c0c84f918c020dcc7c3c2d706b13dce018804a86b708245168a450346077411786090c020d6c030806502c63dcc5088faf14da095c140836106ba3dde16183631f850d6e52281dd1f7a3ddc536824714ba09ac1048a2d034618047c381870306274c4f880811f220d6c1ac4f9185863e427bec68f0c5718ac33380b89eef08245168a45034607741178609051a095c1408f771e9201e45088f9b15053dde1408f5d00da062c5664f4984ca18040348f6f0ca60d8c31383590d1a0b0c0f242099f7a077411786010496094452e8a6d04c608240b1818b02fa2b345088f5d00f201a432986270d1a3d245228f6f1ef23d2e1b18ac985860d62104cf990bfe2a0c1048a111ef6274c0738ac908ea3d92104cfbd03ba09445368f4b12d201dc1258a5d148a069c10481291f5627c4131822f0c023ddc1ac836305261a9430f841d082a187434a8aab1582082c011838d01f6002a7b3c5ff1ede3d747be4f4b841204a47d589f11506038c06e8a11025626c27a4c285035e3d2c0fa42099f7a3d9c5088fc913e23d2416181dd04a229b41258a5d04c63e7c30f86610d123de452282e713a608247e3c16d01713e7e7a48fbd03ba09445368f9f12d201dc7b38a1104962974131822f0c02172c2df863b0d4a01247e38293003e0d8c4d8835d01b20a141794fc9827e3eaa7a4cf671422)) (q (ReplayFast.packedGroup 6 0x1ac7af41fd80d617f40fe85a1035e28b289dd0cf215a05e40c1816300d617f489e85a1219e11ec2a38a89140644ec528513d952e284452e913b84da3f3a856cf83030a27340c189c1222226e4856912f80d617f42d08547224627141f589d0a24701ac2fe853f0b4144460bc818503063e0c0b19111224626d44e089cd00ea09c488a80690ca61d0c3468ff380d617f43008f7903ca3fcc4dd512382f2011c8979123227301d481889f8a24744440b19123226f09c47c5513580d617f43008f7903ca44ce7f989f69f173f6c384869103ca00140018f8aa25f44440c2816300d617f4300912304e244cc8978fdb0e121a447bc81e51fe6295a7edc6430cd23f6a899d12304e244440bc816300d601d4037897320e243f44cb89f700fa3df47bc512fa24609c4888816300d617f4897872f0caa1a3c0f5852500d21684898c42f1eb944be8919111224a44ba356c6ad03d544be0bc8613225b169c5085123a222060c0bc81630bfe180483989ff00ea012431d863f0ea61d0c330867f224544ae2ff8601067a21f2894c5a91595449e5038f0114054496340866702c617fc3009123817201ec09281290325448639786d2a23327dc87689f2a227058c2ff86010172064403d9112a22344440bc81831f0626d44e0807504e244648878f8302f226d40c189c106ca06144e6911502c6447e034911d8c9e1d4c3528298a237169c4e951199f0644644b7801d030a273488a8183138209c40bc89b500ea058c03580690c9e1d4c33d86450bfe180488d8125025206440278363045e0a8a88dcf8302f226d40458993026a014288ccf83030a273488a8183138209c40bc89b500ea058c034864f0ea618ec83890291325445e87e896ea22b17fc2fe84270856272478089c4a22305e40c1806b0bfe17f430082cb20e627fc03a80490c7618f43a987550c9e191c888826504d62984525907921fa08b411789810026013c889c129024944460c1817913fe01d40c28a9102c617fc2fe847b15123c04546842700d1443e53082cb13793e7e0b1806b0c1209744f98f9f0545443613581a70bfa1954347806903da14942c885a11eba2b32885c60104f641ea884c08102da0c1c165810521ce3f6433751079df622ea882c65704163ede384869c943317f43008a191f6e291a881c2d9213d440688089f0a1db06c48765101860e297236ac16f0da943fe0d8825aa1fb17f43008247045143ee82385a514891b561a481050daa1c243395007a00e01a287cc03b049643de0d881d2a0ef01d403789f520ee25da87ac07f00fa27647c189b8a1e7291c1838a609f0f18047c350f1a16a0db2877c129025a42e44bf50ed8bfa1804121822aa1d704a40c85043a08606427e1c1af1f851e9619e87a4a1d3410432450e7810202e2872c3070415438e300818321c309ec1ae50df80ba097286ec27900d9436e7a8808b02c1436630486070bfe1804006803f00760494093817902c1435e19e8368a1ab18242fe860121a7097c12e90d184ee08b2867c5fd0c0242ca866c7690d8b1d6c36250cb80ea059c0c880b921933f6433f50c78e5e1a6a862c0330095430e1cc83d8a1831a7485fc7090c9942f612882a2a17708bc14b50b984a2406285bcfaf13b942d63a486dca16706dc13f822ca16317fc26c50af8d3a002c384862ca15b184c4e950ab84f207d2854c5e7214f18143a3875b0eb14296006803102c20492851c60901ae03741c050a184f23d5a84fc60106e60d6284ecf7b14611c0e3ad8702a13716342a650998b1a16aa3a4c74b0e91425e32b8068a12b27847c189c0a12717f441650919f06277a37ac75b0de9423e15482bca10f103c5465085845a292a77dc3630bfa180484390848d2b1a5477d8292a11b17f4300908ca027069c8098f78a11b421c45d508b8bfa18047bc81e51fe6276a844c37313bd421e1a385fd067a224a842c3411109420e10886990d2e1d0c3aa868d0d4e42067bc8341053141fe15482baa0fb2a342148a96a0f317f43009078a0f7060c1b05079845608a4009806b1ea141de0bc8fc8a0eb15647674f8383023e0a838c5ff0c0241c2839c5ff0c02007400f8981134a41c60458143024941be156834706191b0e154830d0d861d9c3a285e6a0db276c2b989ea9dd73bac49f506b851201b226ac10109aa27b2834c5ff1dcd419e1318265145d419652d83eb14a1411621584272089418e300818705b20d82830c08b1f392656830899512da04ac4b84995826a04b44ca5061932e27540988972a0bf01e44b9505d8c020d8417c835ca0b7281c0b389c8a07b0aa481e502ba05626cc0b289b4a0b3058c4fb816502ce276c7c189baa01b1554780900c9f6b08340348fb50d2d412e3a9869492eb412c4ba8978a0af40cc824c01d0091189e2ff85fd14aa3c04528461f84d201a432986270d1a193c30f86a520913d2614086010bfa08a4116822f03423d22824c60120923de282ad033003a0142829c1a70a6207b2828cf7903d614c4528504f8e861a32826c07700e624da825c2390466285a821c67f20831d0c31f4fad8bfe17f44ae8f0112b13dee0ee82690412180482390412086061c7c182d91ef627641ac89f506c60594063899b02563eb2821c209208217fc4dc904b02ce05d482189f4a08301e482089f4a09708244dc903503ba411c134860100d2) (q (ReplayFast.packedGroup 6 0x2dc4ec85ff0c020c1c35584d311651aae03580b503d227d48138a3704da05fc520904503321aac518837d14691aae0b180771ede0cee1178233046208064bb9019142507a6100833b03d21aac4cd82c3213e28d24cdc6ab04020cec0f4818b1482411481a80b713b201d40b1806b21ce432c333812d0e5e25dc32a90fd00d228bc13785a714891aae19d820103d201d40c780b502c628c47f78f7b0b46290c4cd804907e2007451c841d12ed07a60c581e9143a3e8433f86810e861cbc34686ab00d643bc50c8a6904d63fc423d852507ba298a877c07504ca0a627d0c16300ea065250ec07502c641c44cdc63f0e8619fc0ca41e983d20b0c0c58075016e427c4ef8a7d0102266c50e8021034641c431d87530c3a002c1c4847b07b229d24cdc0b713be01d40b190ed21de29240c88fa104d61a04034872f084e10ac325905514f107a605b816320ee266c4ee89df06e607a24cdc16320ee01d404090e7219619843338129025a1d4c39781e90c761954347907113360dcc4bf90b9143943d61508382a15b0c1c1a442018c020d8c10082c306b20cea842c01d0046260420e8a86a08f01ac2fe86010342069c842433b816e063c05a90b1031908061b18075016a02dc0b1820103d2276487386610cce1d4c397863b0caa0cec0349047142641c60108048a08f01d4024801b003a25dc85c805f1462092c8334f9f803a41c219dc06b0bfe172c2e385bf0bfa411c8228a45148216840c582f7146e44ac1b28efb07fa28c451f90fb1e0215420f4c075016e058c83b833b13ba07a44eb90ed13b609ac7c541e980ea02dc0b1806b0bfa068c7c58fdb04e61c244f8869103d10cee0b19077067601d487386610ea618ec7cf904912f541de03a82651f153e7e0b190e70cce1cbc34786610ea618ec03a806b0bfa3e7c7c5804904e6000c0108fd503d307a429285a0a0e304b40274fd594ba43b45164f9f82c6439c333872f0d361a3c32a807500d617f40d3826b00d207b429282a30b4208bc106820b221a1644183818b152d266e0b1806b0bfa28640d3826b00d207b47f285250b4229b2100c2010c12181c0c780b702ba0cee0b1833b21ce19843a9863b0cce1cbc347807502c601ac2fe8f8b0092099413582730006008450c81e921fa14942d08a5c867701d405b816300d63e2c132826b13ba43f44ed42018c12181c0c780b702ba04a403a80b502c6276404090e70cce199439787430caa19bc08281070402105451f420182c6172c2df84991482062c17b8a371df60cec1fe8068816f058c03585ff0bfa18040c1818502f2444485680b7040241dc51b8a4113ea453c8a98a2f20f208b41178013024a04a44cd83651462449487e872f12ee192c027499ba29e41dc0c890cb0d0243d4397899b0c9641c40278976840301ac2fe915f229608024cbd14915591e1e20a8a548403433c05b90ad02f2060c0b18201149627dc03a8f9f00d2194c4cb874300021e1a7cfd0cf04ea099c52e85a7148d265e8568179219e27dc03a8183149602dc0b1806b0bfe180432786530ea61d0c322867b0cca02e4889807b06c60d940928a4702520a8c4cb822f009d08067cf80b7215a060c0b18201000241cc05c826d1fa908067cf915f016e42b40c1816300d617fc3008201024a004c03d80b90cce1cbc32a806904da09bc0fb8a970a8e44ea7cfc179008e01d4818806f1f3e27e2100c179008e080489c818304024594094817902c601a432789970ea6458c33d8233032627e28b2c26d04c62982100c1290306058c1008f9f132e01a4136826f2287169c54b4997816e42b40bc81630c9e194c3a987430cf6199405c807d032625cc83889969f3f424c0bc807512e610548a18a06840304a4867909302f2058c026806f22c608bc100823700d2193c3a9867b1f3e06bc86c81d2a2c701bc8af90ad0306058c02786470eaa1944034847b04da09bc5448a9722c3151c1ee515fa19e02dc8568179030a060c0b1806b0bfe18045488a0b14ae01d4136915f00d2193c32987530e86191433d8665222602e41b1836500f6000403e8a69024a26b4151812920e208bc027898aa2bf06142ff85fd22b6457655d81fd9e02103c558839b07ca2a8a05bd0ad222205e40c2818302c617fc2fe82c303fa29045488a0b219e01d452b826d1ebe28a401081a51f9e012431d87530c3a456c55d840f071202dc005515b80d617f4212842915622b348acc5470b4145562b98aba83fb44440bc818302c601ac2ff85fd0c0207f483b8a3713ea41148a79153145e41e4116822f0026049409491550eaa191c027897721fa28c41b2915784ce3dba8aac6510cfa01a419f8190a2a744448a79045030628dc83b816304da3daa8a8c5a71461453e00e801f12ee41c44cd514d9e0211ec51d50458bfe17f482241fd80d617f40fe914b884e10bc2158f5d0b42151c8918aad156a452620883f11535451e03a8048a28b09d452e51438ae644b28a0c077142f0d9414c41fd83fa285a89fc5ff0bfa2a3489ecf01227711ec5444a17a19e0b0c0bc818302c601ac2ff85fd0c0207d40098017024a103c0948a07151a295403a826d00d2193c3a9867b068206420fed0cf0586424c0bc818302c607f42b98a4b13ee09d47af8fcf142d3d7e0358f5683fb0b0c856806b227607f423d8f5f0a8e3d5c5114f5f8586) (ReplayFast.packedGroup 6 0xf6c5584f9f9f2607a40c38f9f21de445c0c38613208d445e2178163030e3e1429886130a4a01ac2fe86011512292c116801707bd415624c8a649f3f07a40c3817b1f3e10bc05b816320aa27644f089d513ba0d9489c4f9f885e3e4c05b85ff0bfa3e7c84989d9222e41b4780840f13ce44ee1cd911987ca279288bc0b702c601ac2fe8601045a005c0d08f850a4a14c41ed89e69f3f10bc7c981e902f6058c034864f0ea618ec82a8f9f20e244627cfc42f1f26058c03490550c9e1d4c32281e9030e184c03585fd0c02292c11490fd045e3e7c4c050ef8c2628da82ac42f1f26058c03486530e861a3432887550dda193c3a9864503d205ec0c385ff0bfa43bc780840f0736105488b913b223626140969054a27728e44bb8023226f04b4028511b8a623fc288bca03222b0f9450050ef885e184c546908b8932415e2b984048d5717fc2fe86010d5627fa81ac573119d3e4e0f4817b030e0d9c05b806b0bfe17f4300807500ee01bc4ea89ff141628444fc897321fa10544fb86ab940e0c1c2b98499119d07a61b381e902c601ac2fe8601137227347b391150d5626ec11680171f26274c13990351f0a01dc0379117137940d6292853107be27127c9c1e906ce27342fe806b137244547b381630b4214947f98f8504ca3e4a7c2cf8503cd1aae0f48367139a44544dc8f6702c601ac2fe826b0d56274c2d0852503ce1a44384865700d23fce03b8f938b4e26f2355c1e9137209ac1b389cd222a02dc4d9816300d61aac4e484990ae6184c4e09027136a01d403486510eaa1bb420246ab8bfe17f4780840f138a16461cd83e513850d9e0f481891372062c4e0817f136a172c2df82f706ce0d9477d899b137a446c7b3827100ea058c2c886910e12195c321806907fa10b482b89c88b2309c41a081e486cf07a40c489b91ece02dc4d9818b138209c40bf89b500ea172c2df82f702c601ac2ff85fd06ce079c29285910b4226f44e98531138a3c044e4842900d2193c32887530eaa191434b86ab13760c1c2b982108b233d9c4da80751382058c304828d0706423489289d30b2244e27b3c06b0bfa18040d081a7045a26ea1b3c1e90312062c4e080b7136626e40bf89b500ea0d9c13886890ea61a947b38299221d3d9e0c481e902fe26d403a80b7136626e40c589c104e2058c34887090cae01a434687430d32193435589bb034e0c1c108859322351aae05b8189136605fc4da807500d617f4300822921fa08bc7cf896e86cf09c40b1806b0bfe17f43008ff30d221a2434687090ea61d0c32b86a50da201a41a48307137608b41148017045e103c14989c9137a10a488d41e98b9616fc05a81e90d560d9c7c9833705960bdc8458f6721de0b2c05a903522230b2c2ff84d3113142fe1659136a06b0cdc05b8601031a29f4534837d111642fc43c4f6783d21aac1b38f93059602d42e585bf066e0bdc845827100ee444c7b390ef206a2b32877c2cb21de422a81ac2710c0240d452b83070fd140d60b1806b0bfe17f4300822d0452005c117840f1ede10a455d4f6784e20b2c03b9113211602dc0b1806b206a444430985fd0c023d9c880912d845e08a2889c06b0bfa168429281eb9dfa07aa845c271016e01ac50c908b0d121d4c352861313e2169c4ee8077053144462ff86011f9b134c43e4f93816e44444f081e913fe1aac82380b500d6421488983671f2629bc7e6912d152e44ec8878077224944ee2fe806b0b4217fc2e385bf0b4a44ec2a8512d816e278482380b502c601ac2ff85fd04e610bc89c910f227a079c34887090cae01a4896806f151a260424c90fd11e215cc525513d8bfe17f42988a8922773c045468499101544e61398077223d3f36823816300d617f4300819906fa443c03b8265224a2a5c2178f6f045e08a45258fcd0462260480c8a1ea24b099403585fd0b4214940f38efd9dfa0a62888c06b016a07a4842911306ce1aac05b902713aa4494888826504d627e44fb913385423e02888c16300d617f430089fd06e627e403b91111422168429282990d521d0c34681e71fe244ca89ac22d13ed44464fc842f1e92187c4fb436783d202d405b806b222242141b389e1204e2752842c17f031627fa1b3c06b016a07a4888911306c61aac8928f9306ce09941399143221d0d9e7c982c9208e020484281e70d221c248968a8d084e0d9a896c5ff0bfa44f2842c06b0bfa14942d08a970a620f74544436782c6195c316806900ee42141b3800b0db60e4c1ca912b8eb61ce42d94f93a08e058c7c9826504e6450c53051258d5607a405a806b0c02409c1ac82c3206a0994139912d13f140d60b19034a2272a448138a0aa2231aac05a85cb0b7e0cdc16582f7221942fe138806b0bfa180418380ff14ae08b411490fd034208bc4c581e500de007402790bf0d21443630090fb867a1fa2877c2cb04e2058c0bf9035a1ce199c397868f22693e86117820a9ef71d0c50ec66521cd28664f6817f13a91aae0f480b5016e01ac2ff85cb0b7e17f44ec89f5204e05fc17b8a3714821aac4cd8499229a28fa4cdc34122551aae0f489f502fe2904822806b016a409c51b85cb0b7e0bdc05b89d902c617fc2fe86010d5628bc1168229002e08bc2078a3f0932222c1508a3100ee455a445c5ff0c02222c1a388b28d5707a44fa817f148201ac05a9027146e)))) (q (q (ReplayFast.packedGroup 6 0x422c4e1914b060e07a4867911f02c6445403486550e5e1b4c1e1836700d6171c2df915122a716a42a5515183f60a8c16183630691452e0f490cf016e41b6849906d13e145262b98406a28b0c1476a513f83d2433c30990b114ad446619c8190a22b09b48a249c383d2433c2ff85fd07f6103c20884151386293e1f28a4e9387005c84589c307ca184c55549c3938605fc8a449c3a22a09b488f80b7138606244f68aa3227e262a4e1c26d223e02dc88c89c312de26cc89fc0232015446605b81e9223e058c13680690ca61d0c332806b2232439c891c2c303e9447e845842d085642c4566508b8b4e0d9a7b4d085152205f45054a6b9f2229f24e8cf91137d0d9e0f4806b06ce27445308a6b041127460f4836700d627447f28a6d14d7448c1ff8a6b07d6298a4e8c1e9219e0d9c523826d016e27740b1806b0bfe17f403486510eaa19b434b86ed13a2298c7808a6500120ffc5368f5d8ae6100a1ffc5fd22b100261368307000e002408583ff042127461b389d1141f0fac53549d186ce07a48918a6d0c2642c453449978c2629a21b3c1e900d617f47ae85a12246151c7b4836702f605fc4cb8a0f07d62b2c23d89d0941f02dc0f490cf04ce058c03486510eaa19b44f38ab114a22714183808102163db424c823320662ab24cbca0f15622ad42138996941f10ac1f58aca86cf17f40358f5d03d2448c2d0854706ce283a7b4cf5d03d201ac2fe85a10a8e448c1b38f69141f283c1f58a029ed33d740f4806b0bfa16842a3912302fa447a7aec1e9219e08248328367016e058c2ff85fd211644fc4f88a11220205ec0bf89d3159a02047ae80690ca21d54336810b09323da289fc0b703d20d9c10490cf20ca422c849913f0ae617fc2fe8613229205fc5038f01081e280c1cd9114a29317fc2fe915ca27f27dc0bf912f8c26295a893cf011575422e8678163210a27fc4f08a9714962a440bd913d138201a432887550dda422c89f4f93846a3b52540c1e9219e292c2ff85fd00420694005820d071228762b9908686cf02dc0f490cf02c601ac3048a8106ce08242d590651f2608bc12b825b035e10540fb81f50a8a0b0c7fd80691ede194c1b2874313c2287488b4ffb9ff62adc2128ac0a22f2a440c489c09f2707a48678f930042012431f87430d520a5450b823114953e4e0f490b100d6445c514498f8c9e01a21b3d1271f2608cc0f4912300d617f42d0854702c644bc55a8367131e109420a8abea2871054546512f87e20fac54d841d13093e4e0f4806b0bfa16842a391231f25449e0f4806b0bfa16842a38a81219e058c30487df04b610548938a5714a229540c5842520ca3db2893c1e90c12433c3ef825b082a01ac2fe85a10a8e2a0405b816304c6450c0c59127225e0d944f389eb084a3dba8a1c1e900d617f42d0854702c62ac455d84251ed944be13181e92246182486787df04b6105403585fd0b42151c0c781630bfe18041c1912706ca0c1c7b788b311760ff455f83eb1559449e0f4806b0bfa16842a39123223f2a541f58a889ebf0d941838844950307a403585fd2296133c0c780b703d2433c0b1806b150208240c690651ebd445e0d781f70ac207527afc0690c9e1d4c35290cf1f0e285c0d781f505ba29ba540c4cf031e02dc0f490cf02c62a040c6906500d23e1c32787530d4a285c53782dd1ebd41968b2826714953e1e0348f6d0c9e1d4c3528a17149608c450f4a8183d2448c03585fd0b42151c0b18a811f0e0d8c8328263223d41960f48f93a19e4192540c1e9030e063c86786090c020e1c1ac82c31502098c5244a81816e07a40b180690ca61d0c332912f21ce277a1b3d0cf14b6098c034864f0ea61a9450b8299152a0d8c7c38a8083d3058c1b381e9030e05ec88b912713ea28dc520904500ea01a432787530d4a3e4c50b8a309f27169c7c9512780d617f47c981e902f60d9c3009143224e282c03a85a714d20d9489281a1034e08b452b5135834e3e127f1c5ff0bfa109c2158fe2a24f445c03585fd1f26168429281e902f6058c2ff9149226a45347c284270856449a8a6c0770b4e27e289ac06b0bfa18040d081a7226945268a1911700d617f47c985a10a4a058c2ff85c70b7e180403a91490aae15441e18f01229a068400181a7045a189c2138f6aa29b3e140f384270d121d4c2d386a5142e29928a4c0752286445c7c981630b4e45348a4911d80d20d9488e514d80d617f42d08601084e10ac8a68365224a06840d3822d0c4d4536535853d14c545267c985a70b4629aa8a1d11700d617f47c985a10a4a07a40bd818706ce058c4ff9047152201d47c2913d8bfe17f4213842b151a44e67808a88a22f3e4c0f48187222e09c413285a714c1445e7c981e9030e28dc13391509f2707a40c38f931f3f3e7c1398275146d3e7e5228271152d3e4e7c981e902f6061c1b3816300d617f43008f9f148a284454b8acd1eba01a432787530c76445c52e822d036241c45165117816e27c40b18f5d00d219443aa86970cda0c1c0d3820b045e3d8c082810900021264560900b21df10544c84f9f9f2607a40c38367016e17fc2fe8f9f14822a444f690ef14ae0c1c88b8429085a26de4db8abaa22f43bc52b81a702c617fc2fe80690ca21d5434b82110ae64572877c16300d617fc2fe8601045a005c0d0840f157610a47c285250a62) (ReplayFast.packedGroup 6 0x17f430082890b460d842d082e70aa10d9e00381e920d6292a07ec007060e0d9c07e86ab850601b21b3c30701fe040400383c3085607a43c3806f003a01b40288261200d07a62e385bf0bfa433c07dc2830b4202de2d18550800f02dc003807700de03ec4ee8971082a169c8a540fb8d5618042ff88c901f605f40f4800700ee0d9c183806f1302433c879841d0b5229d654383f115290d9e03581e9000e01dc1b389f301f605fc0be90cf22a527ce1ff85a714c51aae003806f06ce40cc07d817f02fa01dc2c886ab1fa244ec07d8499000e05fc037898b00ee29a420e85a9135b2a8c1f88aca86cf03ec0bf817d02f6001c03781e9219e17fc2fe8601135a0d9c8a98a81060e233c7a5857314ea27ca7a5cacd08f6274a540d15115210d9e4d680fb02fe05f4003806f00ee280453a89f309320d9c5344a75a1de184c20a898a93e744ec560436783d2433c003806f01f605fc3c3817d14020c1c0bd89f3010226b4031806b07221264566898b0ae60d9c51490b9033242f2500ca91130212648a149f3a23e10544b7478794ae25e424c8786935b03ec0bf817b000e01dc7f985a708f629a2355c5a712f629a420a905481f7001c03b807503d227e407d8f9113f903ee003807500de25cc20a8a0701f60e3420e8a0081f7001c03a806f12e6105450381e9219e27dc07d8a110ae601dc4fc806313fe1aac1838a0b031226d4040836713e606bc4c2c2511f950d9e01081a5215e084207dc00700ea4532003c1e9016e01ac2ff85fd01f6001c4f38f0107fe452a003c0fb06ce07a4867816300d626b4003817b02fa05fc7a58f4f00d219443aa866d0d2e1bb454083ff0bfa17fc5408f0122a629d44c2808102160c1c8ac4a7593a629d454b4a81938a29445448a7581020c1c0854985938227240049148800f42c40f490cf000e422c03580fb1e96077413783671f222922003d08b03d20d9c07d8f4f135a433c0b18069000e3e440ee8a75130a17f42ff8f0102c601a432887550dda26b4540914914f129d607d8a74930b07a48678a48800f19443aa86ed0d2e19b40b185ff0bfa26140848107000e45741838a89152e3c048a48a8ca2bb19443aa86ed0802189a4c2c1630bfe17f48a98f63130a2a248adcf0122b3415c54649858bfe17f43008307130a233c78091558c2645527b1ca11152e3d8c183822f021600141055153a25e292a32cc65900d126b607d836703d2433c0b1806b0bfe17f44d6817d02fe16447a580fd1e9e01a432887550cda1a5c376908b1f423c047e889a72277184c55d511f939a12644e44fd1959a12644e14fa1956e184c5584f4b9e9609b41378a8907fe2a5a7a5d0cf149629441ff911495030e241ec4a238e861892501c627085229724e8d11522d526b685889ac934f00247ae49858252280c095812d134e261485c8f611f42288a4d6c0fb06ce02dc0f490cf02c6180407e8f4f13a2063454081dd04de01a432786530ea61d0c33d8665135a3f444e68f4b14153f464d681e9219e03ec07e80b713a2063454081dd04de0d9c7a781630bfe17f424c8fd11e023e8c5034fd181f6058c7d18a02935b02dc0f490cf06ce03ec7a7816301fa27440c68a8103ba09bc03486510eaa1a5c2ff85fd025203fc26989ad15612a061b381e9016e06347c880fb00d60ffc53a49d183d20d9c07d8f4f219e03f40b185ff0bfa061c2c8830704da01a454086510eaa19b434b908b020a001410889d115622b34780915493a303ec4e84f4f8bfe17f42d391311562456c8934a81825207a486780fb01fa061c2c8826d060e058c2ff85fd00d219443aa869721162a045588acd135b282c780812b025a2aec4d6898b0ae63d84117820e950316444e8c4990c26270e2ff85fd1e9d16462ff85fd15122a447808499151903f6313849914ad03ee89d89c3211607a486785ff0bfa18044e880fb01fa233c2c8818b14962a5c8b18573151916462ff89d101f617f430080fd119e3f4484583c306ce02dc2e385bf031a07742c79153119903f685889d11fa2447c845816301fa45a403440fd81fa27442c840fd93a203f454049d19fa2270c0c7915c81f703ec7e889c3223e422c05b81e9219e058c8b389d100d245b48ac49d19fa2270c1b381e902c619443aa866d020e02044e889c0a2cf03ec7e889c3223e422c0f490cf02c6459c034916922db062c8b5ca4b04de2a5a8b4c1e9219e02dc8acc18d22b207728b3c5ff09b2164632987430cca193c3a9867b1fa20d9c0f480b702c618040c68f9113fa16447a5c1911e96439a2c8cfd10bfe17f44e68499139216442074fd19386447c84581e9219e058c05a8187222e292c54b826f00d219443aa86ed22c63f445465163938617fc2fe840f22bf0f941cd8a8681f7270c07d8a81031e05ec8aec17d1ed2454623d89c095032a040c59150a2b309bc4dd915788f6295a8a8ca81030e0d9c0f48f91137e11ec53e4a818252270c88f908b06ce07a4867816314962a5c4ff826f025604b403489a51302194485c8f610eaa287c11786210d2e2a02897d12f14b944ee84580b70bfe17f48a5913b081d44fe4fb812b13393e860d28fa0938707a4867908b138644fc52e49c3a116270c8a581e9219e447c0b1911500d219443aa8697060e455c105822f22a1455e84581e907860d9c03581a10b8e16fc8a981f6a2a3)) (q (ReplayFast.packedGroup 6 0x295c0fe8abb22730e448a451299512456c54b512787221002858c16f02e22a4282bcfed1575021e043827b150127f6003827b0c020d741b98faf13f93e8648d858f12311ab6356806894d709ac7bc408781fa001c2ff85fd010e29ac2d3907d138644e2535c087000e17fc5358f6389c22a42535c08701fa001c2ff85fd02e2169c7cf8a9700d219443aa86ed13862a247808a8d00da09dc82b49c3952e28dc2ff85c70b7e17f430083c30a62155449288cd00da09dc525829d0406218a043c0070bfe021c27085ff0bfa169c8988acd085a10a48938fa0810f08ec043452f854208a2043c5a7216205bc2d38f9f00d203f42ff85fd0c02021c1e18f010a5e04cc1839155119d04ce00381328a5f05bc03486510eaa1bb434b866d01fa29ac00489c2810f3e7c07e80070bfe171c2df86010aaa3e840438531119a0c1c099c61321de295a043c6510eaa1a5c336816f01fa17fc2fe860114d60c1c0d388cf0212042c10588cd1ec601fc0438085045e16242978ed5136204cc4cc89908013002420050fd8eaa1bb2877c27700d9415e82b8a4aa16329043098a44a15f28bc26a8976a13b260426a8a4aa0bb2a5c14480070c020d742ff86091dce41741c3508b8bfe420e77389fea0c70b9c1b04c598bfe316282ac26904e628c2819c2cb1ff315cc4424ff38bfe3b9c4fc4fd58bfe3b9c4fb84d512e53e6e52e84d513212afe2e385bf0bfa2afa4d3c66d0d2e1bb44d343ff850e0ffa7c8c36511753bf62928f84934f05bc4d34abf84fa16842d285509547000c02440fd847603f2535c64f0ea618ec8388fd494730b2c7c5498784ce09c4518423b8bfe001c27040fd930e03f40fec5fd0bfe07f207ec0fd130e2b340038abb047601d403b806f141629a44c58faf1522135452b8573060e437451c4a4f8a4e237251cc07714d201bc4c584d514ae018c5668a41034e084434c87430d1a28e429491289473018c7f84a2994822b342e385bf0bfa18045588555140314c446e44d584ee43f211dc0fd130e2b3455d842904762a445008a570ae613545208a6b0411135607e8987159a280452b80f70bfa18045148a690c3e13544034a29800e180413d8aa306b9280600385fd0c02433c1408f81148208b41b0835d045e09cc0d082c306c6079434886890e121d4c32b86a500d20a4c0b28a691f5e282a11dc0fd130e2b34214816f04ea01a432887550cda1a5c376823b219e269c52b42c584220014082423b81fa261c566842902de09d403486510eaa1a5c520823b14ae15cc18381a7042108ee4c38a4101fa2b34214816f04ea01a424a849b140229a413a80690ca61d0c34685fd0c023db4117822b034206c47c281e5145214b4162823b1da9280632787530c8a261c2fe860104ee43f4114898b045e2a6a4c3c0fd000e261c5278a39157e3bf40378f9914013bf652780fd130e28e455f8a9704de44c40b880690c9e1d4c3228efd041229845318a009dfb28e4565c00721b92afe0b88a8104f23bf454082790c2644c413680690c9e1d4c3228a6d21de298e1198a9a9473261c07e8a81157e28e40378a0104f63bf251cc0fd130e293c5408abf152e17fc2fe840f07360984780913102e23e4413d8a63147214c45654f919f22164255fc5ff0bfa2afa7afc5270b52290a565d09d1469298e54b8a891476187c5314a4f9596261c2ff85fd149e3d7c140840f22be16427c8c3e5150d3d7e52789870bfe17f43008f4f845a005c2074a9783ba2a5a527c9870bfe17f4207839b149d3bf620a8a9e959703f42fe85ff130e2afe780840f0736184c555cab707ca2aaa54dc01d00a5261e24c80fd226205c45608987153629545658a8d050a09ec0f58abe9597126407e8204956b0bdc06682ee953703f44c3849915820a0455a41eb80ea01dc0f58a06930f03f424c8ac1130e2954137913102e22a6c034807500ee281c5328faf156b184c5464a9b81fa1264560898714aa09bc0b880070c02194c3a186650d1a0814546836105863de454d8a3e930f03f424c8ac1226205c455a807700de299487e8986957f28fc30f8a64956b17f430090cf045a28fc00b81a104e63e1429283db204908163098ac081fb17fc2fe820503fa03f24d6d0410d3103f610280fd15762a04130827d050e0a241418a6914822a4452b8077034e05bc55a8ab1135a0ff484149ad9f0a149477485a313592ad62128f850a56168c5654aa79dfa3de2551c37314f92a6e17390e7223d081654084990bfe17f41028f010822168c5518a9b07e22ad2551c3eb07ca2a9a51cc42b1ff228e254fc07700de25ea51cc68d07ca3fc451c4a4f8932293c31342058b3e168c55f83eb155a3ba41f88a9e83d73ebc5324103930e096c080c2331ebd03f607f810303d603f40808289040a2a42080c9cd000e18041028a9106c20d7416183632196282c7cd8a7c81fb03fc08080fd1502098413e828905062804525913d14c201bc00e8233200e013a540c00700d90d9e11887de83d707ac1028a910512418c53e4205800e0c1c3558a5683d7001c2ff85fd0c02126407e82050b220a241b0835d05860b9c1b18a810b423c042d38525147e299403b826503d5081607e8499020603fc08080070bfe17f41e1842b06ce2a045008a8d00de0074207838900a2192432387430eaa1894328800b040a01a2540c5c70b7e) (q (ReplayFast.packedGroup 6 0x264c50ed03f1371264e2ff8601000e049c045807b1f06069c005801f132627be1658f78933b17fc3008007024e022c814899c8ddb00241f585a313dd07ae8b29065148d021e0049093000e17fc2fe86010b4e07ac4f08a97024e005450e81eb010e09dc52541eb9596002400385ff0bfa18040f586ed1e02103c4f38015024d1bb60f585a71f3e001c2ff86ed00da138413b800900ce267c501880b8c26202a501c5ff0c02001c093807b1f06424c2148573145e26ec16580b90cce1cbc32a806900ea01bc4fb8fc912f1267e00480670bfe1804003812700f63e0c5668a032262199c3978655133e01a2376c00721de298a0f5c0070bfe13842d38009000e17fc2fe86ed081e00547a881ea8ddb169c84980070dda01b413b912f22aa3e0c7a5499f80ea01bc4cf4a63801241b2516c9bb219627da501c9d3136229124fec17313a627244f9c573137526c616580b8933f28447e48990932f29742988a2e8ddb00240f5c9f10267184c4f640fd84e228ba043c009000e17fc2fe860113c2292c7f5812680cf05cc0bb89cd1f0627b2004c0070bfe17f407e800900ee019c0438a9f082a07ac835916703b9021e033800900ea27f2033c08701fa002403780670bfe17f40998981152e10548b18a8c83d328dc54b85ff0b8e16fc2fe8555151214c449241338bfe180407e89b1010d042606682f6810f002403b806700ea021c7f98996810f0024037909d001201bc03a8fd500ce04cc7cd4067801201dc07e80070bfe18042d3810913622982004c0fd000e021c004806703d2267c0ee82090c4610b48af86ed1405267e4cf81e8936f0d9445941e98012001c2ff81e9227a3d8a4d8c3070ffd07a60f483070c0203f42ff87fe933708cc423488b9336222a0f4c009010e03f40f491310c46189c21684290476202a412c3651115202e2ff85fd136d189e30485ff152e2b34773838314220d9440546239fca29b20f4c009000e1aac3118627084e07a2311c42b03d308ec52b41098d56291a004c08701fa002408481e903ba082482a86230ddb011c2ff85c70b7e17f430087ff104e163c1018573201a2092311c087021207a4104905503ba002407e80f7000e17fc2e385bf0bfa457c51788270b1e20942aa83c30c4e405c7d9862300d1080630081fd85120d84161835d06c62a9a0f4c00720d60426004808701fa001c2ff85fd067607a4867906500d219443aa866d0d2e1bb410089f303fa44a4832833b060e042c084800500fe04a4105822f046608c44d88613206907f64f982010676002404381e9219e419403486510eaa1bb432787530c8a03f40fe8a9722722a3420a8a63130107f64f982010676002404381e9219e419403486510eaa1bb434b866d01fa001c2ff830702160424002807f0252082c1178233046226c430981fc936326c44c88a2d007e017a4f9c1e90402001c86786ad8bfe13848a9420183d20a1c54041e9867603f42ff85fd03d23e7c034864f0ca2194c3a987550e8618ec33686ed0d1a080435689f3151228dc54b8f01151a3fc48a48525071a3ba454349f3867603f41838f9702151ab6100833b03d23e7c00486ad151228dc52583dd0bfa18042928ab48d5b07a44f98201067607a47cf80690c9e1d4c352800901fa2aac35685251fbe17fc2fe86010b1e233c19e82989fbf0f7455b4aab840207a407e8a5d0476450a356c0690c9e1d4c35285fd0c021ab47c282c30342266c85d822a84030cec0f48f9f00d2194c3a1868d0ca21d5434b866d00120f0c1008aab060e28dc88d8a96955716fc2e3855501fa17fc2fe8601119e042c08488cd000a01fc094858f041626c4555822f0466010402f8990840307a47cf833b001217f43008201146e292c54b8531156b3e140d0822b14eb08bc7b6420183d208044f9ca450476184c520420181fa07a42df85c70786155419d8f9f00d2194c3a1868d0c9e1d4c35280090bfa18041008f6d053208bc4cd822b058606840f24201878617fc3008a5d20a214c41a388cc83d30cec04381e913e645941008a89146e069c77e8ee90b4629d2100c0690ca21d5434b866d001203f4183810b02120014094820b045e08cc118820114b701a432987430d1a193c3a986a5210127ce00389f30d56292a4f9c33b001203f42e585bf04ce01a432787530d4a453414c8a1713362ad44fb433b82de059484590b083d307a40439165001203f403486510eaa19b434b89f3146e0c1c0858109000a04a419d820a93e7194c3a1868d0c9e1d4c3528f791fe20b0c29585a30532266c54a41e9878607a41f585a314b5002604380fd000e17fc2fe800913e629b48ae8fdf22cf457c52391638ae6209a8afc28100d945761048a3114da17fc2e385bf078614c42aa8824941f105412d49f38012267e003906a8013021c004823b132d00260438009050e27cc2d18a0e8013021c530816f01fa001c4c380690ca21d5433686970dda267c7ef86ab0012291a4cfc08714c205bc07e83c303d243cc08583e900fe02044cf515b860e0b2c43e4fdf8bfe17f47ef51599fda29a28a8c2291495453600386aa932f29844cb8a6ca29729a423d89bca0ab3e7c82a835aa0cf419c1358a30933f26f453380c9133d450e3098ab0810f2b2c04350358bfe1384558c5ff0bfa18045588a57159a3c041839035157507f627080fd159a) (ReplayFast.packedGroup 6 0x17fc2fe860110fa221424c85731ec908ee09985a720da16fc00385c70bfa18042aa823b12a22a3451b8a89152e14c42b981e911ba03fc3e78ffd009508ee2df85a70b8e1554099906d0b9603f417b8601060e08ec51f89c9158240941658882847704cc2d3823b20d926763c883410f39265e2fe8601059627144e989f31401202e00385fd0c02251c49e903312d11ab652e85ff0b8e16fc2fe860114a215544cb8883113622b4182c305093612542b8856d1da908062e585bf05ee001c2ff8601128e24f44a88eeb22b503f609985a720da080406581330b4e41b43568fed0786080407e85ff0bfa202c54689ff0b222a5c2b990011ee61f0c096898090173fb41e1906d133a202c1838fed0bfe17f430084290ae6233c24c89a714161d54328806900e23dcc4c5499d860e3fb41e185ff0c0228447e890011ee61e84376c12d13211ab610080cb0b7e171c2aa82010c12181c2fe86010d5a2a3451b8a89152e270c298857311ba03fc7ff87ce8d5b17fc11d86279582184c313423b8bfe1384183823b0ae6184c514423b8b7e171c2aa8ab7159a12642d4823a8c3f034453c423b8bfe18041838613119a29142958ad08403001c2ff85fd0c0225444ae8969060e15cc4678fed1dd507f60688a7c8267169c35640fd81fa09b41358a3681fb03f4525408794f2002624c8a7c800f021c4ce80070bfe17f430081fd0dda07f404380090bfe17f4300813313b60a047a74133826600244ee89d90bfa17fc0fe8f0107f6021c84985c70b7e08040ee8555203e28943f184151f75080611d806100ca021c003820083fb021c00385ff0bfa18040fe812700263fa42ff860103fa001c093800d00263e0c09980872126187c0ee899313ca3f247dd87df03a625d232fc72f0cbd279611d909320b215cc82d461f810e001c7c185ff0c020a241ae8361204e0d8c16184e10bfe1804003812700f63eac0948f830476187c86581751415187e4da816b139907f6099823b00c201940438009000e17f430089d913ba07f47c08281045a08bc1ae836103423dda0fec009047601840328087000e180453181fd13b508ee11d861e937b06741c3461f810e187c4cec0071f31187e04385cb0b7e187c4ce8f83153e267e871910b06e60bca4cec07700ea021c00490b713a9187e04380070bfe172c2df85fd0c02187c130835d06c20d8c161899d1f063eac093902705e604a4009807b06e608b48338a2c933b1804043800704c20d7400489d904ca42244ee461f8c3e021c849899d0b2607724cec00720d6021a30fd0930266021c4cf89bd05020a244c981dd00d2193c3a9863b133a15cc30f8a3e937b17fc3008007024e01ec7d581291f06021c1ae8361204e0d8c16180690c9e194c3a987430cf619940c880b91369267e0998087066e00244ee89eb13b2267c213842920ba27b24cfc009010e001c30080691e92194c53189db0e860a24346902106c104ce0438009000e172c2df860104f60d741b0837321220bca043c009000e17fc2fe8601026627840938015210e0024099909513c217fc3008007024e01ec0098087153e424c4cf8a37219e292c0f58573152e0a1c4de89a502ea059c8418a90934b269403449bd884a0ffc54449a58ca61d0c33291230171267e0048133212a27842ff8601000e049c04589a51f5604a40438a9f20e640a431e87550c8e267c0b389ff1f9201444c0499f810e04cc530800913c217fc3008007024e022c4d28a9f205218ec3a9864f04ca01a42138f62826708ec09946ed824e188e00a840e847717f42ff8f010012001c62c801507363d444f283e513cd04ce84986ed0476433c5318f8313fa1bb411d90cf14c617fc3008007024e0054099862307b22ab2313c4e11575188e376823b219e298c2ff8601000e049c0458015010e2a7c88a81330c4601a421384291ec9188e84990cf0c4615cc1ec8a508c47193c3a9863b1f8908ee00480070bfe2a9c04386ed02663e7c50e8a9f1f063e5c3768f9f010e04cc50e90930476267c311842708520ff4313499fa0f217fc3008007024e01ec54f8f8300d2194c3a1866514ea26f44d88a308477280c11d899e943b002400389f114c627744f589e708522aac03b80690c9e1d4c31d86a500ee17f43008a1d002608ac1178294943b0024838804913ae006c01181b100320e644f241338dda04cc86785ff000e137450e4a5b86ca064250eca631f06424c50e89f322ae15cc7a549f393e6274a50ec9c908f62aea4c9ca65148e15cc5364133956a17fc00384e10dda04cc7c18007143a1bb40438f9f02663e0c54f83c31ff6264c8a58a7520f1264e0998a9f07863fec4c9912f133e069c8128f84826700244f88009047604ca376c0071f362ad400385ff09c2021c52d8a9f130e1bb48a78a41208a3daa376c0870dda296c7c18007153e17fc300812715020a0c00a89871f663f541ef8acb034e149477e8ff1084e1a444e6870905963f6a7eaca3913893ece51c89ba94b7261c00480070bfe27642708009000e1aac4ed89dd00ee019c4f68fe314b51bb600386ed1f370a1c03646ed8dda3e0c55a8087153e261c540828313263e5e51f8acb9472272255ac009000e2aae2ff8aa789c2019a54fc00700ea01dc7f38a9e93270e442128987000e3e0c034864f0ca2194c3a987550e8618ec310868d133a))))) (q (q (q (ReplayFast.packedGroup 6 0x7a455d41fd800e257430483830207281c7b98102820317f411d806b0b42172c2df8601020205ec0bf82f703fa1644183820101ca3c7c0cd888b093227945628489110d16460038f73129107f6004879b0d5a1642080c23b001218242e585bf070607f40c482f70202195c1838f73000e18044a3894b128224f41b282cb10f1195e0c487948203182400483830b9616fc11d85fd00d616840fe818905ee222c292898702de181c300825b02ba1e5418387910cae27d408089768caf3fc40d386910d1a1c243a186570d32084410583fd0466417c03447918b9616fc17b8601146227e4887879112f51e564c38a47145e27dc4dd836500f20b2c88947878c12096c00389490f0e252a11dc009000e08ec4ae87951017038c53c479594aa0c1c53286090bfe0e0c503836509c217fc30088b309a62aea081ca5514ca18243008102847700243ca880b10fa08ec2ff8ee7093222b60718a7c91371824071837e90fb17fc7738009000e080477580cd01f91ab61838009130e05bc30485ff0bfa180412d887d0d5a08cc0398847109a12641fe8a4100d2069c882487d800e17fc3008eeb133624da2c8c5ff1dce001c4a5859114d1202e2ff8ee70f37295c24c80fd000e40b23cac5ff09c207f23c3c0070c02250408089368ddb195403441fd8c1200241c1898702de17f430086ed0f2a1e1c18387cf0f361264505836500f222ec1fe80690caa1cbc36990ad03fa27923cdc6090706172c2df879a8f9f172c2df8a690f4f12643cdc0fd0f36222a3c3c04d0c120e0c2e585bf148e27dc3c3882501fa1e6e06882f68f2b1824303860104b605743ca83070f361e9c24c8a0b0202262a3d3c5ff0c0222cc4238365046625ca3cdc5ff0c0227e44bd8a69025a12643d047958bfe291c4bc89f714ae04b41b284990f551bb600385ff0c0225244a589411dd60c1c4db46ad9316164624c823b81c603f630485cb0b7e0bbc1bf888a801317f430080fd00d6058c00489e113d6276413885a720da27c487684d5045210a44eb8971045e009c09980710c262862004c0fd00d6001c2fe86010476254400486ed1495002611d85a720fa2a5c7cf80fd146e411c546800712a200240b185730b221ab48428f73000e25444c0807100d219443aa86970096083401a8237143d16460bd81890b211ab60c6861f800e25440718a6e847703f403580070b9616fc2fe86010b4e08ec4ae8a3f0c3e0bdc4e482cb0d5a2954376ca0104591ab656085c70b7e17f43008307110a163c44185a90a99187e11d80070c3e257211dc5a71f3e03f403585fd0c0208ec0bf86ad21da13541168a01000e25a44a08945126e10a4013807120151ab607e823b02fe172c2df86ad05ee169c4058f730b9616fc17b880b0c12181c2fe860102ba1bb418387950ae63bec3d388bb214626523cac601148a28444c889d305961e4609687908ddb17fc2fe860114ba28bc4bc89bb13ee0b2c09687950f220c143cd423b8b9616fc35682f70b4e00241e180fd00d617f4300818d047608b450089c2847744bc18389fd04751ab62d38009078603f403585fd0c0205ec0c489c32002012c0078031045a17fc300912f060e1ab455886130f421bb450846ad8bfa180424c8fd11416262c2b9812d0f4d08ee2ff85fd0c02221443e85731fa107a616585ff0c020c1c7e6400981fa058c55f8ffb1f3e00245468a37152e2a2482383910476270404081e90ae6292c84e90ed143e009c00586210eaa1944034847b00e23da20f4c5bf146e2afc54b8a890a62001c4a885c70aaa182430385fd0c0207a446e849901fe2a443e78a6f02fe14be06e815a847728dc55f8a97151214c42df85c70aaa182430385ff016a05ec88b89ff093207a42b98a4b213a1354096815d0f8100262df80fd157e171c2aa806b0b9617f4300852f01fa2afc7cf85bf0b8e15547fd816300d6182430385cb0bfa180400482f7115a05fc50e86ad03fe43b426a8229045a057411781a1113625bc51d89b913ea42bc5098391010204b40138071001608ec027496f859627144da896f0a6201c47c2489b9136265c7af8a3a932f226c2d49038913717fc3008883113603fc3cc46ad8b7e171c2aa85fd0c021ab42d48997147628bc52183070ae6293a50ec5bf0b8e155430486070bfe180452289d3156e16a41658ad10a56220c44d910101fe13540ae8798915b172c2df800905ee03f455f818d0b5222b44f2819b111500262df80fd157e18242e5817b0312270c06882ef07020024445452f947e2b048128a1d05ee27241658883060e0cf452a852f112128760c4913a932f0b2c4cb830713751ab62fe86010d5a280e1838ff89017001c4a4830710152806007804a81fb43bc07e48ad8b7e171c2aa85ff115a291451d8a4114861264293889a915b17fc456889b20723d2c55b48ad8bfa180424c849b092a2b3481c88ad110615c42b691449387001c4b486278c26258a11dca230c9104ce803805281fb03f40998aab13c104ce7f690b081fb001c2ff80fd0b4e41b4099823b0c4e25445468a970ae629bc07184e10b23001c4a883c30bfe17f42c8804b006600c47fe89950f85189e2ff8627060e172c2df82f70bfe17f430089c31402233c4f9857305962912500c9c30bfe13844f249fd93ca2ac4445861306fa2a0a4f2c499223e0b2c52049c3860e) (ReplayFast.packedGroup 6 0x172c2df82f12126019c86785ff0c02049c00981f5050e07a2033c08701ee172c2df8f8303d60bc484980fd0c120dfc44583fd020606542ff860102f2049c03d8fc90202261c77380e500ce26fc05c86670e5e195403481fd00e625fa0feca6908ea299a0f5c0fd010e001c08180e312ba25440cac1791f5604f40948fc91f06001c2ff894b127a413449b893904ce05cc0128195009e191c3aa865100d2109c7738962832b001c117823320f22522081c1030402021a081c0870206001c2c9410383fa021c07e90cf03d6040c7c18007129640c449e894102e60d942b8818512c6109c034864f0ea619ec0ca4571800e17fc7d5812903221a04397865500d2109c270896283fb021c00381fd010e001c2b88593820625722b8c08701fa3e0c2e585bf05ee18241c181031116424c1fe89871f06001c2ff8601128e252c818893d12820b2c0b9836500d2193c32987530e8619ec33283ff1272022c875812487ff01f405c40fd81fa09e404383ff0a5f05e403643ff81fa021c2978a6f000e254407b909504f203a454783ff08ea2a42297c52f0206021a297c0fd04f2021c00385a712d2189c1ffc18500d903f604385ff0c0203f40bc812700260ffc28ec5fd0c0243421ffc08701fa17fc3008179024e003484983ff0096126a080c101137d126e003894e87ff038c003895d060b25242b985a712d103f604380fd0403001c0fec10312a107a65248573150503f604380fd0207012c01986090c0e17fc30090a482030b2c51a40fda126001c4a3895d128209c40b485a712d210a42b9894920f243b426a822f128a24dc03880270265021e07e90cf010e27ac83683ff13ce109408081fd219e27844ea816913b609b44ee80792239040604380fd219e169c8364087810e29bc04381e90205021e08182010202038c06585cb0b7e0bc44459069010d040608182010202226a100c201060e040c2ff86010ffe001c777423b82f601b2100c0fd0206001c867894901c62922081c0fd219e001c30485fd0476040c4a88a8d14c2292c1008a970ae6012c019803500623ff412b8975132a1e32100c00712a20ffc54485a3152a0f8c7a98a868207182411d838301fa433c003820102062572100c0fd047618241c182010096181c018803708450806867800712961e1c10083ff12b2168c4b3841d07c6255211dc0fd000e171c2df82790b4e040411d89508203169c07e8279000e171c2df810112ba08ee24a85a90475040607e85a70202125413c85a906091256025801107b10c162e385bf0477152c50081f68203433c4e88279000e16dc2e385fd0c0225a44a484290ae60c1c4d387550e5a04044ac85a90b32259c29281f71dd206bc4aa851d128a143446d41018852001c2d485990a4e259a07ec10101fa07f64ef800701c624fa080c0fd13d600244f0898713ba18241c189d502d201e408081fd13e210a488e41fd80f227841b289d9212607f41fe88250586444c7f641fd80f205a41b285fd0c023dbc11781fd1da6276a0fec007127e08cc7b989708203002407e89e1130e27744ea807902d227b47f1911c81fb03f430f810083d3001c0718950820303f40048a8d13fe0594080907d14de29844ff8079146e099403486510eaa1a5c54b800712a207f40f48a4a83fb099400389510c12181c0d38573041a08bc11989810a5e400a0f4c6090bfa18047eb804b001e00c412f822a820329bc53089ff00f228dc132800712a217f430081011fae287c0d18fed00d6168429281e70d121d4c3528295045e08c48a8410985061682080c9ff02ca001c4a88a91084e0404141806d01a20632080c00712a2298403c82651fae3e1a07ec5ff03d23b9c0f480fd000e07f207ec10103d2002400380fd115a258a07ec5cb0b7e126407e810911150816003862682030024304837f020207a407189c283d30404004898702de18242e585bf0bfa18041c1865700d607a451f8a651582281c1b28079040a2aec0c482f7139242341658879060e164c52a912d1edd07a632b806b0c1200241c181010b9616fc2fe86010476062417b8305045208b40f489f5142226d4165910d092907a611785cb0b7e0bdc445898702de07a41b28079211a0ff47b744959116125424d86010d224232182c5cb0b7e0bdc3048383130e17f430086ad060a27d44fb8a11136a0b2c50143059116125424d816f0c020d9403c908d07fa27cc03486550e5e1b4c3c885730ae215b451782cb06091e460b78a4514ba0b2c85646ad8bfa18044c990f3220d08ee30480090706001c11d87cf1295195e0808657040a415a32bc0090cae3fb411d46918ae215b4182d14510f108ee004810104763dcc4e1423b8c120e0c303815d138608ec5088613141508ee2ff85fd0c020d94348823b131604b43d5879d060a1eca348c5ff159a264424c812d0f55195e3048383000e252c11d91588b2318242fe86011f7208a211dc5cb0b7e1e9a100c0070bfa18044b48949128215cc1838f908203040410041fd90162572080c609001217f408082830c0208a411681b104be07f42e585bf02f60bdc7b9817f02f6001c4a38963222224f2100c6ab020107f600485fd02020a0c300822d0342003c35581e90096001c4a3894120620d9489241e9801e001c025894a820300242e585bf0476040451f8a5503fa05ec0bf82f71392)) (q (ReplayFast.packedGroup 6 0xd943388c2b018e37e2344c4fd003119c603b812b208640a2336c0cd1bf10f6e39a86a2858b056403482c50cda0f6c57e8cd30d12303c0638cee87b7069c133830707b6084434b87550d4e19c40638d3122822cd2338c2670ce119b61338b1b19c6346c03b816f060e0d943368c25018e370a344c07704ce40a431f87430d52285a1edc267034e0c1c10886990e861a34312807f0c9e04ac583801f1fe2002c292838907920f6c6a2467195d2450460c466d825607f40c842c584ce056403482c5034e0334061866d0e861a64108830719dd19b631f8b350cd730dc333c077205119561978256858b01a40668dc282b301a40ac80d11c41056603482c50caa199a0abc1590c1e055a333c0d11bf1195606586548ccb1994096812b16fd19965d3813118310a5e13382968cab1954330c0d119dd19560d382670caa193c03f865781a2031461b465581a20314328cd31025630da14bc079052d193e0b783070403080408242c581a2370a0fec6810cfa1cbc3aa869b0cda0b12034c06903fa373c7158cf91c0609940d383951a7201e47b98bdd046604b4106869d0e1219340278025188a037472646279fae364a1cac0e31c9907f60fe8ce71b7237d464e830704e2069c31341fd83fa0e543278ce5192e2f04039851d1a420d94096816f058e43240c8464f84ce069c3278c67172205bc18380730466084434e87090c9a19cc65180e318de04b402780010209193e0d382670ca2193c5cd8cd300e608cc1b286538d2a0832328c3cb0c9f069c1338647860e189e108861f8d3216de3a18665058d0e561338db119c632345db816f060e0204119820f0d3a1c243398105025a04c468d80d7184907f60fe839519ca325c0b78267058e19843a9867b0d4a1474690807906ca064409490bb200514760718df8872b0e5463383cb0a3a01e4669451d859605cc0d382670796334c1b285b70e86147467745b78cfe1a640c8820d025208bc801451d8cca0ffc1e9c0dd181d0f2e0718cee872b069c133830704221a6434b87430eaa1994346867d072a01e44f78ca301c631ba1cac16f058e328c0718c6f06ca064409580dd18090b1e0b782cb21cd07f66d88ce3191a0c1c0b781fd00f2346c0728de3058e01e468d8c8d01020c1c133820f0a3a0a4409486d501c607a2163c0810d3a1c24339810b08ea12442b841fd991a05bc6d8830704ce07f409490030a3a08bc34c86970e861d5433286a721ce07a40718d1b052f0d9414b41fd991a02040b78307020a19bc33687430eaa199433e90e703d2038c52d8d1a80d307f41638dcf1c5633e47018b43195e01a403b81a704ca0e541e58c450252053469c83d3092f05b403b84078c7e1d0c33f819287a701dc0248023083a39f21e5c08100ee069c132801f205218ec3a9861d0d12407400581e707270e241e983931d0501a603b81a704ca01a4094839587fa08bc11890191b250e4e1c983df0c7614943a98ff48727012401190c31cf901a6040816d020e19bc33687430eaa18fc34686510092079c0348023079614941ca430581b23112163c1fd060a36e46d88b1b19c63234133830700ee05bc0408393058e101c0858105092212f424b84d91bc9125e24b84d50422083c0d68f928ae33b9c6f2451d8422083c0d2822f203235a226ac6970eaa194426a4407860e099c338872f0d36084410781a1034a08bc7e58d68872705bc03b830704ce439c33087530c763f6c384869d15460842182c271060a07a41658c67193a2bcc64b8077060e069c10886990d2e1d0c3aa863f0d4e0e4c50b8c6e872701dc06c902918090c16138830515fa339c633810380ee040a182c2710ae205bc13883051be907f6203839303d207f46dc8db11636338c5db8267060e01dc00e8233041e1a74384864d009e04b40988d1b01b230920fec2cb03fa319a1c9c4070726101c0b7851d1b7236c46468bb704ce0c1c119820f1ef61a6228ec16f04e214745948df5193a2f2418381a7010201bc00e82110d321a5c3a187550c4a1a34328800b03da01a42c9c38907a614941ef8e348a3b09c428e8571860e069c10886990e861a347bc451d84e205bc182c305192d13562688068880f373c7158e0316862f7413281a700ee08cc1feca5f04190e5673e8ee91d050e4e6718ce717363394138823320250806100821086b705fc26f4305964601dc7c54201a18e19c20fec271059632745798c97172201dc18381a70466297c10841eb84e205bc8568f790d1a1d0c36841e99b8606561658ca2820705cc7c5408780ce172c2df80871f06267a043c0670c02021c1ac91332126021c033909f02062922043c0670b7e172c0438f8905e503f636b86f2810f424c04380670c0209ec1b9835d03163ebc881902b01fa43b426a8f810a3a08bc007804b000e24fc4a08eeb128a24dc0408027025a01c402781070c8a04063a9866a81fb1804033827b06e60d747d780fd03160404081c5730b4e0d6a080c6090c0e17fc4ed8a57093203740ad913f0f7903f60038304810f019c300827b06e60d740c59103051a0cdc2ff85fd137226cc7b389cd223e109c151822f01fa26ec043826b11e20834467869d06120da438486db0de21d6c203873907260e542d940fd800e019c881893d14021472043c5a713e5019e0f58a7900ce07ac5374067810e3e0c0f5810302f2) (q (ReplayFast.packedGroup 6 0x1fc00f861d014641fc2768976934f04046028c5702da02043758107085e12447738c54933f199c4c98c5307d23ba4626463f915a361445681a704c603644c8863f184204a4117807f0cce007c02f863b0c3a004401e8fc11b323fc41c5852507be36724c9c0770cce01240118c489323069c131863f0462308403f8667003e18ec31e8fc12096187432d8ff1042213b44c3c0a3061225fe83f8977886e24e631886ae8c7f01dc0d3826312c6083431f8c2090fb25dc039887d174e2b6c03980e317a921f60d6887d160e261c0d382630462083434c8d3101ba03440748c1918de353c03f802b0c4a11dc1c483d91a8921f60d6897f0f2a256c4c8803b131e21f4117893900bd21f603481ad12fe1cd42928b3502fa0dd406680e715e62d6c23a847716ba2d54773819f07be131c43e4991834e2c3c118873513222ba406c8b349323098c5878231041a1a64292807f005618941c483d507be2d524bfc0d712fe06b44c880e3131e107c4bd4991834e098c10686990e6a149406580e501c630dc6518d851cda01fc01584770c4a398c1c483de92ef06b40d3826312ee267c5d38b07046608347db864d13222e9c33289931831267e0d38263133e2b6c1198735041a14947db864d134e030c579816d0102425c1eb8b5507be0e241cc862d00522d3a4d3cadb0d1a264c574499f81c6069c5ea899b846625ca4cbc0250262013a4cac1a7045e25ca4c9c025009d264606e8d3092ef06b40d38977160e25cc11889879fae344a1fec1a704c608c41fe465386c6194c1179003099a0cc40ad4977835a25dc4c3498f807609544c5c14f00bd261e4ba822f04622c3c01d805f029e05444ad87950c212606144835e92ef25dc4bfc0e3045e400c0a7815112f729dc53c861092f327244e3861092ef06b44bac1a712e7098c1fe497180be054c4b7c1550c21254620f8610929702040b286490c8a192c7ec81010d0202e4082819105860c0c1b18356926f013c4a5864a835b24dc68d807900d2254458d81ad176e08cc096801d12d3013c4b48648835b06b46e1429384c60a4c32986a9000625a68208048927f0594095801f0d2906b603c8263066e1ab46128039018e32340708de3035a08bc1188d69127e012401183f31bae379c28d81d4927f08bc7d28496835b059449f81ad0c7601240118940835b412c107820d08e20c240d682cd0c6e16ca4b3c3990781258e0d2802112c308344d6804892bb101c0244951926e25424acc027034a255602790c10419254668d8dc302ca0374612812b12a23f5c6b4495180f2098c11881a5041a253e34d894b8d02064a49bc937176e08cc039888b163600746e180cd01b2039c6468c251bc60204098804f0c92252632e84850145251e16182d9104a32324a2c6050dbe0daa4a0c41d1bad0e7e1cf839d0ba524fe7ed88251f6e15041068641154524f60248f75104924de0348a3f147a370c3aa893692730544308493786ea23760be819e916704a40cf48ad80ee226e1318231034a0ff2445c0e31b8521f622284b490f31a1c34c476782621a3a3b1c0d1192d1d8631e875fa04601423aec0d918551d6e06c868c8eb3054c3084755899a053c308468f80fe193a17aca6b0d1e150441242ed85da171417a475381b2370a26ac17509a9194e13186528e97059c7e7464f84da193a3a1c267142d1cfe3008f0687ff059c1ff473b82ce41da39ac26b20291cce0038eea8e6300fc0e9472f8e961cea35fc74b0d7d1c463a587108e171d6c39f46a18eb61a82312c7430c491a1e3a186868cbb1d0c32e46eb8ea6263a30ec7530c391b863a986ea8dbf1b8436f46cd8dc21b3235cc6e10d7119e637086788e0b1c2c38246f98e161be233bc70b0ced0e5e39a83968e4f1cd4393471d8e6a1c72374c7350dd11c4e39a87128c631d9c31847218ece1c8238cc7670e311b5e36b87328e131c2439846818e5e1a02310c7550c411a163aa86848c0b1d8c30247418ec2181239fc7590c091cf63af86048e6f1d7430245b38e8216ca383c73f0b651b8e39e85b28c631cdc2d944c18e0e13021cbc6e3072d002e318800a8c5b18b400546298c52002a312c62500151886310800a8c3b1874005469580ea1a521a4c30702de09b41a4467182ca19c2412c0811f8d0b160b282c48a3f175c28f45818bfa1602190c601064117d62ea85f488d3176423444b18bfe12c22c2c5fd0b0912ce2ff84b2896b17fc25a44af8bfe12ba291c5d70a4514862eb852088df1764237446b8bb211aa233c5d908cd11b62ec846c8b0717f42c1457f8bfa15fa2fbc5d50bed17e62ea85f8864f1804193431f8c020c7a25bc5ff096d021e1fd80869017001c7d647cf8bb63c7a3d9c3a107b11eae00389688f4f001c4b1479b800e25823cac00712b91e4600389548f0f001c4a54739800e2522396c007128d1bce00389448dab001c4a046d3800e24e2368c007126d1a76003893e8d2f001c4a84159800e259a034c06902b238ac34b8d3919f21a745a186ad188a031c72646ad80f21a9e0b286a38256101c814469d81a2393234bc0cd1c991a5682180488d2308bc0e9463f8d321d0c31f86668d1b2ba40988ada82b301a40ac8ce71b7237d40b7830704e2069c108869d0e1219cc71080cd1a4e0b140638c2e858b01fc095810482b3056403482c519ca2c8c0b7866d1a42) (ReplayFast.packedGroup 6 0x3a40688c251bc632340128475009e37940c5894a806b00d406e8c24806b04c403f826d060e05bc3b38105034206943398d691f6e00d4348820e8d5b09ec33ec18b00d9164e0c5906a80d3069410688790399015603480551c4113460c98051204619f202ac06900aa37e21fec39f07810f5600e812d0d290f1617582e30ba50a4e2788584835b1974324405580d233bc0d681a704ca0f14119820d1f6e19340398293025a01521e2c06919de01a45ea8293035a01a47b98b35078a00e403c841f132a017c0a9897a878b1ab461b41ab818a328a034c06907aa06ac6dc8ce71bea2f241fe8d2702ca01c42688b29003a0f1461780c70b2632721e2c26b034e04b400e80710c42059419b807f04020c240c8861d0dd60e241e2476180e21d82268c0dd179236e41358ce71a4e04b40388621185e36e41358165034e01fc1008309066e064408086eb020e12442688f4d1c75188611b895887fb339c5e480e316520ff406c8c2e87fb04c403f801d00de039c71c89490c9201421ebc01d00de25521e9c13100fe007403781a704d6012431d863d1f82412c30e865b1fe2083410884ed046e261a0d5c3d5035a09940d5807907ae33945cd81a70466083434c904107a6412457e43d384ca33945cd81a707a601e409a80250c410f5e1fe83d71782007409680790ec2012231fc2a906150f5e13281a707ae007431f43d782ca01e413286ad16fe031c5c88081115a2ec41eb802317c6038443e851b03aa08bc4b8487d97e20fcc5fa43d7834e012431d8fc10dd618747f8838907ae269a1fec3fd178204b4591818f01ba055c43e8fd71ae921f60e1823904b21dc23aec0c716fd1a9e1068fb70c9a015233dc4c908d10ff60d3807904ca0ff433d80dd034e266c5bf802d1ea62f8a33dc07915b608cc096894f04190ff60d3807904ca18fc56d83fd10f918fe03c812d0c4308cc4aa41ab835a0f540d58ce51736069c119807312e506ae0d683d505262f0469080e3164601cc13281ab019a325a0d5c01d009218f432d863b02da020449e86eb059218840d581a30eba04c405182bb080f10cc49c41ad99c606b46d843d580d23dcc1ea8db919ce37d4594863f080e349a329c01703b10f161ec83c51c69064633d819105761ac436d8368880f01d40b2826b034e0cdc20380490c7618f40808fc120961bac32d8a6b04220ab42c98c9d059e061c06386bd00da30bc381828900fe04ac0518e3d0c3a041c21b842f097612722c9c0810b25101e01184068b2709ac0d380490c763f04375861d0b263fc231fc0e7083a38e41f78e30880f107471843d59ee61e5403484071b62294c6728b2304ca01dc31f8c2b0072031c64b8081083e0f546ba84970ca518867e081e70a4a0f5c70683df1dd20e2470480230c390f560d19071004218ec31e86211f820e240f383d50a4a0f7c706463f80ee339431f86a71a4118fe00f8ce500fe01dc132817d06ea033464b816d127a199c161863b02021bac4c08e13085e3844773863f033d194e3ac805e892f0954308440793763dcc0348337137e01e42038afd1386303c01c80c718ce059c4b8822f00be04a420e8cfb00462572203c9bf13763dcc3ca8653080e031c01c8971045e017c094815302aa10744bc80791322008c24b804893232a743084407932200ec0b28079133e08bc02f8129083a101c4c949bf9376069c1318f7300d20cdc1498afd19a622b406c8c0f137e199a4e1c1a704c6199c45689bf8c76412c4df4991915a26440958c209383175430849bfa07a08424ddc1ad19c526e636685b2936f3f5c6c2497588a6028a4b8c07912e9194e03481ad0526194c03c80dd12b61e5401c8975045e25c2329c079031e069c131865315d204ac1fe8b0f0076253c106822f00be13340ad833112c2098c0d38ae900fe059409589b584020c0c1ac494f82ca253a329c079031e069c131865301a203a44da820d042208c41818fd719022b2417a49b580f2059413186990d36413c3408ff10a4a26d40958192936b314c602847707ba31324b0c2c305b20bd4579465f8146197c314487d9fae2ec2149c1ad034e21f403b829312c2266c5d349ad809200745ea4977834e3f0482581e504220b0c181835692c30a4c43e8077035a069c131897701b22f54119801d12c1267e03b897492ef0a4c43e81ad12ee069c13180cd01ce267c1198b7f17222fc403f801f0cce18ec7e0861d1fe20e2423b89a78a4a0f7c5f3499f834e098c39a820d0a4a1a64820899e92ef069c1318bd5186e08cc33389ad041918fe2488129020d0a4e149887d035a18fc69888ad1a2600ec0708d4f12ee08bc02f815302aa269a4d9c41d1a7d269e50280070c2125fe6a2852507bd25de39a852507d20f746a2466b8992184231fc29310fa22b4689803b035a069c1318c1900fe199c00f863b0c7a3f04825861d0cb625fc7f8429390fa06b4149806882a305444c78610852705f403b863f13320534117829306c6067a31fc9770c7e081c321866a8c7f25dc31f803b115a098c7f881a704c630dc03f8667003e18ec31e861d2096196c4bfc4ed041a0844117830900be04a44bf80a292ef18fc01d837501b203340738977040e190c20e899292ef22b40be8077034e098c0f28ff1058614944cf863b0c7a412c32d820d042208bc181830900be0d5c0948289134e)))) (q (q (ReplayFast.packedGroup 6 0x33bc67c826b1472033463341eb803a44da0cac5a91d1906460638d3081f307f401a826b034e01540c880b5032a05bc0f58bdd003a012431d863d2096408c10880f900a107ae0b7869104d6069c26a8999188a01fc00f80490c7618f47e0904b0c3a196c5358ff1042213b418480f9014610dc2d98637059d065602a803503fa064413581a703d60c14108830717ba0074024863d2046065462280c3226e34e2182c26b0d32403c820904f1f6201247f88023003a0f342928be31dd22f9a0f5c055006a07f40c881eb1c9a07ac13584d5060a34e435180c718890c1613581a71332311403f801f009218ec7e086eb0c3a0e4c7f841eb84d6069c18388ad042204a434c900f217241048278fb120e201247f88023079a14946cc8ee91b3906560988050832309ac0d38191195e0c1c456821102521a6482090710092320400e857083231b3c1358f8b05960c1469c819117ba0074096876100910646182826b0d9e3e2c165808106fa364c54582c9032a001c14690bd217209f474784cd0eb204a469c826b034e311400f81911f821bac30e8ff1085a0e240f5430584d61b3c7c582cb1c9a02041be8d93072a2f741e98304872b2a2c003815086fb09ac7c582cb034e0084838863b1f821bac30e8ff107120f440f5c52507be3a0a0cac36304d6069c1ca8caf060e22b40f582110252065434c837d208231bc83883d5190215c685c8b90872b0d8c1358f8b059639341be83791a7224fc62283d517ba0e5426ac22f04a2258c6c943959516001c01c896f00bd07f601a805503fa0e5457e85710d4e09ec13581a709aa0a8c117820d201e3ec43ad867d1a011d6e21785a71a091a9e0b383cb8796334a26ac37319dd0e5613581a709aa0e5434dcaf3166a1886063866115d20c0c108869b14420b140668b06872b2cd413d826b034e0dcc3108adb0c9a2c1c09683948c9b1d6c313462186e609ec13581a70c422c1c3268395929e0e52326c3730c42256c3ca834904a62542310c627025223721cac3950545135626a864d04d6069c35387670c4226da43ec4f11e211d9e0968d308d4f013413d837301ba0a8c332822f0d4d1936071837704f609ac0d380d7054608bc1068fb70c9a265c61b46698262035c61b44d591163e2426a4661830e09ec1b982d906ad135613581a70cae3dcc5c88bd5010209ec1b982a3045e083434c8fd9104a0b0c06e866504021354181894917e5135634d8a2101021354083465782ca05b4637462782fa0ddc13d826b034e05b4040820106060d5c16188250cc60a8c8078395845e08320fec03503fa33e457e85710796334c1658395040f0ffc334820714d515c63308c66872b303c06e8cee83fb00d40d381fd072a251c3138b430c9e21f400085708c4f09ac3108627034e1d9c8848656928f013413581a7025a19945838d39060e084434c8fd9058e03146374395834e252c1ca8b430ece44244a343d784fa0a8a1cac395034e1d9c88483d69297013413581a702621d4c5a1868d060e084434c8fd9058e030c5794753872a09ac0d3830704221a647ec82c707af032c06b8c04841f07a453541fd806a09ac10783d70d221d4c5a18b07060e07f40c94753806a069c7b987528caf195c60280dd19450f5e1078035034e0f5c5a1864f221201fc4a3caf301862ba21ebc20f006a069c1eb875397ba193c884807f172203145bf43d7841e00d40718753029a08ee72681a70c9e01fc61b420f80aa00d413581a7041e08ec34883d716860c1c1088699201e3f647d882c715e601b40c48b5d085e169c5af43d784d6069c7b983d68477083c094803504d6069c3a98b43060e084434c8fd9058e08ec5794753806a09ac0d3875317ba0c1c10886991fb20b1c0658b908ea709ac0d39003045e083434c8fd90196038c72682c719451b3e0b7816d195d083e094803504d6069c02a820f0d9e2d0c58383070256084457486991fb20b1c57980c716691b3e13581a70d9e0f5e1eb8bdc8d9f04a414e90028d2305bc0b28d3887af199418380c50422187c5c843498252400c02f8b07007204ac574420f80aa01ac0cf829b06fa2f548018b34806b01546d887531b620154671803516361a445db8349041e346c4a381650d9e09ec037801d0b4e37a4151822f07ae013c002864502021bac083842f092237940c58ef7129632324a3c3731b85083e02a8db10ea601546d880350d222edc10783488ea709bc2d38de8841f338c58d86cf00de05f41bb827b003a0a8c117804f0c9219147ec904b041e0c0c1ab89471b851b3e09681311a361d4c6124349806a2c6c3488bb700de00746d88ce31b9e0d2443e85718c8a01421a4cce31b9e36c4183826d006a2c6c3488bb700de0154094812d0262346c61283490ae20a8c1178955041d15c66718bb700aa04b468d837d1b850d266e7806b0ae20d240cf45719b9e05bc183826d0d9e44847df900f0dda08442b880050922042a4aacfb70c9a2a6a1a4c36306fa0d2406181e88ae309f46f4842f0ae125260c583569283061c03648ad90fa18ec02480010006193a43ec30704da0404825887d000a08420a8c1512171222e13d8fdc90fb0c1c0b781048d23015401a869090f30b0c1af469196361a442d48de68d230fc44a0403599c601547b9888b1a36370c5db8071025a36c401a8dcf06e609ec151822f01ba) (ReplayFast.packedGroup 6 0x1c03a806f00d227a46698b9b032a303c4cc814d083e08bc0d5820d033e1a640be817b01b2413c1078cf8832b222c67c834503230b2c03e8f7d14d501a607c800900de01d402a8069174e2f542d48bf507e6039c5f8406981f2002403a805500d206440ca837702fa05340cf419180d203e40048075006a069c03181e91a720c1c10886991fb20b1c0c88c6e83d3069c4cc822f041a1a648278a6b018603640f48e4c80d303e4004805500d201d444581958b5235441f889b280d303e40048075006a069c03180691a723064183807f003e084434c904f0c4a0e247f883c912fd01a607c800900c600d402a8069186e01fc00f81951c9906ae1bd8610832b069c18382110d32413c3128ff107120f2429283df1cc501a60668063000e06ac03f801f03d62a2c03481511b2501a60038069007a39f41f8819480d32a2c3aa819500c6017c117841d00d2143473e41eb834e0c1c10886991fb2413c31282c71fe20e241e4852507be32e20d5cc4503d63012004c0f900122bf47b98b9b00e20f2a004c0f9006a015400481ab03fa080456d8071160e2cd4063864d15e5080606e80d7040d07f60d581fd166a00e404e80c715e60364040827b06e642f458781a700c2018c4b082f5059226d41a4822f083a08345a78699005e1a1c312838f072507f601c804a8357069c03181ab03fa1a3456d8071160e189c34d41fd83fa0804103cbd500e234c2100c1fd01962f543348627194507f613d81a700c2018c1b980e3054619941ea822f00fe083410086990606413c5648a6a83573dcc57481ab072a2cd4031806103562c1c03f81a704020c0c1b9862115e62b2410341ab966a05f41bb80cd15e622cc3134009801207f401a80f900c606ac59a80c707a106ae06e8e4d221206aa004c1fd013a00d407c80630476251c0048adb01ba2f52004c055006a03e403181fd013a08ec0048253166a018c04e823b128e04a406283cc84a70d2412980dd12b6254211dc75307a62cd20fec035034e03e403181fd060a08ec7b983d500fe193c5ee80711a710f5660c807116fd08ee01a80f900c607f411d8035034e03e403181fd01c60c165a1868f15d107f60d383d503fa0c1c10886991fb20b1c182839501a219421eac12912960f4c1e680cb16690f360d383cd07a10f4e06680e307a3069c5a1864715e50f365ea9003045e083434c8e4d0b6e328a1cacae902562c1a182cc6f025630120fecc45025634e20f5c2cb05e903e601a805501f207ac0fe83051bf10df6510864b00a10c2678481d8860b33941828c2b06fa2f0400e80490c7a408c184805086fb30ac0638c97010205b41b9827b217a00e46ba81a3004241c449e863b0c7a190416182c902021874342868108760e4c1be8104872704a402f822f039a0af42748938860b007c024863b020233941b9827b060a0e4c64b80cd0cc2348418182c48727007c02486410d0218ec080807f02da24f408282c306fb0c0c1ab817d03263482182c01f06e609ec182812b192e348449e817d10f107f607c8df901f200d40f581fd00a90c2609680d91a4107f66728e0302de09c451c8c9706122f0400e80490c7a408c028813103f90c26701827119ca05bc51c8c9703fa09c40b78a39192e0c1403f801f009218ec0808fc1020a0c2419c81e50342068c4c28d748613033449f8d20860b0334690812b03fb031c61541eb81f2339402a8b2303d637e413d837301a203747b982a3192e30ac5e080e3045e05b40128131126e34820f5c0f9164600d47018df919ca03747b98c2b17820094098875f0cc60b1c3b140f9806a01540fe80f903d60c145cd801d009218ec1e68cee860b07ac677827b04d60dcc85e8cdf20e20c1431d816312ed0c1613d826b20e218ec37589770eb6062c68041eb83d605940b1827b04d6069c1848305174e0074024863b1f82412c535821105860c0c1b0430586120c140f5816304f609ac1bb837c86130c140f5816d04f6001c1848393128236144e38150872709ec4a08656861305940b1827b04d641c431d897706ee34c2182c1eb02da05940b1827b04d60dcc4bb863b20e2012400e801f060a1d745c8430586e609ec85e8c81019a344a0f5c30907260c144d6863d20462f540f58d3087270c24182827b04d60ddc0be837d92ee18ec4d64305834e09ac182839486130c24135837d0c76069c825820d045e1904340800707a234c41c986a3186d0f461be863b079b09ac0d3904b072b0834117827b1f510e4e7b0815502a604a4308819314090df6838827b000e0df46c290b904a242f41b784cd0c22175c0ea437d84f609ac0d38373217a0a8c117820d0e6a403c2928fb1079a0f746ce430984f609ac1bb817d061225dc31d4309800e41c40248309003e36140a890b9029a26a2184d07106ee09ec024801f217a036461040f981f233e4184816902e6334c1a2cc67019a33ba184c1fd01f2015401a830919f22e6c00e826b034e0c1451c80490422319c31d8fc114d60ce467780cd19a61a5409a8392861333e4184816919a60d1431d90710092337c00f90b9029a303a1a2c26b034e3f048258a6b068a0842184ccf90612334c677826b1472319c0d3837d072a18ec3208fc120961a04535911904210e56024801f0727031c607437d84d604a485c8cdf12c608bc02f803d19f60fc42d48d028613)) (q (ReplayFast.packedGroup 6 0x177c277854a92d300744b441e5834609c40f241d78362075a5a6c43f09612ca60c2875c9647174c1cf8b2189f6006258dcf590c292c3e1b0835f06523be2583c53d07bd2bf60db8f1292d301bc4b44af989561372579c77103921dea574c21d04ad2b8613c81f693eb13944fa85e694af295c2f34adf899a058256dc2651ed52b5e264846c95ab12ec21a845695a3185476385e889a300942684acd8346285a565c4ab02412b261898f02958b074c2904ac18bb217542474abf8826184255dc4490ba52ade09a812b17392ad63a485e69563170c2e882f6955b1e6c30841e1804a01f40b38a9f00e219243228fd90c4a1bac0f080b895570ebc2428e9a954f0cf45324a9f826a2a7a551c24b00bd2a7e038805089a304d426840a3804a01c40514a959e222a462e6846c951f0ee45444a8d84ca09ac5904a8b85961cea029c23900a52a262778f10950f068c0f24a8384063afa540c32d024129f635c82c094f329e459983ef1cad29e61f483e1166129de2f38f43057929d61f383ed169929be5378e9b07e63a72537c3ef07e23aaa536c3e507d60fa47514a6984d63fc2533c5a90401299644585e694c72d641f08b5294c3177c180436786ce1ce2043c0870f29297e08a82af064129763a386b11389295e318874494ab139c2c3851294a713bc28f4a51a1fa1a2a527c4e50a21292e2d18ea48aa71ac4160454f8aa617042a74a49803a3daa523c4af0241028e09a80a2948b291466881311749291609a812b1731290e4fa85ea948310342bf4a3f8e8e28f635882ba939b27342f541ad835a2b84569812d15bd06b60d68ad702622be20d6c13502562b52051c051035a028a50ec32d143928ee19782a1070d28de2ee82fb0bed28c64e382ba945f0cc4516c5ff1e4928a65148def1bbe149c6f84a2994523abc2948eb0945314ac2988eba944b0d0430c836914471b7c3b74a1f8666017412f4879866621e250ec4c7022a056a50cc4ef0aa1285e1328f848db305b40b786d8942717342e881c094230cac1904a0b898e0582503c54512f51c2614290628ce73d140fa404f8806166438486f0800b0c1c119804f020a00040028960809f19cc5108fb70c964394001804e940b1264085496184c625820f6c26b03d9280e0d381e70d261b5c2cc49ff877e00fc29049fd89da17aa4fcc1450eb927de39e87270ae922ce19488b293eb1d1c387851093e71804194861093e3271c15e49ed875e27ae273851093d305f48af45178b5a113428b49e7881a108a4f2c33300ba096a4f0c34106d5277e7308b3d07ca39aa4eecb151b7e0f946e049db9b5e370c2b98dca93b313ac76a49d784722ef2383c70713ab1be422b49d38b3616aa4e8cc13181204b45bb49cd8e8e1ac484749c9857a1ae43a885e8938f1c4c35a49c5854e0af24e1c09d02bd26fe359907e9377175c30849b78e8e1ac483f49b589ce144a4d9cd7118ee0b2c6b049b1840615da4d6c2bd13531ae437d49a799ae0b2c632499f8e4e1b224cdc2cf0bd218dc3a84999833a0e02320c6410e6d265e3518456932b183c1c3499382622ea24c8c27f036e07da4c3c27912f526162c482030eae40ec185497f837a06fc2e9497b835e07da4bcc1a30c3925de13b8243036208924bacecd0bcd25ce2738516801703f40054971997a32fc2948c8a92df15cc44d4963893210024b0c233009e4304105435784f60d5a4aec27b0545256e016897492b316047804955850a07d24a7c0430a3607624a5c0430031252627c89478bbe174a49fc263034a08c410649398302024406049378aee0cdc0ff831e91670d2c157831e915b17a4445cec70c3121e6266805d02c11d9e13d83608ec7139428947198e321c323b0c4e520351d7e2ee85670bed1d76045811e8eb70a041af475987420f7a3a9c4670b9218423a7c5d51dbd1cd62e386108d9f17d42e0851e8d4f0a9c35c82ba8d471be43a044a389a6128a34dc43f08d91a4619e830e8d1f17f4308468d898a017408a815e8d1310fc343c3b908d91a161538341059d19b639e87270af119a61dc85208ccb3c748474661843a0c9232dc4f10afd195e19b83208ca3131420684ae8c9f131c08a84b08c9b13d400c46478df21d3c2f446418dee1162319c28106b9189e3a385e88c4302c423645b789ea13cc00c45b3887e12ba2b8c29d00d91476195861086ef12ec1bb44eda16a0daa26ac0ad08d110de050813a87ab121c1c943d3843a16021e8c0e102b50f36278851e8797429c2f243c9843a0c7a188c2a906210e560d882268727429c2f4438f831e0e0a1c4c6c70e9217a21bdc4e70af10dde21a84a086930a0418e907a868b00340e94305898a12d217ac17f00d9094e0128071042208ee1ff86330c89084609a804e841f175c0ec420789ee15fa100c1fd1c6e0fbc71741fd87ca0fa471941eb83d62c1c0378ba683d701d40388ada83d30604048811e835712a476141958ba606d400c84f303b505460b989b0827b022c0bc813d023d053608f8123013212ba07cc4ff0d11018624884da80ab14042e94035874a0e8c2e9400980aa00d407c806300120184591807500de34845e08ce514aa294c0a681511ae9053644581a31c0605343368c96829b0b2c7c782c680c3002407c80611a4201c47b98bc080d326e418540618a3a002607c806100c600d402a81a70012) (q (ReplayFast.packedGroup 6 0x249c19e80fb133e18fa44ecd0503fe0fec49188cb13820cf444e8a970aca163c48f48ef83fe23cc6808b5911dd34e602e8333099a0fec69c87c3123534e669c8d01126934e6199805d099a24d4693c9c1113a349c109840f193a4352693c05d0b521642637c05d066613341508c6f1a4306741c14d13813a0af252bc18f06d5240e03484a3042a07fc1fd87bf1206295c6898d211a4e241a698d0f10bd1349e0ff8b589a43017419983fb1a3713343e1c487086a1f0a689c333099a18044e083fb1a2624465ac89109a2718041fd87051a260dee2c3837a9a270ccc2668c81938224ba52bc7bf137307fc1fd8b59122d248e5ac8922920701a4251891b121610d419984cd00ba0fec48184870f85240e19984cd0c021ca64e089348e0b017419984cd07f61ca4382837701ee240a482c3410c2d240e0ae88cf832e01b23e1c5e90e8e1bd4381845906ee027407b815e8f7f1334199860113751eee2eb8ee08da71334640810d00d9128e03489b909451b2e2758a568ccb3ca431f44a383fe0fec36984a316b2241c36984a307f607fc5ac86650d961f122bdc4eb0af51b2e1fd81ff16b2233c46946659a0a42cc78081ff07f6240c3df88cb01421994491908f11e21ad42ab87270a9e03ec48f4665919607fc1fd889d0aca247c07d86650e49128e36981ff07f61f0c48288c50f7603fc18886cb0e0a128a482c6d3120a1f0a492c33d0bce2486790863e920b07fc1fd877f100e233e07f83771e460c4244ecd050b5609dc7a747c39a0a42cc78081ff119e1f0c48289210142227449488f10aae15642a7892491e340bc847489d85520af4357903b0c7e0cdc19e834711e2227419782a105f60dfa682c2831e9d1b4e2eb822f1e9e01ac130828104ee0a0c091840f002a00441d4839b0166012c290824b0492104c308869d0da61e9c3c386d1206e44c419d80250265340e20783a907363c42680c567156a08b413b8c24956b06fc0d8851e8ed72ad43b54cfb86822714795861699f30bc4677c18101220482673c5e919cb1d1c35886f517e1338e4d4845899bf28fc2f54cd78242284266ac56309de328a669c7570e02134c24e4a898ac62a22668c6a308b52c062f98b009947176c2a54c458aa61d1a4dcc069188a328c209840f0ae2005400880b313720cac10a8601138218442de804b14220d544f48c979282325a622c069081e005400880b306561804090818102f2311420989c0994701a410c832b0c02105412f8ca30bae2afa657c58711e9328e2078c9d8022076264bc30101d526e619582150542103c00a89b908263206300806d1dea0d3c2de8a1093730c740908179070501a64dc806898df0ccc140806d030606640ae49b998de13144dc4c6f8812319402e833303fe0fec07b8113021e31bc116801904ee097c0e181d119022d6463b88d29903235c63bc3111e5241fa637c1b10ae2097a632c4c5022a26e677184b08af7304c07d4389879e14ca05bc5670a3d01a61c48c65098a12c422385cd0b8616ec21880b700d103ee275858f0af502de20480fb187600640d880b681f717fc2628ef5216610240ff83fb07b203ec2aa8b5911ea234c19e88d312560aa431f84eb1371319e1d78f0c80d30e2463284c5096217342e185bb086213142ff8611065e092447c840900d202de208852080d342cc03483d9016e1552034c1ff00d20cf446b406991ae24c449682a909ca01a2632c4c5096216ec2ff851c98af1d1c273912a94bb29742f44c418e4e1db430b4c3f89da17a261dc3bd03a21482617cc31187e184c61d4c218b5e0af2609c72f0e49303e3a385e697eb2d6439b866d120e1f1478e85af181d0e2620a84c50bfe30240f48c2118320e242eb8611065e09246098bf51889303e05082bc97eb159c280c4110a450e266108c1917ea0fec280841103fe03dc6108c19181e30bc5ac88d3120e24bc188848b071130be48587c9125a235c47c80a1075e0cf46204501984207a426285ff0baa18441978c130bfe131425684090baa184412285010bb630bc08485ab0bde03ba629c90716b2242a626c3af12e5312622e89a9058131162478c37809603b2617c5f1009603aa615c48f01d914062ea861112fe1404122822d0aca309614185aa981f0a84607450192fe14042e980970031303e1978c0e9843003c006822d00d6047a60cc08b0165304e0bc819e981f097c0d881d898130854602c11b00d92fd61408bf3830601b25acc58716b12fc622c8be78b620af25acc4e70cd9013e214804e800b099c00249f58ab227d2268c07109a125860398960832305cc0c840538b9e2d62013c02700a529be5368a6e940b05c450249ed8b0e27b24f3c4c513cd08460128210894710e4251468d865a1a325f1c26d21c91d0e03c874297bb109489c4bd584de414a5cdc4c317352be60c28af8959706145654a9f804a2a7a4b9c58712e51c260c3870897930d0430c4981831626025e0c17f033d2a6e0378a9a976f17fc3008125002a17f4091840f0306019a564c281159106ae0c281aa976309fc7684ba7822a2e9625885d11df12e760e4823e973704545a64b99855e0bba5c8c5c30be92d7e13c81fa96b7004c00681d896b30c84193832b1e2d2d560d781f896a71744179429784620a5a0f6c1a703d92ade01f80b288ff121c219847e93272adc4c98cd4969f) (ReplayFast.packedGroup 6 0x15d24dcc9f71255248e09c84bf014204a4209850d174e12fc09483fb1ad2103c4348015074e16243ab8bf50e4207fc62b89230c1a26e44954923855e3be4491812090a716244294bf5897e04a45fa4c138c263b92604c5b50b72152a5f8c2a51df12e9e477840e94fb11ec5c149ad935a11724ecc00f21551f4e1e7855d09121f4a455c43319c51f4e2f4874d0e3a14ca3e8c1c909ca41d23e4c2a70c610e26275858f07111936291851f077a19323c7c3371e8104e609c88168ebf0d340364623938e0b0209cc623027222ac3af878f0fa6120c3e886030f92159c1fd87250f2e10cc153841115123c443e384e31826315a3e9c5670bea17041c747d18c4622ac39287890f921e5c2c48433054e265c4ec83ab15121f1a3c7c623027222ac2628be70ebe10241fd878f0c061f2c3e4848b0bd21d1c358872318ae1f1c277856118a63c440e183bd1a020aec00c87970b5e07c42ef909b0ae91e3e3c7848714f91e3e1fd87d30f1e16243a0873d0df21c9c62b87d109de158478883ab1e1929f61c987890b121f22455c32d098a04545d384b10b9a174439f83210a4210644f4815c8ebf188c2628139097e175c4f983fb1ac202843af885111f223ec2c487410e7a1be43938c5711ee1f3c5448483075611723afc0a10c46358409c84bf0ebe22ac2b38bf1090a1c9453e4bf18682271467d86b10b1a1b6c7a085aa94fb228c21985890c8122ae1fd89350b121cf43938c570cf224ca3afc86f090a028425f8725107a1ca62198ce313891c9617e875e8cf313bc2b0838f88223c4209cc38f0272131430086790f920cb43944679871e04e426286230c020fec33c88ab065a04545d389c1096207fc2e8837b06421c9478e915f06aa2294681886e91570fec3c481c9114e1f2c4558a3f0e561e5a51fc4e7054e340435a86af0e2618c422589729157139c2c385570aca144c3e3870d0e42315a453c1c90b0e210639e871318991cae2ee8d268cf318043e2832d19010e3e09c8623071e131449687c9065a04545d384b10ba20c848af8355090e21b445388a2871f0e3c09c84c50c4619e4262872b098a121c42087890f2e229e0e48871854e28fc2f448419a7e1eb23a4cafd1a711cae33c87c4871f04e4311838e8cf31804604438f898a0fec1c78679065a04545d384b103fe17441bd83210e4a1cac19b82811e3a1b7c1b5818f02b601b404e835505820af40e482a7107919e6243858707261e240e484378bd21d1c38786b112e61154160438f898a1f1408a8ba709621744243832d06420a0403689e906aa056c04e8a5d113d04e63118139014212fc496886d0392162c53e41398c46028425f83fb1ac204e41c785870e6e1cf478e86f70e4e319405084bf10de27142c38c57075e2104682845c871f04e405084bf07f621a42c487370e7a3c7437b8727138a22ac62b8bf1114d04e609c84bf0b0e1cdc37b8f1d01420af42d883af08b504e605084bf098a10dc43885890c0a19e4407832911e60d2c07b811b02723c6c1c74437855e0fec43484bf0b12181433c87371e3a028416082bd0b5e19b40ff8237046210dc77280f7066e0c9a286c5870e6e3c743a486f705820af42d8845b0a1a179a6b4c0a1097e227c43489c50b121aca6b0c0a1097e121c6734d51831e0db26a7c5d513e535162e883269a7f22cc1a589f315fa16d469cc2f91731349e17e85f69a0b120c3e74d038392340615382ba974f131c1968ba694fb29f43024ca38386314a438c60110a621c419489c098cb072416048ef802e00444774c5789d6163c2ba4c09865a0454258890b8b761842353c6a70c0923ce19482af06960c82477c3a907362b12311c8f309720cac4778c5711e612e410c821503fe10245f383fb121601b400c8c090c4612c41aa84310b9a225c61d82a7120e139c609837a98af23cc25c84bf18ae0cac632860113821f2a62bc8f3097e12e42048c65043208545f387c900da0064604862309620d5421885cd0f2e30ec24382a70f8a315c2f44c6f9d9a17aa5f8c7cf09062fc2629c4ef0ac2147a5f3c447023a12c254bc5590bcd283e5f3845a93ef159465146a38d4611724dcc601055e2522311c4b10ba22842209c4130c45249e2c3870a92470abc1aa831e8c47188c19580691246060c49349238656248c18f4623865601a431189279df2248e2de851c8c4723cc3118120923f0c7c0c181209227175c28e491189ce161c779851291e701a419584c511df2e9408d8571141d23a6273858713ed2336264841108ce110421f840e9197157441848c38992176428ec6010a3922761cd87ba8c4313241dd86208f870cbc4e047bb891a119a2bdc5ff0992176428e44a3868230fa188c28103060d7207dc0f7062101a60348903094607fc1fd8c6f0af61eec6298d030ac2155c3e188e3124a179c07d88c28f87231449288e88f7731bc68287c31a0634042b087bb122a231c4758913067a163c54b47c383fe0fec4658911122915ee03484a3066601744818c6f099a07fc1fd8d390af6227468185610aae1f0c47689250bce233407dc7470e4603ea44ec05d06660fec68d89b88af70ccc69c8c6f099a07fc1fd889d086a23bc6818d010ac223642bd893291df0fec0ff8d3916b2232c497457b855215ea465c05d06661334693489d83fe0fec4778b59113a340c680856111a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21dc191464f946225ca311c587136907060e08f3319c624ba0e0cf330c9e1d7c49a886f0382072415788a5047f28fc35341c183823ccc49a84e70ebe193c196823f1aea35c438587570e6e1da4390872f126e229449988b30bbe1d2211fcf3310de072449a875f065a04544798321114a0cdc153870d047d0706799886f039224d43af864f038235d442041c19e6623ec49a84e710de0cb408a862306423be439f8c81114a0d5457e81bf03811cbe153872e90ef16ec798475f8b16161c43b464f9e66243231cc34f0ebd08fe2638115054e0cb411f863903fe133c5d246238392340c1538e0d0d5e18c426784310c9d113e3708644886f10dc22784510c4538be2c5858710b926d62f28ecd136938ae2ed85650bed1c3627384330c621c34357897308aa0afa710c05915bd384e17f89989c2313344e04e0d979238267958d009bf302b4246846890ab163c42a4df589ce15da191c115065a193c19184de9bcf072451889b49bc700d41ef4dd7850e19ca6e7cf110086074a6dccec90bd11d6e77c875b06410f46009801708910a4607383d0851f0a4414786ec9b630a1c0fa4d9d834a189434c820a928f175c27789469b33157440d4d93854e0b326bac4bb123935c648e8435121935a625d88ec9ac30adc18f41c18382087c0364d51890a12244864ca587b2153a081cca51b8a2cdc7118e4f04e20b2c0814ac5802e00442798ac49a7f05f40ad4d3986420ade15a82b70031349e27a81c09a2b34541b28d7c9a37103c2114d1384ee089a682c48d05fe17ea4e1c4cb138524de275858f126e185a09cc0ad0271311621885b1188933ee1ec8550864701ac0c5832299c7175c7984c459a2611b2610c1b503a5270e24687cc847f1cdc39e8f1d07b60afc11f804d1385271e2f38ecf0e8e16bc51e489d988a17aa3e6c0ad08dd01a6034882c8f77271c3b1413b8f9a162c3c64069827601a43dd84c9081e0e9c44e47bb80d204ec20887ba96b307243ef49498bba123479e47bb898610fc3dd47cb8aca167c2a7857b84f216aa09dc0690bb23cc409d44fb8bbe13ec2e9413b80d215ec09d8ce318421f2c2c387371e3a252420884c908da02744e288a49293161c15786010f961cf439385d907f6103c4a48b5899c701a44618ce28f97247425e87ca99c715ec09d8ba7125d334e2ec8f3090a717342e1885299033be4782832098cb176426489f28af701a42bd85d91e621de262bc1c90fb931362648c41815a11b2429c1f10aa915ee034857b027630742c38852984311042074c1d897a20822bdc13b00d21764264851d0af51f4e2e7831e8af715ec5d38c130c4d19b626989168c4f12241c9457b897a2e9c48b413b905e04ec03483fb0af6130c1dc843f08ce120c301862717ea1c8c62b882a8af704ec034857b077210fc261866d08cd15ee034843f098604ec1dc8bf508da027423384830af616242f487470d620af443585af0b1e1f4a5fac4ef0ac23c4209dc13b105d2e6e3d9854e827704ec034860306060fec41488cd09062fd40e48627098610fc5cd4bf589ce130c21f855f0bd61d1c38786b10e46144c288837b0aea071c0e583ab075a09bc236820b013a1a6415e82ab0c49188e311897297371c3c358897317ea0b0209dc57b00d204ec0348b9b0e82214e1c9848311991d062c385890f1519de2c38852827710fc26183fb183a1cdc388813b0726120c23383ab0abe27aa09dc43f098612c407b813b013a11a4336c483072504ee3a086770e6e3c7409d82c1057a21a42d782370cd930762c38c138b1221a25fac3ab013a11b25f8c2af06a60c7a2bdc57b00d12d6662b8932964701e456649d58bbe2c8a4dcc4c3087e010c01f846c8caf186407b865692eb163c6208c569247175430082af0bba174a3a4c34b0e91246e48084bd0f6d18d631a85e680d301a440b4903855e0c9a474c58712ea27aa453c28d1aa11c562c5870a8da70ebc4f689d50e29104e0e487d886ef12fc49141db9de627aa09cc19d02c101a60ed813900d22e9c1bb83fb123610d4496886d0b16334a034c32b0272076c1bb86d311d201a4209851d0b7a3be4086857086ef12ec48d41db86ee076c09c8903174e175479887c50f12229c491c4bb0f79240e1bb85d50a3a1b4e25c84cd08250dde09c8377174e1b4c1bb47018b1e1852369c1db02721b4c25d87bf0f791b4e3df84128a1b0a9c8958626875306740ad43778752076c09c83fb104210d425d850d125e161c2738b590eae07fc38083770f9603dc1968bf11da9143621a84bb1206161c273850d0e6e0e4c76a84530e221b4a481c8690b120f52369c2b912e50ea60ed813907520a8447484bb0f7a279410a86d291d3104c03489e48753076c09c83fb07521f2c47d892f123a161c25d8435120623a43ab89e50e020a34609849c875304e41d48705897620821d4c32b02720fec209806900ba2794146829d0752161c2738821086a1c142ba880d0eae3b94380861309390ea668d891683b704e44918ba702520ea409c89230142103c00b801500220e6c0ed80b3125a21b40e483af1839248e25f812908250ea625f8129082604e45d38923097e04a42098139014212fc1fd89b90b0e23a439b858d0b1e3c746328f0110de103c1d489f710d526e678083fb125e103c1d488690b121cdc3ab8f1d0e42315c4dc858d1842) (ReplayFast.packedGroup 6 0xdd43c387530ada056a1b3c5fd1efe0d9a3a9c5fd0296017411583668ce315cc10643a980120cc47b985d707520554308849b0adb03846a8879a87530024266803b0662175c30883a900ba074a1d4c3310752052e00b80131f3a04fe62c80668013107409f800909960cb40a580570ce2073c7608c40827f002420e856d0ce204fc2e88c4c8ce3132c2eb87350a4104fe02e90f9007615b400484cb083a2fd42eb81d30026005c27a81af11a2247409f85810ce104fe2658f73027e050c093846d08de060c0c085c310be03aa338c5d7083a002401d81d3123a2fd4265856d002e13d478881c31ee61f3419b8f4d0ea6155c5fa85d70ce2219c26987a70c211d4e2ab85e70ea21b7c19b8f4d09960f7c3a980ad0522056c52b89b48f9b1f3401d81d3123a06bc87c84cb025213643a980ad052222140ad80cf1bf91f3601d81d3123a132c00b88d10aae06bc87c87cc8ea7132c3a947cd8bce1d4436f84cb025213641ef87cd015a0a440ad818f019e2c6c6fe861306d626d23e6c4cb0f99247626588df887e3102468caa718b218422b6c009099610745fa8153066611b423785c30b9a174422085211e2243e42b688c78b461602442c4d3123915b62ab85a30ada20ba433c86711a23a74494456d8386221419b856c910b120c01d81d3035e070c1ef8f7310be0bbc44288c70ad9217e42f830080131074004805d029521960528e54829718042eb832d038213c4290803b03a63c240a5861090c721942c78862918f184c4ef48bb8bce1d4436f83690462249243ac2ef10bf035417b42eb850a07da004cd510012017420e85d710be00ec0e984f51e22105426385ff0c220bac0a48f370965217e20e8009158a148427a80590032173426381130962173c26f8189014a026a425c06b09bd1cee2ae88b8829f38643098e148013262c01d81c31d462b1402e841d17ea175c0e984f51e22155c004814e8ce323ec2f388bb1d950bae2d485a3035e43e47b980670c220a2c0a48153131e01b42478e310ce1053e4b988fa8013155c26685a30b52105472b8d5106b200ec0e981af0366004c87c8f730012053c61c400990be049c1ac8337038630e4304856d0012212c6ba835905863d3419b873b05d62aea42fc35905863d3419b81c302fa060c0c3856d109635d439d800980123abc2c788df0cca080c43a484b918e217a39dc73b10de212c30b88df207a0aa424c89851251212e3b4870b0b1220e239dc73b11be19942b989348e77391c6ae8df116ce1cec663456d8bce3b2c3a386b1092741fc40242359d96299411a839309263e8211ac5e70ea21b7c1b487470d623b2c2b6884b046a2494403484ba0fe212a61cc611093630e43cd4e578b52168c01d81d3035e43e47b9828b00ce01b43088153131e123c470498b899a175c20e85210b8e016402e84f5158a3dcc30881531316123c72b80189d4710742eb84f10a423c442668ea28fd3128c3f44eb1867a0daa751c557038617f47b990f90b0216342ce85a50c2201b40a48153131e3a8c19b8eaf9d96185c3b486b120fe2362751c48f1c6235443384ac580ba10745624d3b9ba238b45a28d3b0e7632c26accb611d520f947504d559aaa3a441b28e3e99e30c046784d3387c62d5a678ce4f1ce2184c73a4c398b7e0a4406a8f9d1ea20bdc035897a922b356472183651d9522ee3a386b120fe22ea338cc3919e22cdc7118d331b0a19c2475c10d06aa065c05e818c918f23ac46389151d3b080c3324e9b8b8633ea736c5df1956174a44ac887112937ee73a8e731bf639947368e838722149c6ffc573009d224e6ff90fb0fd5221644288929cfb1f9c2ae87e29c7713c42c290f70a3d215642a8ad099570ac471d4aa79956184242ac855154e212e425858f1099215642a88569caf03d472ac3011c9b02ec0764e3d9d723a4c3098eb69c770acc00c4dfd9bfa371c6538cf3221239426ffc341068e1fea67bc28703ed32ae7a38066963733dc6ff8dcb1caa442465548bd80d6168244ac8bd068e2252470ce3101e9224e58d8a6511260d1c45d48939126163c44848bb9176163c45c48858bce29943a2833d06823b1444287011105201640288d691bf23842c788de9c7339941f58b369c6b15744084e3382c2057c0cb81269c630c04704c0bd01d936ae2e882ee9b37122c4714d859c9e388c1b28d329ae30cf418548b189a62402444c8b1068e2222443c341067a221a30dc33d0616433430d408d811a023c2e94d0f82fa0d72669c4cd08452f9617b82ef017a0334063812702ad2e9626384ae8ccb41fc19e866490ff0aa4153887e947f175c51f4b219c12241251fc3330bfa3b62518c33d0c2d26d647688f709a60f3c7334973916a40bc83f476b888e12c230ac76b0c29116e245885885730ae422d49698392271a3afc1ff0ebd21de08a84b4908308e44b4475f87f615e23abcd6f1b1a15cc6c2457589ce15d23a4cb0d18f635946bc8d7f1516343a39fc27b06bd1c861a083688e1b2f946cd44f99c862fec11c8daa86471be478541c199a6070467184f9120e12ec191891689f3070467184f91e66122449744f98382338c49688690b123ccc1c9892e8383334c0e0443789f22c820e0c82d03821a9c0e0858716b2205c21b83928d4f121c40b449f89a6127a32bc3b308d9127e3a387450e063b1432b849e8647)) (q (ReplayFast.packedGroup 6 0x34cc5b148c79d6e3aa41f58b6091770b6c2e9489d872237fa443c5c30b8a026a42ac4f3076e3c42002c0730009211e7df863c8483062c1ae41418bbe1542004c1410666002412083b910aa211c39d8fd709360ccc26589ba90c710fc221812690ab132c056816101ce11ba427c4f5039e147a423c4cb1225201655a822c8fd3166c2cf822c8ed705f40ab4241828200243b582410bae3f5c2668333091e35445564241899a0ccc2eb873b04820ef402590d3002618442ff839b0f7f126c06c8e328ed71efc0a0475b8032044469c473b84ba097c290829d09ea13c4116473182fa1d6a379c4eb13611a4610186908d430b842e9423d840608f20a0c1410906133400486a10772108c2378467119a02c42e68ec10cd23c440d888c68d4335440a046878f0e1a1c368467984620da21c7c3b7088211b20a0c141071e13e61dc8bf48927166c2c0438f82821334004838f0772108c47788df1a350ea6118863e871f050426683a90012175c2fe84f1071e0ee43348f110846279c1a286110b460cb43508581132243dc7818ac90c4202c403585c30ba211bc0ab84dd17ca039c47d8885110e39421c7c4f10bfa05041d484cd0012175c2f487510dbe0ee43348f110846279c1a287590c22168c19686a10b02264487b8f0315921884058806b0b861744237815709be2f940c780e7136a3ac43f4434383fe18fa120c5fd137505060a0882e846b2d141f28e84845737cc4eb8d6e832b392472e86131cc1053e0c58320828305041d485d7029e2fd462984ef076a0ef41a281b303a606bc33c8f53194a16346dc833700ce06542478cfb07b2298471c41959d3627520a7c1951cfa0ea42f487470d6205041c781c104820024247814f038608d4115907f0e7508d62f487470d62124a115c33d0aba23520cac3a9071e07040a082410012065426784f910a9065611583a90bd21d4436f8141071e07041208009032a2e9424785cd1d6e2fe411a851f10a221240e18eb10de622720cac38f03820504120800909f20e3c0e084cd04561dac1d4814111de19340d981c30bfe17a43a886df0e8e1ac400485d710aa0d0c2088f110b9a17040ca803f091e21245fc8c5b1d621bce0b584d0845705041c78241099a00245d38423075608ac2f487470dea366456a8e7d0d620704247814f038641fc464414f829e147a115c241071e05045d384cd0012108c1d581c1075208ac27cc48f046b39045fc8239046636a43988e16845717a43a386f5108e25cc427414f89ea08ac48e8df7179608dc6be41418aae0e3c0e085610de605042678ad114ca0cf440241418de60ea42ab85eb0e8e1b141c781c10ac2090426680090bae08d42ff876b029e108c5d284b3076a0ef428d85a30c22123c07b810f02820064431806d122a07bc50981ff0d2220120a7c2350de6155c2f587470d620e3c0e085610482133400487590822168c45d84f903863f5c398848f0926053c6ac86131c8608cc5fd4493892636e2431c35919e113e62f587510dbe148427a848f0456218c27c861306d2247648e823104722f0a48ecbb3046635da45dc5eb0e8e1b1435881c11176070c83f88489177070429085cd096203dc424886585522472431cda717ee08e471f42358de6155c2f587510dbe1d1c37a8561071e070412084cd0012219421183ab0a36168c423848f046a063c75887ff15aa1ff211ac915046a218c19b86131aa908d66d28d150469218e6dc88bb1009211e2f587451d8a1d1c37a8973108e218c518497395aa216248ec33d061921961c78ba68de70ea440643678f0e019c1b386f2871f13c4432838f10cd219643285a30cb52196280832d0752155c00488650b4617ac3a886df09e216042088521038643dc01f8157031e25cc758880090cb140419685a30d4310342788581082214841a28f0300d6049a280c5fd06db13344dd4343a0fe2112120caa7075213340048501054609e4130891d0382108c7748f530b520ed41eb8a5713160a342f487470ea21a8435886df06da0da40c78343067a263c73e848f1bf621943268ac50386180c12084d10581263e266800908463ba42478eb51d56385c75c8deb072215cc298804e8a0316a41d488ef18b224740e083d714ae0a3400485d70bd21d4436f836d031e14041a281b3131e36642088f110b9a17041b48195067a00fc0ab8af9091e39f455d8ac508aa201462e4ac58726162446b4abb9d42184c752498f8b520ea41eb895d0ea6263a52bca57154f2fd46298561076a0ef40e981af0b4e32924eac9d50602123c7394a5787520f5c4ae87530b5238d44c7c4df091e38f23b5c1130ed5262e13b8228930b184486d815c9253137c259491d875213c4151827704fa1602468cd8717ae08e4711486789e2147c71d885f80863c423e6c56113a51d4e03582a28d0f3e043ef82330e710ea619880090bae0ea426686110d0e0a847dd8d208d0f06743434731836208aa343c33102ba05840a587308367173c0d98dce8adb060c093434580260d121d4c3310012175c26686110b8e14840ce839b82ba05840a5808b20c201040338375873600620a1c2a104bd00262eb8f310012175c19883a9099618447b9849b0ada0dd479685c90996050c343456d8bae0cc42658611082a019a1d4c009075213341988f730bae18442e3849b0de6148420c806706e6) (q (ReplayFast.packedGroup 6 0x12a4c6c2d716ed261e3d98b7c9307058c0b5896789be2e0a4abc0e316ed254e5c0894d81d22dda49dc5a3170922de216842916fa226e3d98b7e912328e45b4488f96ee034406a8ad307d22e023aec0d116ed135623484d50eb9220e5ca89d091030cf43fe4825904a223c1a388b6904b0d0419e88808c5322441a0833d110516d61958d768a9b01e444d43ff809600441ef4247885e1baa01cc0390165069602080b2807b16a415081a5007a091c2dc85b50b7a18342d3854b07fe2a9454c83e707d62a844a980e91ee6034c31482f287ff00f47a985d50bb2123c2a683fe8c5326444c3825c8a9b17542ec8d51155e0fac4af43ff92ca2acc1f48ac6848f17541808ea914e629c41f58f53129900f60d285b90b6a175414e82a10b4e00f41808a7112ce3ba4007854c807b0ffc0d285d70b7217542d38629048e00f42c08a4d15521ecc54e85731066157c41c4629892a069431490c312a518a616181a521861ecc4c18a9d0c520ffc1f9829d00da06944a081831396273c861882513c518a614e85a7034a08bc31490c3155118a600e806f00da058c214813304ea430c54243ff892a06942dc860d053a0a841178aa512ca3aa44b3803d0b4e1044007801b008626345678abd0afe01b412e806f085208b40b1813306aa09d454941a5854208bc4ab804707de0fc45638ea905863adc06a80e101ce24ec4d78a0d00fa0ffc1298541131a091c1288a59145610540d2862915793ade4ab83f114fd3abe217874a92af16e42da85bd0c1a0a844ab89651d52169c7eb8f73092a152c12e8ab313220f8456380e901a60bca4abc5d505420f8c4ab830114e612544a6495787da0f8c2dc85b50b7a18347578957155e169c0748fd71ee6034c2a582f313220972757c3ed0baa176424a848f12bd3aa62ea830114fd272e56089ca939f0fcc2ea85d9045e3aa44e7803d091e2a82754c66320462a6a4e7cac1131124ee49d83f1139d38360748a7e807b00f44b34d77864a060c18f43798bfa17541bc8f2695cb06cc0ea461b907a072444f43799d5217dc26783790b1a137c26c81850e560bfc2068bcb0b9a16140ff8ae5065a2034400887f0c352b9675485f509be35dc2fb8eb7079a0bfc395818b06f2166c1ee80e91d5e183c26785d515ca147440687f11c623832572c7f1102e20046fa834715c90de675485f70b560de426c840d09be160c12287529d6f136426f8185081a2f2c2e685850492219c0ea4eb3812e047a757cea90bee03842fa44138826203a6bbc4df09b206146bb4ea98b861364751c4df030a2f2a324c2fd05d9041604086490c8a192c7ec81010d02209488c81049d3f003c00b83c09b57178c0044c718866121c22c4c6d814236aa608c5e91e423afa4c9c9931821288e5118bc88a9b07d42a64ba18b8a173c2a54a45948a2e820c9c12d0325263e26483b9131d2ab66388aad18d93a6e00a844517e70c145fd84ae917f31bc48947a18656091c13d8bf31df11e7e3d084bd09761e7a3d0c7a1097e22fa3d1c8c9097a1e8a73ec4f5039e19a272bc2ab013e0af272ace9f1d660fb47564a3194623ac2711c5d71c45391e14485809c8743a454d4e3f9d9a145271ec0a10ee538ee06782f08b5f1c3c51e85af0a2906a60d181a9057538e62ea85d91aa138d68178d008ca7010c32983c09c632d644144e2384a2075270cc5af057538564b488589bff04d457947658eca14420f3c26503cd37f68118a9e9bf701a425741db8b0e076a6fcc5d50bae32926fbc48b120d259e2eb85d912cd37d605087789be7167c0364dcf8bbe0bda5afcbc316be16aa6d5c4bf1de1129e2ec83331e690e9e1d384a7081d3696046801896530c1459484ae843308641924d8789920ee4233414f830a053a6bec60904ae0d9a4b4c58b12d135de21f8bca9ab317642ff84c30c213456307825a999b0d1c156830a892713dc2494b959a2a33345ca4d33847201cc77f4d218b36081a68ac135172933c6725852b1b7922e62e18daa912322e41a38890999f0a0c1164c1b899211ba511ca2313c12e8e25f870a972f2e5c098812b17452e5e5cb8135199d2e865d08b7c98232e04608812d18353036605812d18292e8660b812d18192e565d0812b172933360988ccc994b20d40e487e698bb0cc40ae4c4192fe0892572cae518860fac6234c398a76174a34ecbb70d390c36156830c97f7061408f429984c60a625f2c1b704fe07d25ebc43b0c492f2e206830497870a1c0fd4b67814212fc6734b518bfa27023b6c71d0ed92d3619790f4936b121c4da85e8963714c42948e6895d3088410a81c08c530e34017862895933d140fc495987423c044ac84f707bd08a603f8165020d06fe1148225037e15fa562c3710c2108ee11d8a9e957713c42c04a3194621b6a55ac4c316991b9e37a86e6955b17cc6394aa789ee0f4a548c06f003a24f2530c32d0641135626584d494631b145184a5781422712518c2a9061927ae154863093af1ac415486310e1612e462249d5854216aa4dac74713631bd478543c986560f224c7ca910a4125ce1e9821d0fa524762a38cf690ef017466945758b0e15d2263c4c710ed246e2658df8922b161c6fa437786ee246a489c58713d5237e1958ae8804f01cc013421180e2084236cc1650db1235614d806c89db13b42f3488b911617aa466ca6f16a2) (ReplayFast.packedGroup 6 0x5e45b88265016a2b4c05f81e5170e14c421686ea83cb02d456983eb127505e614b82de80932dd42d281e50aae0124169854f016a05e226dcf4503ed012605a804915a50b961348ff684ff2da40b9889083db13c429041b787322c1a0bcc1b715a5042e2a18b7d02162dac0bc842b084a2e0c57c8b7e82f309fc5b881791706150c5be800105ca02fc16f8b750ce209f413b84db170e2dcc29881ed14a21382172c2e516d205e45c1853b02ce0d6c5b6453b84fe2dc42a18b7d0a762de416f827b05020a245ba8b73170e069c2988a168a770b945b4827f16e20b2c172862b16d10a5e14289d116f109fe0bc8b8305be09fc5b98287170e0a5c13c8b75017e0b945b4828516f205cc32c80fd09c2000426d44e182162dac2a18b7d092212ac5ee8b7e85a709e416f417985ca2da42a1847b16f9042e0bc810b16e905e62a2817882170b7c05f8545170e14ec5b882e516d205b42a18b7d052e01ec000828905062de45b982cb060e13843a5810b0856124416945458a762dc41728b6902da150c5be82970a6210b416f854716ea02fc2a282cb0d422de22a3c2df0a862df429d8b7105ca2da40b6807b000209dc13d8b7316f20c1c165847b17aa2e0c3458fbf00c3018408545458a861d745be453b802614ec2a280bf15c22dd22a2c53b0a8e004c2a2874a8a8f150c5be8001085a3e6c5c3453b802614ec142898d03e914ee2a58b850a7602fc2a3453b96f2152c5c2853b0a7e15242a18b7d170e1d76216874b85ca2da40b6862b80f60a5c31545498a862df45c3842d05ca2da40b6829700f6005400082c30a922dd405f8be51f622dcc7df8307021612442c0840f16fe2814169454b85ca150c07b85570a960a1c16f454b910e2e842a585cd01351a8613d828116ea2dcc05f91348ce30b945b480010d5a2de486e82cb16e1152613c80132245151616181f88a8700541ec44e18cde413c4f7440583f2150c61c42e5802a0f644478b7c85c308b4508822685bf000403642d389c22e0a163ca1115fa0c9a159c0fd08090a5e000826d84c201b2123c2b110a613ea0fdc2b3012a1a820f2c001037709f403641b984de19c205ac9531ea612545be83e116f500060008b85016a2b4c7a9804b16f600441f183d916f9000605a8ad312ae2db40008b710b522dd4132807903ca2e0c0dd81b883cb07940c48b6883cb06145b5818b16f200045b882cb058e3e340f241bb885606ec5be41e596f200045b880b515a63f5c0f28b6e837302d4569800116e2058c37685410eba2da40dc8b83031606145bc82c716d506e605a8ad308ea254a05ac00116e2058c05a8b8503722de40be818b16da2e0c03a81fb16fa06ec2d490c316ea2dec13280231ed506ee2178427170e06ec5bf41fb83722de40c58b83030e11ec5b441b9816a2e140dc854683770e8458341b983722da40bd8b6d00ea06245c180b5170a00045b8827102c6168c3a18b87048e1a920dcc00116e202d45c28163217e01dc2a340b5816a06de1f890c316f502fe03c807716da255c569406380ee41c2024c3f107d62dec7748b7c800300040248ad313961522024c063000205ec5b6807503122e0c0c38b7902c601ac0248643208218bc05f81f517ca06bc5b98b6f052e09b45ba842f02f3169c5c340bf93960002031c00100d625b44b5802100462dbc5bd81af03ee07d42ef82e5017e252a000c17916d200040314179929a0b4a031cb6d02fa2de40bf8b8300c615143098b8680c72db40be8b7902f22dac0dc81b716e60c9c183880080032b4c03a8001170e15140d781b716de2dcc01080490c8618bc4e78b7900c60a5c170400195a601d40b188b703f60b7c00080210c562dbc134826f03762dd452c8b7285bf058c03a81fb127a3dac5b5827503062de2169c54912ae25b44b580ef05a60b7c01a8b8116d211dc5be454980d628040fa454580d607dc29f891d16fa15145c2806b03ea02f45b4847b1706062c0bf8b6d129a018a2a2c06b03ee14fc5c2891d16fa0f9c5c041fb858601ac0fa8be5035e2dcc5b7826f03f629345008ad283f70b0c5f28b7304de01ac0fa81af16de003c0fd804b15a6018c3a58b85085a15145be45478b522dd20ddc063170a2b4c03581af140e2df41f2894f16f5018e0318b8715a606ec1618bc30a8e02d20ddc063170e2b4c03a81bb16de008449e8b6b030a2e0c23d916116f906ee0318b8715a606ec05a406395a601d45bc806316d606143098b82837701ac2a3897a80c72b4c03180b587d62df2031c18f016a03dc0c680630b1a2b4c4b6896b134a005c0dd81af036e2dbc1ef85490e963d142148a3916fd269603189a5113710a444d49a58102058c03589a480c701ac569806304de09d41348b7316f22dd40db818703062da45b58a5916de0084891893c94b342841aa89768dd73e1437580031f4d29360be818b16da3abc5c14a398b020e9a4e7ca390a8e273a51cc01707be273e4e78b7c9457061c0604a0d85ca174c1cf80951d8211224f1c3f107be0e645bd42e185c22dd24ecd06b170d27461438b8700d6184c4b3429584c608c414a45a58b522e12170c5a51709099e0b482670dd509b61368ff685ab0b8416a80cd16ed0b8606a8b7685ab2e044b6896b0eba2b4c07a82e105aa0fa45be8035806a0f624a5c39f1295273e2c98a7c93970b745bb49af93b2)))) (q (q (ReplayFast.packedGroup 6 0x23962af88e499f30abc1a58cf911e518ae1a5862a8137044c04d4a7d8866028453e845892e70cac4b944c1899a1302253c5fd094d35662178f6c956b0174266815c861b0d1c762903b0c32133c18680f715692e6e5f28b9a840f35641034ebb84b606d45c34eb7855e06240c282c705ed3abe67782f69d3700d42a749cb89ca272a73acec108d1391e667825a9c330aa45244e119a0227140e188a7813a229a703c3ab1bcf311428648a790f2229c50f4dd78666437a57ec5cd0ba22bf269fc1831a7d35663d985548db3053425944c180ba3562097c36903fe0a344f24101855a2a7419c899b0db20dac040812f020e04042604dcf866238425a8c331099a2d42111c5d71b9e170c1114dcf9796046c206806d0dd608842c14da597961944206831d0b26160a3e9c21d0fa60b92111cd7d09e23c94111893c9afb0cb4797422385be0ef4111831717a91a2626186889aef0ecc4c340b580ee02d26bac05d143e0a742668d5990f214bc0af4cd59cca37142988e748d37130c34d4a5f865a297a33cc3390cf23afa659cb8d196533461538a769963176c2fc4ba19b0635942988d8c906f29042e68650906b2e3465845cb906a156c41b45518b9e17142e585d10aa2375c5d04a958772132454a46b38d660af42d88cd099833a6474685731c0d32e627a81af0a3d32be15486b120fe44ac0e184e30a3d328626987bc98e704b40024c6b97b204d469a4c3f8412019a118c2311759094e6958ca104a62f3a61cc32b063d2f8e760846c971b2e3423d84751d092e3674384771d212e265c68c6b00e62e225c6c07900e22e325eecbdd1972109c65d4bdd885610946604bd58bfe174c5e1c447088a00625cec3cf090a3a125cacab7034a14825c3c03b03b129360d3826b0419211e1148847149913fe27f821b0b012e16195821d04b519c633883268137111c04d4b8380ee09a42168f6a97030f3c4504b7f89fa13fc5384b7d8bb219aa5bdc329063d2de62f48ec712092dde03485b296eb05ac0ba8c7296e700cc6d24b719cf22c6c6e44b6f8502391a45dccab1175282e5058156949b007c8a34a0b941629325b6c21d15752dae239847519591b9e02e8d1a87eb121478686e707e92da6275870696a7070c83f4b07881a081a57ec0350aa92b866c385cd0cd128c607b8a30861f07fc1874255849a095429084190b092b4e0138fbd20092b3e19e84ec957b10442bf4aa983ee264413c825895470cac19790e11545267600a80110165203e2af880e850b16941428a008f27267419e83470f252a9e0379048954718cc12c4a9d86720c324b6c5cf12d92a5e7598f19023d2a4e47184bf0f5904ce0398132939f273c2f44a85995e23e2540c12b1d611e765b3879c94fb26a415f4a73812628aa23ec43909a611f2538c0a7015e00620c9c165032529662048e9a847b162411e4a538c0235f2002c16f00092946212912693df16e44f746578992195a343cfbb0d0d19561508654845304ac11445b3898616ca526c1811ee11d6e196875a873718241cd4a498b12379a27dc58b17390d9e300836682870cbc0a142b1856213ea465c55f119528e61cc83a308d928de1948d38940f00fc79c419380e2064a502c19b0709280e255840e9403170c5a949ef8b82173c2e38de2815302c4054843693870ee44e149e38ace28da4ecc5db19aa286452982871ead275e1988d5891370cc444d49d186720c340958c3e939f42d4758454b865e152a4e5c9f507562a5c3a389b793ae1d124d2c4c508120ed4211499f80de29224ccc5870b16215a4c6c4eb0b1e14d2445c16b02d2222a4c3c4c908cd260e1a28ab692eb0aa415f496d85e20bcc14284da92d736bc1838dbc92cf0ab489542b98dea0ae489549638e7a181438986b91c32144a4abc2df0b9a2f2a4a9c9b70bd1253e0c484de929b3c6c0bc40f981f2161249ec4f105be07b44f3803b154524ee29f8bc2923b047c0928185095d02fe21480be921b0134119822a916f01041fe489b85f22662448c42712c5187e0d3861f17c50c2e2bb899f0615223e08486c1063d221e1978d5890a7161420c825c8ed713fc16f437d805201c4096837d020d1d7610e832b04b91d2e2cd8aa68dd7167403646a187762b5a345cafd1b9d19c6540831e8c570ca41c045a58b861744178454b85420dfa131c26304663db22a4c26b2269151e07b8307096a0fec4ba449f8872127a2a2c58d13a9150e16784750c3114ee1018ccc89c3053c26f42e5843a161216fc40d0b090b566ba890c85a7132c02c83bb08450a5e1448fdc84ff42e42668f152179079603c82e482f30cc41c1410b83061daa05fc38d1eb902d605c8f7520e101260d7894a8003042c0f28b7d009205e45b88265016a2b4c05f800104fe24ec036828316e60a5c89a852513c50a5e13f800100da0a2414b427f83ca2df416a827f16fe2e1c00082d3052e457c5b9857302f22dc4085804904ca280a169c2d303ca2df416ac52507b90b4e085804902f22dc413280b515a602fc375429796f200040bb896684ff07944c3410b83ca2df4085889b170d042e14b8b83009205e45b88265017e02d4569810b04fe164c5bc4297809205e45b88265017e02d4569810b04fe2de4000842f13b1042e085800105aa03020f2c0b515a607941f48b8113062db40678b6902ea0d6c5c141e58092) (ReplayFast.packedGroup 6 0xdec1378d9c805f040401781c51c6a070c2418ae10d4d04060e68101005e07142f387470d62178c71a81c318a6123c180813707563ba4732833f079e242219fc5e70e8e1bd4785881684170f3c3dc4137938a04dc40b41cd9b5600ba09bc5211cb6138c226850c820307140e6802e813f304471a402f8912188c283809f038a00bc4838b670f8900be71a85e70e8e1ac44e2802b0ea21b7c3a686e90e461b14273802f151e071c1c989270a1a395c25e8137087604044fe8d310c3a189419f863b0d321bbc333820b07ee29441bd4623813e188c0e285e70ea21b7c3a386b11c220704341462382520714017c623117e00bc2f3874709ce1ac44e281c70a1a0e4c21d843d0cbd1a0e40188190fc1141e2448829038a179c3a386b10b0e141c45f42c98bce1d4436f87470d6238420d4ce7d1db2361a04fc967038a122451e86831526140c2f287450dfa1d3438e87470d622714680870b038600ac2c48c530592295c04f88e709d60f3c0d487c885931ea416487b08d0728f40e281cd891217945eb8746835314dc21d897903521a0c0e64a3d838a12242f28747150a071424484c9147a23d2542ca93124e23d24b3cdab167607146cd85e50e8e1c8c38788e311ea2a1421984e7122629544b383ab038622d43af81c09677122459d80ad131e070c4384b3b838a17943a387230d621c3c47a8a8509ce244c52a83ab03861d7c59d4c71839e148233ccd010fca19e44034c6d88fe244a608c1c3131d2f5e3588d0117ae27125fbc03d0c212cee68188508727161c2f48745054e112c1c946cb87ca2cea164c433059111fe0e183ab0ebd0b2627586cb079e14dc164847e8a0f42a425c850697af070c04e898e8a0f21c41d585071bcd2d261ef83a308cd2bf61aa8eb695b718046be48cb866635d22e5c8cb0b951f4e19587d294b3131452c439b8c0e0e6a539c4f317ed0b8e1718a728caf110432b4a959ffa00345db86090c0e18042ff8031006638ca041c08317ad27661328d32847f161c11f426380e6098a486c07715b504160b781048ac7158c4ec486f851a2432133c07904cd135643184d488b7116c437475f9bae1d7c43b44e9875a13a42884a8f854e292251ec5eb0e8e1ac438784e71c0e244a50bc5c315f9273e7448b4907ca3a02225c4e711d2112c318476783161d9a490c0f3124228aa484c909097e1f1a4e4c0a118e1248607a808901e5246608d88fd096617440a748fd823612d22b8c571048616d208bc32b002a00346b08d39042a045a454c069096515462de855090b7134c48c48439ea6148a41fc5d71e290dce1b988968e831d0441f858710851d062c4858b115119de4cc867711f904ee3a0813a9047208c40b41c590b6273c0e2490f897e02844d6485b90b6178c00481c5838a232a42dc1c51b3207143cd855d09161fd42f487470d62295c3be41c58aae07147664457883a11b40708986838b2a3c0e28c530386115c244879b10b5115e245845691cb1abc35d8f0e88af071462981c317ea0eac2f18009104617a422b87470b6228f242dc8710fd9208e25f87788f5f224c30b43d5851a42621b9c4bf0f2d04665e181190609071676381c50abe0dcc292882315290dce1978372838b157c1ea852512421e6c44f81c10bd21d4436f87450d763b143a386b110e229740e28a57121e216c4728589072604dc25141c5854e1e2c3d781c516f2128c5e487211e1e10bc03c84d7142d208e694880e9033080c60843d58abe24843f08a95103220cc2c482a7139231b41ea809d0ef612ec0ce8a1d104534a62f487451d8a2f245bc842f06821d4436f86bb0e8e1ac468086851b26128c1b4816716452a563cd87f286e7155c4ea8a950542167c1b983831a47066c03649219d8e157c7648d2310661f841a38203124217a2691c79b0abe1fca683c0db01c20e0267dc3b90a45330e42c84bb10c12fde1da8f1084f3264413c4a19807600fc0b048cf919e05821dfc4ef14320e6467d43b7876e0efa5eac3b91e212ea65e184ae872b01ac1ca427983ee09e412b43bf89de0efc7754b4f891e03c2548cbf716c2330c5488d068f3b348c5d482331a51191e2db8f108af707dc67b857a88af191c22b4373866e0dcc84c8db88367173c0d9464d8a460ed432641b38366147a3cdc79b0f392b467eb80f0952b28ec2ab8a0d93aa0a5c2a549cf8aae254e42a83b9152a3c4427a8a708f3b1574415479b9d9a155c5fa83b507b22d3c2cd85df09de33ec0f88c530086006465585e3077235442478fd70f36251c04c85d7011a2f5450680f105ae074c508858d1c9a00240f98eff03862b444e788b112a61e7277fcbf518a6010c27785df0aae0ee41da848f1aa233ec0f88fd70f36074c77ec32f083626ea1d4c5e90ea21b7c3a386c5067a254c1d490d690e7162c2c3887282730cc409c45a58b4a136a77dc19907013bde07790c501e537d66fa8816965310fc2618b289deb161c3f2468b855e0d2c47988b319de1a2a779c5d90bfe10fc2e94eef810e1a1a16cc0ed05b203d2775c5d91d8239b2772c35306aa01b276fc4c91db211a423383b314e13b6626484411d8229c41dd846e9da3137c0c284b49d9f132c2e680a908d1045e08b806c821f043c0364ecd8abe20a25c3c257170e096a764c55f1005232625d88c8939f063c29789cf058e2002763c55f1bed)) (q (ReplayFast.packedGroup 6 0x5e43d6c5a7082a15fa34ac0ff1db6133434a8b6f06c206640c18c5c8d2b03fc76e8651099a0cc434781790d2a066478d46958a06075407f84cd06620d8c0948adf18ba0e0404580dd024e341c0b1845b0043289c504895f00421a523d0ca8f155d1d760c58b6f06c11d2e00b8c9c8d870cbc1b946559d1214c46e940ff8abe03fa186c32b043a237c3ae84fd00b60adc3d08d6085733edc52640ff8caa0ae407f830d005e1764264832b0d1d03fe32a87db045e179c3a886df061a224c5328ecb085e03fc1b4836b00f209a421ac16b1ed903fe45a87ad11da03fc36142b98fb60c3432a802f107a1d2c18685e70e8e1ac441383772152179c3a28ec50e8e1bd435882b9086a283c44b84d3179110d644c8a5712010ae62f3874706ee1e5c3de87c70f6e38d427284350a1e0ae241ec7db061a224c43f8a6514ee22c40508ca0904f238c4468a570f591f6e186802f081a1f6c21f8ea30b651f6e186802f0caa178c2068d210fa629646a8848f07be0c0441347c9920a23fc5e44775879e122423e474189ca1f221afc21d06bd19564b4830d0bce1d4436f87450d763b1441e88510d0a2f2439089e1120a05d4217826906f701e47b6430d8abe0c321b9c4c5081a28b42dd85b9095e0c1452081850dd50c362f387470e1e1d0452a81c3061a1dd42f387470e1e1d0452a81c30b0e0c3419787230caa050c0ff837b07f6107c4f6837316fa172403389e908ae28ea1b9c5e70e8a3b143a383730fb60cbc2ff86110b7612bc2678619068e23021b9c37321511dd6300832f0caa050c10a841f0c2218e42de8b4d0a5e0c823a0c7750e820c342f387470d8a1ac44518a571c6a070c32a81ff199a207463288068e831dd43bf430d8eea0c3428189690f1221a4854430d8eea179c3a386b110c20c3463287410bce1d1c5d18e148e83140c3a08a571c5d0c362f387470d621d14424896916762e8c41e830d10b12cee281874114ae0c34717484992d22122430c7750bce1d1c387850315e629544b4878c8fa7103417287d30b9a36923fec63907911e2643084bd0f111f6e1bb870a8eeb1f6c19785fd16fa0a842f387470d8a1ac43f88e350386195446f81ff199a1ff452b87748fb71f6c5ac89c68fb7179c3a386c50d62140c2c587d51c6a27145798b3b014231943ed4b3b8fae333483781ff01ee03fc4ab8c56966f0ebc436478f87921e3c46f4a0f81420b042878a0e922f13dc7364119801a0462260c333098113f627e8916963b11046bb4a97976e2a5a111c5fd04450956278825494fb12fc53e416d82da3f821bec16506f909fe711827e951f0f94550448b89162a3a265c4cb0d1d2c3658683e51b052c667a980dd08dd116e2f1896908b505e60ce8178962f003c0fc4b0186ea2ea2570ca710d352a9e21c89ea937b0cc417c89bc92db17342e3896c953b22cc47989911539135621f84c309a902c6265800d016238ca09cc4cb02712a7667782ec8e6b175c39a851e95270d2c7f444d589aa2422547c0a119ca1792542ceb31211214e195821d10a52a067218aa6904f0d647278e650fff0f3c31440f58c1e097a078c0f501e205ec06047ef9d5e28423eec7ef104e1f7429d87fe8fdb1fb43ed87fd0a762072440c8811011196e2d184110cb521b62458ad490d321b42c388688aeb168c2ba4a6b94d64044526420789ee081a02ac1b500a9002e1c8800b14a11ed614e8281083e096a344c43308721ed21c7c689071d29d62ab887d03891b9e26686e68a270f3c2894a6f972e30340004a63953a274475f4a3d83fe255a4e8c1ff01ee255a47fc4cf0b1a20da1afc31f06be0c7c0c18ef8915f23fc1a088ae87cf39ec1f38e7e939f27444e74a0d87c639224e8c9d1167e0fac73d49d187e20f8c5a04235941a274411a49079c96241c1054a0d9cf62cfc1f48e7e93a30fbc1f08b4092cf3a4c1f18e848a673a6474583eb1695144e27285330e32144a493c5290a4e373239ec5ff1e5d145e39e86a3132e1c4c28b48899bee24ba43dc889067a0d0443d491788161612484c4df0961241e1d78e48919b383c75385731d5915d64668a6f14ea15d20d6ca45035a0f945cb8001120e04b46054907982a0f9460b48e9802a0f02473c59b1a422e6c24948d789ea148245fca0d147521762648422903329e423f480396320f8458b47b98f7214a42958e6a8f7337042938dca8f63124c55d8568844b0a0c11247a980820f02377cc5b1c2e355c5b18bf91bd639040d3861d826a18744b046839aca2ed411b8dae8c47188c58e46799ca2329c1658dc68cbf24841c046239bb20f946ee461d803e0074000457594de298a23fc47f1cb5141e7358dcb0a5639e223fcb3707ca3992228cb0b16022c221fac3cf07e90e3e4c783b909920e3c68d803b17c639f402f444d983a1de21fbc8651502423a164c98f0cd2029c05785b6805f00bc3f8409f8f1a028442e402f813e00bc16481c50bce1d1c35887510dbe1b1433c8812813f00bc16481c50bce1d1c35881c1013e0fdc017877e87ef295c40e409f854e071453b809d013e00bc164892d038a25a443642c9805e0a9c16481c5102629dc1fb877f014220721fbc77f054e07142f387470d8a29dc461848913a2235a164c1c5059200bc47c439389ce23a423f8a54867f114448341cd876a0ef400c4137920e12ec48b41018aea) (q (ReplayFast.packedGroup 6 0x168c0b280790f5608242b9842904d61cb2089c5a904b502962eb833300ba029443c8ab50116044c7988ee1104e171c1cd814b00d63c4411688088227044c2788c3b081e1d7400c4113876a1eda052ca3f0012159c31588770c5600240cb81d100ba133419980a502be044408986330dce104403389c08c57017426683330bae00541da84f3134a14847eb86110c021efa0e8c1d10b23159c004456d80ba050a0e8c4cd06661cd4539833310ee074443c808b156907460e88555854227920e8c05d14e607444278a3f099a090c2aa828313a915562eb8591100a2b143ad44dd86661a3a19cc339025d117e0e186df114d04be22f809d211e1abc358903b0db604bc31f445f899a0174199887902be063c518444f80ea3e8a1bac993106901be00e806f11220d8e22780508697117c1e04287a1fa2942110c49109b108161a5889b116608844798c0506960be438241b99432074a0d3c011002a005c30085fd0bfe001c02582050e5a0a1c0338795010e0d647f4856d0f0e0d8c39c8a8d14a6069c3a58f55045e06e41448593052e25043d38fd32062109c7b741b9845e1ce43d585ab0372146c34f8791017f03f405f42878e5a18242ff85c70b7e17f43008011002a005c1fd8f0106ea202c3c883e3082a05642d485a30d0e1eac2aa86970a6218a430983831dce1e9a102c5ff12aa07d434b806b050e1eac26e82048c43177417d862b1e75158e278885303d9156654490c30ac5132e37a86b1174612fc507426f867a1564567892512d23b2c532863500f205ac1378d5888830ca410e82a1170e0ad43fe44378f6627da1fbc6df0d721b341fb440f83a2073c00c4373856e0c9a1b3c33515ca0c9a169cd510f3a1f7a103c9770b5507c65a28e8507d63a4a0f3cddd08ea322a0d1cfd702833d4c29040b184ca2a1a054c1a313b2079a04dc9b9016202a42ef809a81530084017409b816217640a085ff087e275c310802f0136081c736409b828202c44eb802f087e18842e784370152026a0a0c1410b9a138c76780a909062b5c1d581f11196070c71f85ea83e3120c05881f10b16290a0f8c48318de244c3f241418a0605040f882070c4217647368198840f0ecc62641f18c42012c0ac85a30b5207c42088c4c83e3019c61f8eef00ba07541b34141888217442e480b10bb200d420782d31d8217640cc824703e2168c0a040b18162176419684ca8163066427b859b1a42124c520840b01622ec410385d90c420dca058c4f70bfa13fc19980b11dd5081e2e1820693731e6c0cc49b5966a2ce424c8afa92eb071485448e792ea0f8c1f88b048fdb1584473435f865613c45b6821d187613f46b082b705120d7a0e6c1cd0fd914f629e83dc87a30f440da499396d632ca4c2cb251c1e0f9470549759a7a0fac581494d9a82351c1f28b088e631cc450848e9801a23a248bcb9108d52406760846a91ff2f4c56c83e517a123b6217842d1ccd238e5868d80916b1e6c76548a38afa1682319c63321c2096a404c5a913c909ae0d3826b1f690fd640883f510112266537899307c2291244bc99105d60c7a3f6c7ed0a41222e794897490ef213c00c81d10c99218e27a8c7090c312fc4e4485980be003401d864c90a313142068bf2909310fc2ff85d91372308241ec9ef1dd23c42413c4cd13091fb602285b68fbb174454247db89be12ba382ca9d0bbe33e21bec705102d0206040837c8ec3180c4118f31102e20ac40082a90ec11ef60e487e48b4b17742ea85a505d91c6612d825f03622a4a1a8c33106a23bea289c1c90a250e262ad89ed0e320e22289c55b0a251ede20588768f5b12142ce476188661d82315c2af069638ec31546958662067434a43c9855e0f222cec4330e0d0b7e3288a4105be2f2c0c286aa813702ec04d410f94822f2c2ce810e8e2b35a4471455f869207021b9c5fd122d02c602b80b0815f016c05783bb00890666010802f01fe13340cc805d06e62e1401e851c86e703fc0cc8333099a008401785fd0a06157c1b98ea90c210dce02e8333099a168c2d484ff143e0dcc5ad81d9015638ca0ccc021005e178c28181990aae239c2e5419981fe008438a81991d523cc238ac55f033200841ac85e30602224c72941998a06178c07f8021005e17f42d185690f6234845f284110332176450b8c4c8333168c010802f0a06178c2b484f71482157c2f3874703321c5442c83af13691d7610d8dd6898f085c4f2445b81ce038443c4349899a17f4196890b098d06664b48cc28043157c010415b86622b7c62e80a50ad904e67ca8380804303fc0ce815b004203fc1988b7d1dba019c056813908322b5a0adc02118ca03fc19884cd004202b40ad8d3f0272218c20e846c804303fc0ce80ff004201742668c5d05422d341a489e4804300840ce80fe804303fc19881990d2a140c025845b00421d74607402183aa0d8c09485e3145e123c504888b00411d7636280ff03821f743f684bb0e2a1f7a34ac0ab1c41131e20684c685232ba4036419981fe06640ce8639099a0cc434785bd14c204344a6419981fe3b6c0cc875d02f20a7c17a80ff1db606643ae8edd129a06145e584d8833303fc76d83310d2a1edc5b7836103320a443d6838685231edc07f8edb16de0d840c18331099a34fc0cc81630d1e0d8c094850301ba0a4422d81d500411ede07f8edb0d2a) (ReplayFast.packedGroup 6 0x4cc0a98155138104ce0208dbf0166037c58a812907e237244ee85650eb2334a094c0b30046123a06dc2a711ca2712059cdc5004635440378dc71b8a11cc3e783dd1b8101068618dc10082371405984731b8d02ce020806f89be0d6c0c48ef68083008c2478411008201bc2b385f70b8604da037c0c9190e430c0998dc08083430c6e084111b860e4420e8bb50836008c06f8b1501b601045198a3502be371c30880b3025205140378ce082bf008c3d4839d082204de26c84df030a0c12099c47b1b8d036e01188e90112321c8618dc1146628d423b8dc5091e037c58a80db011a14642fb40db8bda0fac6e440d788220c1203ac41d1769008e01180751b82430c5198a35130e170c2e88034818b22140cc866c80eb008c58e8dc500ea04cc6df40758046371406b80c500e9035e06b80231ea603ca06bc0231b8a035c03ac3e91629008e2318dbf01be2c5401180c901b6321c68b816700ea0fc44ee8dc90f6614f46e18dcb0b5210a46da82691ed504ce1ec83e11b8104be8618dc0822b059c089c0d3190d043e1f783f307d236fc6e481b71b81021e65c8db0810b00bc4174067810e044c097808502660ab4087808700ce045447a82030392340c52486b50aae0f6c393823d07aa2452089c82d025e04cc042806715061b1c78e811320fd04be087880d00ce04cc043837d105a04bc74e8ca3105504ce043882300ce08bc0e08800810f17f404282c300ce08bc41184b9010e0cb42af8133026e06644e082d48267208c043832d0a01021e1be8085100210341a380870b1a20dc2c184cf03fe18648668ccc810b02143f84115821e23e2042c37d022a02143954115822a1e6c4174115904600244118067045e157c08a882300ce08bc2af810f02be236447d81330552072481e8a490cca03dc51e893482bf25a40334115821e019c47a88d3125e23c419f83a8810b04542ab80848267043c46c833d11f502164118067045e157c248810f025220bc400880d067a179c5678197116a1d1c3a884cf085e05ac2c686c50dbe20dc86b882d051e080c3488a211ae2021408341158aae17542b2856702261d84414410f86fa208c1988067045e043c099873d03aa044c17c8a1a8227019c1178e30821f044c010810f10460df4033822f0abe178c2ff833106da234c44f815f0b1a2c1c0e2892d0a7640ec3a288890bd5043e1be88231db63b74087882306fa044c25c81150bfe20fc033822f0abe200441581cf0b1e019c30185e70e8e1c8c37981cf80ce180c3e8892c82bf208c1be8067045e157c46983470c2e021c3b4892d0d8a14ea08acedd022a0712099c82306fa17fc25c883e822712e4411837d0bfe20fc089892f10460df42ff8dce822712e4411833106fa17fc4e08067045e157c46c81c91db63b7408985571c320b7c49a41159db60b7a089c37d10463b7476d810f0972208c198837d0bfe270439e8067045e157c46c8935040604542d5898b02250456411837d00ce08bc2af88d9126a080c769811383aa2852033c37d022a208c03381130fbe0be402e833106a2235438c837e822b044c36187de80cf1f7c08980670d860452033c11310461f7c0e8806705aa008409b41158fbe019c08981330042229449a811511b20d1c0e7855702be03dc83786cd0ede151430b4115904604540af41cf8c06208c3ef81cf00ce044c01088a5199a07fc2aa41cf89ce1b1c36487110e4e31b452a415f80ce229425c88230fbe01740898331156a057c04e81cf05ea0a6c4f28a1f03fe08540e188d911163332099c11310461f7c0e88067125e227c0e28132839f044c41184b91dba12c2099c0670226208c3ef81d1125e067443c809d19a1019e03381130baa208c198813280cf044c41184b90f8601740e780670a960bec0d38c58839f0a847dd40fb82be07fc07d4113822620bc08987df03ba208c02e81cf0c06097410487150bce1d1c3878723072623e420689e71a420eac4fa88f684bb07740e7860110460ccc25c825d03862fdc50f425d8c06271a104c80102261f7c41181cf0666179c567833d0e8e1d440c786c50dbe2ad4135836883bb208c05281cf11ea24bc0ee825d0412234a135c28d01ee0c3c4f2425d9046029409b8333022a297c55a8337031e13b2104c823014a37dc15485eb139a337c22f875083bb208c052892f11ea04dc017889f06920ce446941cf905e208c0e780a5101d073e3cd8823039e02940cc8136839f07143cd8823014a06644118349113e1f2446987690d8a298a0cbc79b14c904be154833d0972180c2c784eb0c2e0c2c3b486c52256219421885468227175441184b9022604cc3a7851d0bfe04bc46488c0825f208c25c874f0bfe1c5419e812e8267208c39e8cc280b301641de84228227208c19987de810f0d1c30b87690d8a33344e8906e8053171c61d80290a3e3c4420e804b0822019c7778fc3093500a630385fd0c02029411781132166021c0e782430a36092c7f48ccf08463e7c1fd8fd710161e4434e87870da21eac2168029067604ca043c6010bfa044c85986090b8e14847a9841d04be104404341138b8e1824089825d083a1482089c6090226146c2ff80a5045e42e40cb84151fae3b9c03387910d3a1ce43ca87a7052e08241c6889103ba1cb437885730571065e052822f217210547eb80670d3a1ce43c386d50f2a))))) (q (q (q (ReplayFast.packedGroup 6 0xbc1808ca51afe1d5c457415f807205542ff84c5026627043088bf102be0d34180802f194a286a02fc5ff098a24a402f85bd0632184202fc4c5026600e40aa85ff00da05a449481c10302168c2d485690baa270418a828b032607e4564800f087e017c1fe84228327131449485ff13820c542d1813303260bf4178419385ba137c71881919b1a35fc3098d88830304cc01c8191098a01b40b481811dca064c17784df0b660bf443a8d510b9638c46d4419383de15ea0c8c63916f5060601c8b5f098a04cc2ff8169125206042e585d5138217d42fb831501d2378c26f893901c238c40c981911ad6359c23d8c748323064463f83eb15d906461658b81183e06446b941939b2e364423d8c7c83033aa42ff8e311bc6137c49c8da31b5a11ec64141698b861f6a0afc6110b7a0c7a0aac40d12ae160c08d86ea829f046c6a288fc80df18342de8ef88073053c19483170c1a00e4206815f00d20554099806f0bfe10341d384090a72104426284670d36168c06f848d0bfe15a40b4824715c101be0a78329062e183401c840d02be01a41d38155026610242ff818100d6089c4bf800f0bfe14e41e0804b00de15a4158816880df17b42f7806e830300e4206817b89be01a20b4c02f06023294471414f8bfe131401c840d0266057c30885bd1902087c034814f00d9057e255806882ab04cc01c840d081201a41d38137043e06f400785ff00da19f40a78a370c1a25fc0aa85db0bbe02120aac137043e06f408485ab029e0ca41514137844e344c6124039826613142ff813715b618444f9831706260c6c25983050b8610fc222803908462f0445b83c1001e00dc0aa4039898a04cc09b8adb0bfe184418d84b3060a111c21f8313062e27cc801803900be003c5e0815582aa168c14186ab044e06241bc8c2a82ab0c142e684c50966290442582e0826f16ec26284af11fa137a099c137098a0cac48c84df0265051617484da826f04cc19584c50bfe12ac308832b0b7a053c508915f1df104ce3e98069098a17fc195890b095d04be2568ec28257104443e41138ea643ba087c0a10f8903ee266833300ba03ec6eb40ef809600340198a2b01dd015e02b825a820f105c17240fd9dca0f22065c0291df902fe66c8d631ada35ec8848c78816721fc15e4015802a013658d8506808333c47294023809a0f641d183dd008236fc00a8b1500460fc41f78dc91b8a2b5c0594041a186013200ac0151a2e03947a980151a2e064c6e28dbf017e3f5c6b281330046308c03e80cb1b860e3401680fd008218b207ec0cb1b860e340118c2308a600b407e81c7076103f637280418c5e010205fcdc51b7e0fb46e4404d802a345c026817b1b8202fc6e2847309be371a05fc0151a2e033c0264075863a3fa2026cc871b82005468b847b06b6371a00ac04d02d6008c611801509a22ed200ac075009a00546e0811313b9005607e80cb146628d41ec83a30022005420f8611029202fa07ec0cb1b8601d46df838d009a008c6118ce1093208a433a80fd112102fe48e851d00bd02ce2b2848e80eb063c01180751ea603aa03acf53162a02cc67080750196370c026842702d6113c0c0826c81672c540118c230196370c0268499108d01d60118c23026a01d2026c1070196370c02684251b8210a46e58dc5218636fc1f680b2809b01346e581071b8a043c58a80bf1ea636fa05fc04d1b96041c6e283e107da3704059c53d1b91013605f8dbf020e3714026812b162901360978bb50046308c09a8071017e36fc0598dbd04ea16340b48fb120463f5c0268210825f02fc20e8dbe817f041c6e280b31b7a05a413a83ef162a008c6118f73176a01c46fe8fb08167041c6e280b31b7e02fc1f78b14817f371c05f85931b9502fe0598dc70316457c35680cb1b8636bc2b98dbf1b6a3f5c6b2893f017e1a7a059c0b3020e3714095c3e9025d04563a182670d49041e6e380cb1b86041c6e084250046308c0958dbf13ba0f8c08a8dc90b52168c6da8dcb00f209a47d89023153e04ce7b98bb48257371c0658dc3020e37041c884250046308c20d841d176a04d454f86450dc2100c095811509a104ae0658a33146a2c541f58dc90b52168c308815513b6010c28d824903ad041e011810682533b4426c410787b20f7426c84c5147238ac24740cb8f66032c68b841102522772065c411019603943d989dc819704cc09b8dc701962be467040cb8196345c09b8dc70046308c09a8dc5028a0624083865d0255041e33f81068197057c3d98dc11b8a032c23b8c868327032c64341379b8a11cc09b415f9b8a2c5420883ef1b7d013602686831aca08e46da8277045e28cc51a85a91b92057c7a98b1507d637047748c5315e5057e2668611065a10440df4155962a35944208db4825310540948bb50c961a040c98ce10f662be46e081131b8d04ae0118c23025601fc6e2895b02a904a60118c23082a2a7c5da410780da008c611866f058a041c6da90ef04f625aa083c023184601fc0b2866f020e1244036815f1b9604a46de8281032e25646e0419782ca10b40f2415f84fa0a246da81291b7905562088dbe828b063c011848301dd04de3d98dc0825301e452d411388e611ec0898dc481673d4c58a40418b52168c6da8dcb04d24012011c1290166037c0208023133a0f644ee4133882a2ed2094c129146a) (ReplayFast.packedGroup 6 0xbc27883cd03860d7c400907f0d5e40ec06b858511260d0a06bc02f079a070c43e835f100241fc35c87510d6e1be4278813707560ee42068ee9102e0d644498141014a035c67885e68283121c4874137854a21fc195821d05ca15c420c825a8267032c2ab8567026620bc01781ed0386179c3a386b105760d7c43f41338ace155c28c851b026602943bc4133905e19a409a40cb819604cc08bc567105d032e19789d5109e04dc0148a7310ee032c4dd814f10fa0a841978117083e391a09bc9d50b3e01b44ea8141169a2fd442782a1065e0d3c3f4841d04b504ce1508133026d05060cd8df2826f0a8409b81450282053e4ea82890b4217f477e887c828b04dc2c88778828305e43bc4137826e155c197802916fa04d209bc95300523bf453a813580ce122c40b413397ea15843e681c51ea6056477e40739a42166c27b8436805b072427385890552080c83f8c770c9e1ad4357802d07b61c9c81d84fb047a15dc2bc863f00e604c413a842902de4022096c0a1102d04763cd85e682372c9c2f98b2c822b352c6a183e51615040e102802081c33f5c42140d790da1f0205fc0a10d6501be2b885aa80a7217c28f4049855e1fba022c0131a25010e1278029137500961ef8ee9004900e67278e4b07d22cba012c3a50a4100761038aba800b1ee45b8400182660c0c26285ff092200142af81d5068a175c4dd822313e600e40348b77115212bc022898302360c6c18c83150b86010c28d8b0100920efc77481a11ea61074036819f04c200042d3801d15620134012806f017e014c6ef8d191b6e376c2138114817f2f7465d8c9519362e3c0bb826280df38a46218b4117b6380430e8d3680a70b2c3f8404d890617d46a84025809a123c012805300de39146628e951ab62a2c5b2406f885611ec5568cb5022a327a029cdef08f6323a012c053105614ac5dc8d1d1b66309c6dd8135004a2582029c05300de14ac415406f88f63222029c05307d611ec577405382ee10ac29583eb08f62e242a48af0809b17d41808102803b24e439288751aa20b4c377879b03e223ec1b28b2b07d638da000c001156222e439280d51aa2231c026879b003a233449a404d9d72184c749401d8f3624cc293852b1bd90006060801d0002013462a8c4f18be31847418c2c809b01346318aeb07d63142026c42f009a05d423d899f15cd01363098c02803b0134029801d00de11ec6478c851d063232037c6131b9900765dd8b1f1bd232446f0801d00fa002a029c06f00a6035c03e80bf1d1e2f845a58e8b003a002a05fc07d02a202fc3318d53050e353206bcaf707d632fa05fc2cb04762fbc1f58adc80a7300474c8cc900a6357a037c06f085e184c68f8c931c062efc05f839103c101be217806f0c2602fc74183eb168502fe69b8b41195a2f6c0b3899e80df2dd40378bed197a3a240298d4a80df14c4037889d03d501be21786130cb233041598e8c809b013403780d701c202fc5fe8cc51d2a014c6ad40e19d0e352465d805317d5035e6ae8cc71d2e014c5ff40bf9d060fac5ae406f99322f147028d2500a70b2c11d404d9bde37946f88db31d06377a01cc005026617fc262855f03aa26ec01c80450a36175c4f9804321ee04a42548052807313142ff80050266157c0ea89bb0bae27cc1118f55140601342b3808509be0e5401c404d809a014e79b8366809b06c409b4045a032108a002c0050446131400285d713e60114026811d0c9a159c042404d898a00142eb89f3008a00bc6718c530bfe22a405f8301126601bc02380d70b9a1704279805315920f7c011804d0a3220e42c789de81af314c26285d713e600bc05f89330cd214841d587f910721e0440f84eb054e12fc3d6406f800a02fc164806e817f159c05b85230b9a035a037c4c5115200142eb89f3008a00bc6298301126602fc1ee806f000a13142eb89f3008a0c040a08c53098a26941ef85d713e600bc49981330bfe17342e080531592008c02685a91aa2123c46887e6817f001462984c50bae27cc01780bf1265014e4c08052817f04cc0028ce32006314c1ee806f879e2cca022c045055e1314002806f0a423b942e685c105ee02f426f8dfa80df0abc26285ff000a26ec20883b5077a01bc182831b023a349c00c406f898a17fc00289bb08220ed41de806f0b862bf426f406f97ce12cc25780190636284a022c4c5000a17fc6718c5302662644022806f0236047405f84af0b6617345ca852100da10747a981ef039902fe26281ab02510206380876d131901be26284b31206062c02fc35300d901164c885d711de01a450183a712060d4c0a240399dca240a002c005007205540bd805e800b00e40aa85ff00be13140348409140601bc0c58903074e01ac19385c50ce60ad42e7813303820dcc4f9875302fe0624248841508221ecc002804501c238c405f814f02be337463e80811b1d02fe66c80bf025a2eaa0a7c36502be053c4d9888c82bf2ebc5c584771765053e1b28c730466269c41d40e19c62332c6848d1118d234346858b9f0466187a022c0e901c20112002c14f15e6336c6bf8d6f1af200145d6414f910638c45b9874880bf00e4262805f00d6046c0a7867d0965017e01c815502661314036805f02be0ca4306859f0bfe24a418c831502d207cc2ef828b0b523a6a0b4c59f02d21f2c2ed803482d3)) (q (ReplayFast.packedGroup 6 0x335418082c3017a38240c782f50a5e343c0668a91110a04744fe87471362220205dc003014a159c0658143017607b4290873b0b9a13cc3078d1b0b520964116806b1dda24244fc811f03d2003461b40bb8b521464001865b21a6068c30783bd076a0eac2b382c91aa2050c2b08aa900ce029401485570196175c12c8019045a3fa420883f500d63bb46c284df0db20c040fd8d550586393469d8885013a339c44040038ac2107429089ef059210740b28151083e105402d85210b6e17347b980290ace175c2d485a312a209340a18d510252261405d81970402000c75680770006367c001896f1d4d059601485d703da108412a861082a3032c1ac8f730ace15840178895004a107411a81438592123a082cf730285036614188a2819b03342978ab1096d02e64828bc9085e0d0415386df0d7218dc1b4836b1a023c3c03c816b1599025e153881714fa1f1a049c82b124e1952032c1c90209018677885b10c81011e219887f105a2da4415401f854616aa003d0a70239000e1e1804714da024c0d5800702a2000a003c26514cd000e53685a90786011c04981ab07ca0fa40038cb7012e07f40018d410786011c04981ab07d20f9403082971d4a14c40038cb710320364625801f0cce019431d82811f8229a44c2400382ce3dac1e780031f09025e1f480b880c30f941f48007196e0f0c0238093035629b411a8271012e0182049c04707860594049823482cb0f941f48a6d0786004c19b81b71d4a10b413a8151000e018465b415180ee299a049c0470026255416b881880cb0f0c02383e508f63a8435682f503fa25340b38b82800f0f0c00383e50112312c02383c30122073c009800d120206ac05c8093046a0544032817102ca3a846a086ad052e27a40fe8ea500ce26142988a690d26413c36b86a90b320a642b7894482a3061c00f83e502a23a941398f6a82a3007c0dd890d03f9024e1f2808918960f0c02381ab017205bc04940b987ca29b404bc42d1495024e138801f1ed5001e04a809307ca2a845368007008e004c20282dd103101860238a6d07ca08d40b786ed0a82025c0e7816d059637640238a6d07ca08d40b786ed0a82025c0e78fb11f7e01ec009847b01723a841618be503ea2614035830700c1025e0b78aa1000e01ec00980990122025c65b80b902a20b0c2028dd882df05bc0b98cfd012232da0e7ccff19fa0f9457f41cd9cbe1b2c73441858bae19aa093cb290d3504862ea85670bee22fc51785c30b8202dc7888345000213142088bf28237123401c41058b16258a051c1c90a2d01fe08d8b2a80e308ac43782371af101467a98e5f00a239dc24a8e6907c20732028c04b002201c47b98f5300960034008803300fe014472f8a7f07c239cc0728157099a3cc40c281270956108a03fcc3d1cbe31ac0728e7307b20f84734405180960044028807187b239a2028c04b1ea6397c00d800d1ee62f641c581cf1a6a01c40288cf5030a048456584911cde10941b1840080a33dcc5ec804b001e3d4c72f8033187a073c69a807107163f5c6c5801b00fe028c73980d3195208ec02882c30c8a04144bc8e5312aa008a051c4530145073e07283e11ce5073673980d308f632a20dfce770a56399a0decbf30b9a16120dcc2a913d61c1c76a86af0a1e41fa07dc09d01f506de29f8cf6835305940b58cf2809f0f1c027419b937225a20bfcebb04ad05f687f825e81e3006415b821881df387c72583651a5d030e4d089a30c2100de23780371ce900e617f803881032a5402540398bf6159c41485f90bf606a40cd85bf1e7600e42b380810aae1fc41538b590fbe0afc2c587ba81030cbc2a58a3b0f8611040be87b506c100e62fc81a90b8600e44168389130e205a01cc5f90b7e3cec2fd8f530ace05fc07880ef034a11940db8cb11dd206a42ab85c10baa27cc4e081b90b52168c1c28a050186137c26a866d082215fc44f80390cf2077c040834711b506e61b88920836f3cec3f882a7035213941d5819b0bf6155c15e86b50e26145448985f90b8216fc2fd85a3036e2af43de41b7865e106c4e041b18662384a0d5c62310060fbc1f48dd4835332c441541a1825a1f1a0cdc5f9013a170c33d819b102d03be79d80ee8337028479d877901df0cc40ce8e1301de197a0cbcaf516c211ec5ab41938ad2166c3d8413f834e04fa0c5d08f1001062683f8800830329cc3a5417f80263b7c474417b8b16144a0bcc2fb093505de2c3897482d31034094865082bf13c45ea411591ce04520acc68d0abd015e199805680b3133402c40879276021a0a7c39d0695052e2e0814e80872edc3048607029606e486c804303b105560748b18829f16e44b64145840a1a2a08cc587072500762ac81330196007418083dd023205140aa8067102e20041ee887f0fe20d640ac84e30b5a02dc7888caf03860eac35e907f029e1adc241832282b310cc3d689eb07561abc5a9852282ab032c099801d060212340d4414f971a0b3a08cc0cb0266053c0a280e109b2213c4e7841109be29cc08c8876829f26040c583570b55051606580d7901a0d043f8401d909e07e406b882f0bee17142e080b71e22007441e806f0082224c0a0cc39026f090c08485aa80df0d64195888f00dd0106020882a803b070c1af880106b2224c00e907f0b1a1abc7748ec50082228448288f681af) (q (ReplayFast.packedGroup 6 0xbc27886691eaa0f7c28d81c30aae178c004893d1fae17840528c1b15ae120c21885e50e8e1ac438180ab21f221741fd80b71a021e5a05bc821097a128407b82c1035a04c407388fe8157168c55d40a5807a0d147aa84f10bfa27fc50390f708c215d455d4099805600bc04185610bc600241dc838f1ec221745d382c90bc22122041c03d005621542f1802f001233ec1a2815f010617342e385c1140e0e3a041cbd5005500be01585e3005e000c0af402b8332026447a889f091217a43a287511d8a1aec52e887100560a9c36f84a316f20d04456899b01721c84787842f04d205ac29681e300f23fdc041850c813300844144097812e157441740978aae0f340e189330f3621c43fa40959e6e060c2584081810205e2049d07f0552023a048c03d1e61023e3a886df0e8e1b1475890d70a9a35c2045c03d0a39021e36b8658810b01e421a40719256066c435403d811e021c241808b0c1a01c401e8f73011e097c042808780e23f5c038803d0c16175c3068f730096097c019809301d2038c0438a27131202445044093807a183412f80710c16175c53d8a1b018625f407289fb012305846ff408780e203a4043408f9fae01c2044c26515a5021e06e89aa80e338e40388ac112bd01c604380710c1616ec3d98128810f021c5608090810f01c430585bb005101c630585d70baa17642dd808701122b0404780910756104420e84af1aa22abc55c898908560fac1c880710cda22140cd811d15361d1c322870f0dc2244c20140918f420fbc1f48a98811f2b04044860b0bae17642dd90c307b20e842578e39154219b41d788b0811738e451340898baa17645608d511585021e2ea85d9158235444af40858bb21a9c6fc403d8b4e02142eb85d5007a15a42e589651ea6012c552801107be2acc1f08e0d158d00f62d480850bae16e42ea8c090f6615fc24a8965038a00f40ea8ca5128502162ec85d50112430c2d48087091e0212044c5d50bb216a40448ab307d2123c56340898b52175c2ea85cb0b4e3022043c3f307de2a92042caa107e22b1a038c5d70baa0312037c0df01ca3dcc44140698e1618143b480b880b30aa42254053899a0ccc02e84dd00a200f450f817d119e02ac1074051853a131a026c32d06420c7c0868290809312fc05f404781960d7c017404181d20142012c22b00e208c45e3401f9c62062200ec7250082159c0128379003a156426f806b117a007a020c2ff004a048426c4025808200e402380cf13c6159c49c8d05003a0bfc2fb85c1016e0d1478885bf14e6373c0d28025053e09fc0e181210ab20f7c5af84830046220c65081bf012e1e62023c0410ace341400e82ff0bee170405b83451e2216fc6e781a5004a038414f8d2301d501062b3872b004a00742b3855907ae0f740708b5f0ea61cfc06b80930a650096012801d0ace16ac39585590366010402381c10d8222f4034888f064e183c0248483091a019c42c8001084619c41d58345016e138c3f88817054e1672024c6cf0bea0d142e18a46808f159c00e85ab0e561564020812b05250106084857d10cd009600e85670e56156401282ff1a0a00e42fb80670906170478883ab0822219c0234025803a159c39583dd00821044433802480830d642918fd71126273a012c01d0ace16ac45e872b06b2009409f89bb066a270c1ee80870bae0164024834503a6191c1d5804100a62e942e1804d00ce159c3958047808e205a029c0c106b20f442f8889306e901061ac88930081012603385670e561b3c05b85230906138c1d5881710fe1672012c567099a106c4a9841f0a4621f42b385ab003a22f40cf8345023e260c1ee8049105500760128725003900962eb851d00a613c4012405380063c44083802480930f3c5228778805f032c0424029882204a2012c0030196009428f8f11005201241df85db0bbe430c01781c30a9e16343fc8b211029012601280030a3e01240c0832b0006014c28f81371ac10126065804900060094029851f03020adc037404980060094788851f0c02175c1578089009221541ce839f12460f1416d8009091e2674568404986aa0abc00180530a3e180406585d7081e023c19281110132024404588bb0091023e00181370a3d02261578003004a050428f402980060cac427802903f20abc44b40298006014c788832b109e00a44aa8be5063e35841cc85508053000c28f8fd71e22180442785d7055e177c4a383b71296023404c8095058e3f0c7158b4e804b13bc19585cf111e000c2eb851d0b5615c420d85228007045c00181c3026604743a386b1031204cc08b811d0e8e1ac405280290006070c2b380cb065600041578fd7004a02240c2848e81130b0404e82af11c20b647268cd680933f5c0cf80ea8007000c2b185670196021405280030656022429085c10ac2218c13c80011dca0122044c0030656158c05280290ace032c2eb8519076a0ee41de8f53056e009405d8b95011e30640448321010a22ec0a180f28177032c0528003077a0ed415b80251ea600042b380bb19de050c07640bb81960294001832b077a0ed415b80251ea6159c192832101e2085464b81431c9900961958eed0a5e067c39883550641000e05d88d7075613d400980030592019c05285670ac2155c06585a90b4600947a9841104b22e540a18d511322084c03683f51056) (ReplayFast.packedGroup 6 0x3b5c6c48e5d0a1e1f12004c033006200740ea85dd0586155c2b285a30b520ffc17e85f901a603940a5804500d60a1426f800900a6011c61782ed070a264420980250fae0cf4129404781a6052c142800900d603940198031001a075419b8281004a01440ab80f7008d014e6c18c7b08f63622028c11f00de1dc2022c2fd0bba17e4069814b01ca120c4a480670062003400781d503ee19241798a011fde0abc05c8581004a01441ae89bd132a047c3ee806f10421a243c2878d008a1e2a028c0330062060c085806f15e61e0c09d89be809b34bc2f98d46808f2004718903c808b12ec36940438496076401f8074805f3f5c0824003800620ba010c93905c628ac0c38045161d007e21f8820801318041578046800f010c05b4003800604743a386b10012007c010801f000604743a386b1000e02740c54007800e000c00f811d0e8e1ac44c781c3031100863bc812d0315007e0048003023a1d1c37a8779003e218440b401f800e000c08e87450dfa13e4000882b0eea2082003c0071051002600385e3001220a2005c69b1041001e0cc811d0e8e1bd4003800b0002023a005c0071186007a003c199023a1d1c39186b10e1e1e6c00f822f0042001c30184e9138e070c0e5800b09ce244c1d5875f005e013434d8127013a0fec15e82ab020101360338006805f002c0cc811d0e8e001c3cd870f12260eac01086b1211e027434d80668017066408e874700161b14358801f005e01c40cc811d0e8e1ac4400908f013a1e6c387800b000e180c01089cb009a177c498402f818a201a003c0070016066408e87470d62017c0cc811d0e8e002c358802f20fe201a017c09d005e002c00f81c311961dfa017c199023a1d1c37a8c67102e066408e8021001605dc3a8801f10020fdc443800b102500860cc811d0e8e1ac43a28821004241fc0178aa70a0a189a017c199023a1d1c35880210d8a007c062800b0c0600bc1bb8199023a1d1c387879b0a220eac4db402f904212f4273877e8043008400f81990f3604743a3800b005e1e8c40380078b0e001c0cc402f89920ccc02e802f0cae38cc68d80130756434c0e185ae805f017419984c90e1e02742a981c321a6005c68d83ab1226201a010c199023a1d1c37a8821166e002c391870f0f36007c462858702321e7c4ba400b803e0664281800b16b604743a381c30aa60274010802f0d620622017c32b055e000410e891f0cc1008602884c08017066408e874d0dd21d1c3cd801f0bc6002c010802f0a06132438186b10586014c10b821b00da3b7c05e805b07f610342058411104211345388c4517c6128424e80af01ee3284074806e80b7140c029821b1dbe120c10b806d02c608bc690856907ba016c1d583b3077610742d783f900322a0403d8bcd016a2e4a02dc4c90846016c7b98ec108ae0732029c4c909fa0964249819307be016c7b98415083a03e40e6844308ad00be00f84c90bfa020c2d382450b06160420885cd16fe2b5a005c199003e002c02980fd005d01661998082805f066408e87470dea007c04785fd098a10340178059001a06f412280828017066408e87450f36007c2f18a1f11be1a9c033809313a6026c2488a59081a00bc02c83df091e003400d83cb1b523aac75a8851038e14140058431055618c204dc199023a1d1c37a808e8127066408e87470dea140c2f185691a421034047c821166e205a038c81d09961dfa02fd08f100d01662628bc302d100be10d876a8043129c00fc19b00b200bc010811d0e8e1ac400f87bd20fe154c4268c650122027a00fc02f0206007a02cc19b00b200bc010811d0e8e161c3a28ec50e46017c19482af126e02440a287e280bf00bc00fc021023a1d1c3588503003d01660178021023a1d1c35885030002007a027c4af1041013621f869b0cae1a841d58cab01ae1442017c02f009a013c35881990f3604743a2805f00e2066c02c808f0b0e024c426408f80e2013c033870a80b301344cc884510ae205c02c870a80e3066c04d805f009a140c0478801139601c2047c04d0a06161c439867704de213202fc04d1002140c2b58199023a013c35882a920fe023c209404f8e8e04740cc402f8a06013407f802f02390136026805f0ad600040cd80ff023a1d1437e8ec50e8e1c0c3cd878910423d6c30c861504ea122421c847d1e7e013c75e405f809a000407f811d0e8e140c0cd878910d21c2a026c04d065a0664033811d055e157c24f8820809b02b40cc8159055e1364475805f009901d612d807502ad010e2b6860706620674021819d0c0e17fc300833101da0e0a021c25100860572076c05d02b5038604b81d881bf287441040d789c63bca066ce5d1cb2126467540cb904217fc05b40c5a0fe423c0e180fa807b00f40bf40c3807a2afa02ac03d00a9030601e8a06817f00f454b4035807a00d205dc03d12a102e601e8c40816f00f477040ab807a1d52046c03d0119029601e8f44813300f424b4097807a06d2041c03d0c21011e01e85d2805f1d1c358801e805713144104003805600bc00181c50bc6002409a8778800700ac01786a70bc613c404180cb0006011c78887ed06020d6404b8ee91ca61ffc73440838056020c04c81ed0bc600bc00481c30d4e155c2f287470d62340409a8796813300ac32d8083805621f42088866805f00ac04c80830ac2)))) (q (q (ReplayFast.packedGroup 6 0x10e488877e8037013c06780c9000202f407485030b5200e405a80428033013c28180010e9602d47eb80390ca60f7c00380cf019202f407485a909360754070803b0032006c021c7091322015c68a8011008602a200dc0010a0607543a5804f016a3f5c24d80e90072194c1ef85a901c200ec00c801b012e001c067804b129e03242d18023002e07a40d48817075e39845988e1d11da2432021c0ef01da0ebc1054019816a0abc5c28054802f00ec0ea8001016a0ccc02b8a0b043a010c5cc400780021d2c05a8fd701d216a424d8b5b03aa005c0758019012e038402c82ed13d2015c003405983ee264402b80d880330004142897b1401005e000814b016a03040378a008003023400b8001009e24e406780c901a6037c04f80d7165e33a461888471a55005e0278221000224e406780c901a601ec1ee8157082a107403640138b16028a000c07b011a1334000849b01060164048809f003a000424d804f015607e45af800f0026005c05c801907be053c06b806a8157027c00e81d5000202ac2d480d707ba2cbc72983eb1c9502ae011809f0936023406b8e1b1afe09945698bcf0156054c075408d809e00e400e8df500ce013c241881710520ebc351845d0b0e1bec36f86b9135a312405989c5054a070c30d80ad0f1e1fda035c06b165d013e00080f100660f7453c808d0b86106c2088129009e134c59c83e91ccd03c6019808d0b8600041ee847f083610440948e7109a6013a076ce491c3a0d94696403f9cce39ac3098e4a80130cac300803f0e962d6c55b80f1028e020a003c00711b9000e004800281d31cac001407f80fe000a039c07300050396003873e81c7169400140dd800e1eba06cc0071dd9035e003889281a3001c20940cd9236000a062c2fd0005030e2fa8002817f17bc00140b98bda000a05ac5dd000502be2ed8002815b001c3f540a9800e1dda052c00706b9027e00383588137001c47a4095800e204a049c0071021023e2f98002811b17e40014089800e1f62040c0070ff50066052801880df000c0d7803f16aa00642ee808c809b142c044404b8006120c08a85570be6013422883e51a5901066d48b1307d2368a01cc48d000500de2648ee91691001e00182ff0006010404780670072120c00380368083000c04780670072120c00388170fe210cc310806e806f1ca440b403187ba238a010c10f102d001e003808f1be900060008002802b01b401b4011884606b4020812f006202fa006c00d0022047c1ef81ac800f000c19884cd16a2001c6e780810362067434a8387000609ec17f81a70096008400a80ea80f738ac001401580060dbc6a789c10ece01ec00a8c590e65023e08d800280a7014c001406d80da0332044c509189101ee0c1813d027101d62b2800280db26d41f2806c80e3000c6d08da707d2000458840338f9e000a00ec01d00050096012803280bb007c02e406f88b226a40c54033923a00ca036ce6719da1264731405f80be30ca035ce4907ca392a02fcae307ca30d202dc0030aae016c2ed848d0be90176012804e80b7014c1dc85ca80a7014c2ad882a80a700744144051803e009423440478fea156c3f9404589221122020c491024500de2598820806712d44104031881a2082017c4a5104100962618820802b17fc41040019ea6002401883ff0002168c2d4804b1fae003c019801518363d4c004802f00620ffc00085a30b523f5c025800f002a07e47b9801d004a0f3c01b8485102d00de6cf8ddd1c6e02245f4402590621f8c40d83af090a1c3200acf730be607e44158ba1079e387c5e98e6b04d22b4a000c031000220aa002ce9308ee32d2000c0010b1a00bc00e803680030024018882b002a17ec06e8f530bea170c23585c5000a0ffc017801d009600340208025008a00042d58753022619c2020c95d0b5500561ff80e900962c5c00a40318f9e03a47154025808e3a4c74483e11d0100160178009007203a40258fd71ee638ac00783ff03f200c40208025000a20aa012c01d0b4e0894012882b0ab61f8201bc7df02f620a2018c03901d203941948639070100be0178031117e03a401c403180620cac01780091ea600dc0748fd71ee638ac12f83ff16be169c00084d9000a216c0208e6707c6397201bc0310656180401780091ea61f3c2fa85fb07fe2d7c2e185c50b82037423580b70002030c27082e501a2223c01b885b0342301a01bca29079e25c472a81e708ea14a47554031805e00247a9801d00963f5c7b9800f001a004401983d90062169c4d78037122e014201bc54f06b2010407480370f7218a2028c9af0a9e0d642fd804501c603440238e931d02311c2298e890a9e0dd443c8bfb1132082a023c3e707da259a01bc04101d2283472540318b5603d412c87e901b2108a017c0091ea600742b285a900963f5c1ff8f73005e003c01980f504b22aa486a808b0e9e0d640188037008a205c2428b9d1b2a2f7c71680a91ba101163ff887b15562092018c04b001a003c2f9848d07fe3d4c022806f17f6047c0358030808b0d643c989070ef500c607280d306b23dcc7a9822d00da06344f3812480133d4c00e85dd0e5615942d185a9009600247eb8f73001e252417e802f01ea096412f8aa921aa019c2fc808b0e9e034c0a5864914022a8c1408fe90622090404a857f00de20843448ca107f6) (q (ReplayFast.packedGroup 5 0x12e4005802f0862149400d83ab149e1c5c35c89c5013a00e4234401b8862311423686af00223b141ee8cbd059600f2005c4b90c061394153874122561d9435786ff0756271404e8455102e002c237848308f9000601885310a52008c27282a70a4a006c30982cb000244ac37f8480800300bc21c83dd197a0044000805080370a9c01086bd0ed20b3c00d803d88f2186200dc02300421da415386bd09ca1d0439786af138a0aec04e801b0a1e1cda00dc6190a86134c383801b102d008601182a709ca44ac35889c5013a00bc21c801b8072014200cc34100321a14010801b0db611e4895403180460a9c018881700770ebc2ad84e5090a10cc2ce86030ec900c6011855b09ca0a9c29283cf0a6e1c6c38f912b0c6e0b4423883dd00723aaa017c433102d00ae0118d030b16072435a87130ab61d8a013c5fd07a60cac10e80270b9a173c2e085710079009e46f897307a6087407285cf0b69006e1b5801b06d1008e00e88288043288c512801b82ce0dea00cc6370d7e1dbc36e861906d602141b4400181aa000200bc45b000100560aa80008023031c000400f818a0002006c0bf0001001e0478000800700040738032800301ec00e804f0002000c0748039001e003420e8e9f0b52168c1ee8557000e120c4158017002201fc59e8ad90b2e2b4a008c0111c4a135c00a401797420bac0c840159c4e2f1c2cb88ed133d004600082c300ee018c31d863d0c863f04811862f0162009c14a802313222ef2007c001009e03a400785a307ba00e40068011032a0f9401f401180023b94033804f0906205c414882b100210cc27281b8801f00040278003000e00c407485a90b460f742ab849b090601fc59e826915a62b6420f84150176003459c861300d63b9400a818302920532006c0010006126c425894f0cfa038a001c0030001001e00e800d009e00e4000865303aa1d2c1ef8fd701d2001c06480cf0b52017c00c800f00220abc1958897003500460068001009e1d2c7eb80390ca60f7c07480070192017c06780190076003c2d481d5002e000402780c901d216a406780bd016a0b9c4c8806b00ae345400887a50151006e0078017802e008200cc04f000202d47eb849b03aa00e40708ee3004100360e1804f0072019c00080b50a06194c0ea874b16b60f7c7eb849b01d2155c2d18007017a03240678019008a00340ec84ff003600ac77180990022010a00dc1d501160cac0178308801b013c01c850316b61d2c00c804503aa0034015808a801b00ec00780190b9a013c28180010e963f5c01c865307be001c06780c9017a03a42d4855703aa070c033801b1172005c0528b6f001a) (ReplayFast.packedGroup 4 0x76c3ea87f70bfa02dc3b98e3d09961c6c3b4853501ba29ac186821d0ca600246144011854e00ea006c00500cd001e1a089c501b61abc3588ec50d761b6c4828bc90d0a0da41b58001085e09a40ba80791646021c11f8598800b001c00280af0019001600880050072431433d4005800e001400e83dd0992022c01c80531c6207540204011800e170c006c0390185001e00384c9003a0014019808b006e004400f800d08cd00460ea8007044238c42698070800b003c002400d8052104402e400581ae027c00680390992030c2e180af08ce11a401b805b0009003604f8007001a1324008846708de17242e880350031004686180070992027c00a8011003e014406680a708220092008c22109a62d1c74883e91d0d0016744801100090066862823480030004005c00f0fe100062ca8597054e008c272802b00320a9c01184e5000244ac35e872f0d8e1d0435786e30056140c161858f0b2e163404a8089004e035c04082cd059e333483f908f03c614c403e81ff041a072c2c1869907f618941d6839680030004003802b00460a9c2c7858d086210cc40b84c908d2119c21d843d013a0eac4f8809d0aae139428182c30a2a072c0e383cf138a1ad435786250e3a40ec34c8537149a33340688095004e0202000c023006214a429880010c06))) (q (ReplayFast.packedGroup 3 0xc00580011dea01a2004c001105500160028816800f001c3bd800f000a001c40b80a1097e0004004889f1156295a004c483006624aa003c0030012003c0028001102e1df43fa80a1000d00260028817000a019c019848300e60ebc00480110efe02840268048802300141d780670066120c2c38433132d0026002806703b61dfc48782a7001e1fda001c09b0002000c049800500ea01cc05780c30906205c04a80a90b0e12fc05080608007026c0488009000601cc04a808109ce0aa4008809d005a21e40444011800a205c20382bc8013024c000c023000a205c0028001002213942818525001e011c1d7800d00ca) (q (ReplayFast.packedGroup 1 0xcc00b8006800b00141d780090066120c003800b01962b5437b84bb00e61cdc2c3882c801700141d780090066120c005800d0025002e006800900e6) (ReplayFast.packedGroup 0 0xe800900e60014003800d001e20cc44f80030002304c03440078012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35314 : (runProg 6 (evenMask 217) (s35314,get4 s35314 0) p35314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h48 h63 h64 h76 h84 h90 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4161 u20 20) u48 48) u84 84) u112 112)
  have u67 := (R (R (R (R Z4162 u20 20) u48 48) u84 84) u112 112)
  have u5 := (R (R (R (R Z4163 u20 20) u48 48) u84 84) u112 112)
  have u69 := (R (R (R (R Z4164 u20 20) u48 48) u84 84) u112 112)
  have u26 := (R (R (R (R (R Z5081 u20 20) u48 48) u84 84) u90 90) u112 112)
  have u36 := (R (R (R (R (R Z5131 u20 20) u48 48) u84 84) u100 100) u112 112)
  have u43 := (R (R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107) u112 112)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35314 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5108 u20 20) u48 48) u84 84) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1027,Z6320,Z1027,Z1027⟩,⟨(R (R Z1893 u5 5) u38 38),Z7036,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7653,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z5425,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z6564 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u43 Z2215 43) u59 59),Z7209,(R (R u43 Z2215 43) u59 59),(R (R u43 Z2215 43) u59 59)⟩,⟨Z3472,Z7774,Z3472,Z3472⟩⟩,⟨⟨Z615,(R (R Z5761 u48 48) u112 112),Z615,Z615⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6783 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2556,Z7385,Z2556,Z2556⟩,Z3733⟩,⟨⟨(R u71 Z742 71),Z6068,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1655 u128 128),Z6897,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2767 u118 118),(R Z7523 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5165 u20 20) u48 48) u84 84) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1064,Z6372,Z1064,Z1064⟩,⟨(R u102 Z1968 102),Z7089,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3319,(R Z7691 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z5489 u48 48) u112 112),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u120 Z1223 120),Z6614,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2320 u61 61),(R Z7248 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3528,Z7812,Z3528,Z3528⟩⟩,⟨⟨(R Z647 u69 69),Z5824,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1496,Z6818,Z1496,Z1496⟩,⟨(R Z2611 u118 118),Z7428,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3801⟩,⟨⟨Z811,(R Z6130 u28 28),Z811,Z811⟩,⟨(R u65 Z1698 65),(R Z6936 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2877 u103 103) u127 127),Z7549,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,Z4971⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5217,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1102 u30 30),Z6440,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z7137,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,Z7728,Z3355,Z3355⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5544 u48 48) u112 112),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6672,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2370 u38 38) u48 48),Z7280,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3579⟩,⟨⟨Z681,Z5972,Z681,Z681⟩,⟨(R u63 Z1560 63),Z6849,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2647,Z7464,Z2647,Z2647⟩,Z3841⟩,⟨⟨Z859,Z6200,Z859,Z859⟩,⟨(R Z1762 u100 100),Z6976,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2955 121),(R Z7590 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z5031⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5285 u48 48) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,Z6500,Z1129,Z1129⟩,⟨Z2166,Z7171,Z2166,Z2166⟩,⟨Z3422,(R Z7747 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z588 76),Z5582,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1377,Z6733,Z1377,Z1377⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z7322 u28 28),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z3620⟩,⟨⟨Z704,Z6016,Z704,Z704⟩,⟨(R Z1605 u127 127),Z6878,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u120 Z2693 120),Z7489,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3878⟩,⟨⟨Z928,Z6260,Z928,Z928⟩,⟨(R u36 Z1820 36),Z7008,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7617,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R (R Z5067 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5117 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,Z6334,Z1041,Z1041⟩,⟨(R u102 Z1902 102),(R Z7058 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z3199 126),Z7661,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5433,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),Z6576,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 (R u36 Z2250 36) 43),Z7218,(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,⟨Z3498,Z7780,Z3498,Z3498⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z5769 u48 48) u112 112),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1464,Z6789,Z1464,Z1464⟩,⟨Z2572,Z7398,Z2572,Z2572⟩,Z3756⟩,⟨⟨(R u71 Z749 71),Z6086,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1659,Z6902,Z1659,Z1659⟩,⟨(R u62 Z2781 62),(R Z7528 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4930 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5172 u20 20) u48 48) u84 84) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1073 u69 69),Z6392,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1993 7),Z7110,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3323,Z7698,Z3323,Z3323⟩⟩,⟨⟨Z473,Z5495,Z473,Z473⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6626,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2334,(R Z7255 u28 28),Z2334,Z2334⟩,⟨Z3547,Z7827,Z3547,Z3547⟩⟩,⟨⟨Z652,Z5833,Z652,Z652⟩,⟨(R u126 Z1530 126),Z6833,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2620,Z7440,Z2620,Z2620⟩,Z3808⟩,⟨⟨(R u1 Z825 1),Z6146,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),Z6942,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z7562,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,Z4981⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5228 u48 48) u112 112),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨Z1107,(R Z6456 u28 28),Z1107,Z1107⟩,⟨(R Z2131 u107 107),Z7146,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3375,(R Z7733 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5559 u48 48) u112 112),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1355,Z6700,Z1355,Z1355⟩,⟨(R u126 (R u102 Z2391 102) 126),Z7292,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3594⟩,⟨⟨Z686,Z5984,Z686,Z686⟩,⟨Z1574,Z6854,Z1574,Z1574⟩,⟨Z2659,Z7471,Z2659,Z2659⟩,Z3860⟩,⟨⟨(R u26 Z882 26),Z6212,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u36 Z1768 36),Z6986,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u121 Z2959 121),(R Z7595 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z5038 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5292 u48 48) u112 112),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1139 7),Z6524,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,Z7188,Z2185,Z2185⟩,⟨Z3428,(R Z7752 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z592 76),Z5613,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1385,Z6742,Z1385,Z1385⟩,⟨(R u57 Z2515 57),(R Z7353 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3656⟩,⟨⟨(R u7 Z713 7),Z6028,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6884,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7495,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3882⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z6270,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u36 Z1827 36),Z7018,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z7622,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,(R (R Z5088 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5122 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u5 5),Z6348,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z7064,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7675,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z5438,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1196,Z6592,Z1196,Z1196⟩,⟨Z2295,Z7226,Z2295,Z2295⟩,⟨Z3505,Z7791,Z3505,Z3505⟩⟩,⟨⟨Z631,Z5777,Z631,Z631⟩,⟨(R (R Z1472 u30 30) u61 61),Z6803,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2581 u58 58),Z7402,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3778⟩,⟨⟨(R Z779 u12 12),Z6100,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),Z6911,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2837,Z7532,Z2837,Z2837⟩,Z4952⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5178 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z6408,Z1077,Z1077⟩,⟨Z2083,(R Z7128 u28 28),Z2083,Z2083⟩,⟨Z3327,Z7706,Z3327,Z3327⟩⟩,⟨⟨Z484,Z5511,Z484,Z484⟩,⟨(R u121 Z1276 121),Z6644,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2344,Z7261,Z2344,Z2344⟩,⟨Z3564,Z7831,Z3564,Z3564⟩⟩,⟨⟨Z657,(R (R Z5843 u48 48) u112 112),Z657,Z657⟩,⟨(R u126 Z1542 126),(R Z6840 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2632,(R Z7447 u28 28),Z2632,Z2632⟩,Z3824⟩,⟨⟨(R u65 Z843 65),Z6168,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1737 u38 38),Z6953,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2947 57),Z7572,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4986⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5240 u48 48) u112 112),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1114,Z6468,Z1114,Z1114⟩,⟨Z2149,Z7157,Z2149,Z2149⟩,⟨Z3384,(R Z7738 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z580 76),Z5564,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1365 u28 28) u59 59),Z6712,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u43 Z2412 43),Z7300,(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3609⟩,⟨⟨Z693,Z5996,Z693,Z693⟩,⟨Z1585,Z6859,Z1585,Z1585⟩,⟨Z2663,Z7477,Z2663,Z2663⟩,Z3864⟩,⟨⟨Z909,Z6228,Z909,Z909⟩,⟨(R u43 Z1776 43),(R Z6993 u28 28),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u121 Z2963 121),Z7601,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z5049⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5301,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z6538 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2193 43),Z7198,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3446,(R Z7763 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z596 76),Z5628,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1390,Z6752,Z1390,Z1390⟩,⟨(R u121 Z2538 121),(R Z7358 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3668⟩,⟨⟨(R u7 Z720 7),Z6040,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,Z6888,Z1635,Z1635⟩,⟨Z2731,Z7503,Z2731,Z2731⟩,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z958,Z6292,Z958,Z958⟩,⟨(R u36 Z1834 36),Z7023,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z3107,Z7631,Z3107,Z3107⟩,(R (R (R (R Z5095 u20 20) u48 48) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5151 u20 20) u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1054,Z6360,Z1054,Z1054⟩,⟨(R u102 Z1957 102),Z7076,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7684,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5481 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6602,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2310,Z7235,Z2310,Z2310⟩,⟨Z3521,Z7796,Z3521,Z3521⟩⟩,⟨⟨Z638,(R (R Z5818 u48 48) u112 112),Z638,Z638⟩,⟨Z1479,Z6811,Z1479,Z1479⟩,⟨Z2589,Z7416,Z2589,Z2589⟩,Z3784⟩,⟨⟨Z787,Z6116,Z787,Z787⟩,⟨(R u65 Z1689 65),Z6925,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2848 u56 56),Z7540,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4961⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5188 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,Z6420,Z1088,Z1088⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7133 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3341,Z7719,Z3341,Z3341⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5516,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u26 Z1296 26),Z6658,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2348,Z7272,Z2348,Z2348⟩,⟨Z3570,Z7851,Z3570,Z3570⟩⟩,⟨⟨(R Z675 u30 30),Z5960,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1554,(R Z6845 u28 28),Z1554,Z1554⟩,⟨Z2642,Z7455,Z2642,Z2642⟩,Z3835⟩,⟨⟨(R u65 Z851 65),Z6184,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1755 102),Z6968,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2951 121),Z7582,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z5016⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5270 u48 48) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1125 u118 118),Z6486,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2159 u58 58),Z7167,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3390,(R Z7742 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5570 u48 48) u112 112),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1373,(R Z6721 u28 28),Z1373,Z1373⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),Z7309,(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u107 107) u112 112) u127 127)⟩,Z3614⟩,⟨⟨Z700,Z6004,Z700,Z700⟩,⟨(R Z1601 u127 127),Z6867,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2668,Z7485,Z2668,Z2668⟩,Z3874⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6244,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R Z6999 u28 28),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7608,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5418,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z6548 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2202 43),Z7204,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3458,(R Z7768 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z602,(R (R Z5634 u48 48) u112 112),Z602,Z602⟩,⟨(R u76 Z1426 76),Z6764,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2547 121),Z7364,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R u71 Z733 71),Z6056,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1643,Z6892,Z1643,Z1643⟩,⟨(R Z2744 u61 61),(R Z7512 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R (R (R (R Z4914 u20 20) u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6308,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R u36 Z1844 36) u40 40),Z7032,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R Z3120 u128 128),(R Z7646 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z5100 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5109 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,Z6324,Z1032,Z1032⟩,⟨(R (R Z1894 u5 5) u38 38),Z7044,(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,⟨(R u62 Z3191 62),Z7654,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z402 1),Z5426,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),(R Z6568 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z7213,Z2242,Z2242⟩,⟨Z3488,Z7776,Z3488,Z3488⟩⟩,⟨⟨Z618,Z5762,Z618,Z618⟩,⟨Z1447,Z6785,Z1447,Z1447⟩,⟨Z2560,Z7386,Z2560,Z2560⟩,Z3735⟩,⟨⟨(R u71 Z745 71),Z6070,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1656 u128 128),Z6898,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2769 u118 118),(R Z7524 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z4923⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5166 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1067,Z6376,Z1067,Z1067⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z7097 u28 28),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3320,(R Z7693 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5490 u48 48) u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1229 u72 72) u84 84),Z6620,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2321 u61 61),(R Z7251 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3531,Z7813,Z3531,Z3531⟩⟩,⟨⟨(R Z649 u69 69),Z5826,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1497,Z6823,Z1497,Z1497⟩,⟨(R Z2612 u118 118),Z7430,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3803⟩,⟨⟨(R u1 Z814 1),(R Z6132 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z6938,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7550,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5218,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,Z6444,Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z7138,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,Z7729,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z573 76),Z5546,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1341,Z6690,Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z7287,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3589⟩,⟨⟨Z683,Z5974,Z683,Z683⟩,⟨(R u63 Z1563 63),Z6850,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2648,Z7466,Z2648,Z2648⟩,Z3854⟩,⟨⟨Z864,Z6204,Z864,Z864⟩,⟨Z1765,Z6978,Z1765,Z1765⟩,⟨(R u121 Z2956 121),(R Z7591 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z5032⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5287,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z6508,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z7172,Z2177,Z2177⟩,⟨Z3424,(R Z7748 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z5610 u48 48) u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1379,(R Z6738 u28 28),Z1379,Z1379⟩,⟨Z2507,Z7326,Z2507,Z2507⟩,Z3627⟩,⟨⟨Z705,Z6020,Z705,Z705⟩,⟨Z1606,Z6879,Z1606,Z1606⟩,⟨Z2694,Z7490,Z2694,Z2694⟩,Z3879⟩,⟨⟨Z932,Z6262,Z932,Z932⟩,⟨(R u36 Z1821 36),Z7010,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z3071,Z7619,Z3071,Z3071⟩,(R (R Z5068 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5119 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1044 u5 5),Z6340,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u102 Z1903 102),Z7060,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z3205 126),Z7663,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5435,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1177,Z6578,Z1177,Z1177⟩,⟨(R u36 Z2256 36),Z7220,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3500,Z7781,Z3500,Z3500⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z5770 u48 48) u112 112),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6791,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2573,Z7399,Z2573,Z2573⟩,Z3763⟩,⟨⟨(R u71 Z751 71),Z6092,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z6903,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2790 62),(R Z7529 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4931⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5173 u20 20) u48 48) u84 84) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u69 69),Z6394,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1995 7),Z7112,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3324,Z7699,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z477 76),Z5497,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6628,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2336,(R Z7256 u28 28),Z2336,Z2336⟩,⟨Z3548,Z7828,Z3548,Z3548⟩⟩,⟨⟨Z653,(R (R Z5838 u48 48) u112 112),Z653,Z653⟩,⟨(R u126 Z1535 126),Z6835,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2623,(R Z7444 u28 28),Z2623,Z2623⟩,Z3809⟩,⟨⟨(R u1 Z827 1),Z6154,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,Z6948,Z1712,Z1712⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7563,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z4983⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z5230,(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,⟨Z1108,Z6460,Z1108,Z1108⟩,⟨Z2141,Z7148,Z2141,Z2141⟩,⟨Z3376,(R Z7734 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z577 76),Z5560,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1358,Z6704,Z1358,Z1358⟩,⟨(R u126 Z2393 126),Z7293,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3595⟩,⟨⟨Z687,Z5988,Z687,Z687⟩,⟨Z1580,Z6855,Z1580,Z1580⟩,⟨Z2660,Z7472,Z2660,Z2660⟩,Z3861⟩,⟨⟨(R u26 Z884 26),Z6218,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u43 (R u36 Z1770 36) 43),Z6988,(R u43 (R u36 Z1770 36) 43),(R u43 (R u36 Z1770 36) 43)⟩,⟨(R u121 Z2960 121),(R Z7596 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z5040 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5293 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),Z6528,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z7191,Z2186,Z2186⟩,⟨Z3441,(R Z7753 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z593 76),Z5615,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1386,Z6747,Z1386,Z1386⟩,⟨(R u57 Z2518 57),(R Z7354 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨(R u7 Z714 7),Z6030,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6885,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2719,Z7498,Z2719,Z2719⟩,Z3883⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6272,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u36 Z1828 36),Z7019,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7628,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z5089 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5123 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1050,Z6352,Z1050,Z1050⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z7072 u28 28),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z3231 63),Z7677,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z427 65),Z5439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),Z6594,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2297,Z7229,Z2297,Z2297⟩,⟨Z3506,Z7792,Z3506,Z3506⟩⟩,⟨⟨Z632,Z5781,Z632,Z632⟩,⟨Z1475,Z6804,Z1475,Z1475⟩,⟨(R Z2582 u58 58),Z7405,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3780⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z6104,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u1 Z1677 1),Z6915,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u63 Z2839 63),Z7533,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4953⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5179 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R Z6410 u28 28),Z1079,Z1079⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7129 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3331,Z7708,Z3331,Z3331⟩⟩,⟨⟨(R Z491 u90 90),Z5513,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),Z6646,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2345,Z7262,Z2345,Z2345⟩,⟨Z3566,Z7832,Z3566,Z3566⟩⟩,⟨⟨Z661,(R (R Z5845 u48 48) u112 112),Z661,Z661⟩,⟨(R u126 Z1546 126),(R Z6841 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2634 u59 59),(R Z7449 u28 28),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3825⟩,⟨⟨(R u65 Z845 65),Z6172,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1743 102),Z6955,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7575,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,Z4987⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z5241,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1116,Z6470,Z1116,Z1116⟩,⟨Z2151,Z7159,Z2151,Z2151⟩,⟨Z3385,(R Z7739 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5566 u48 48) u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1369,Z6713,Z1369,Z1369⟩,⟨(R u63 (R u43 Z2413 43) 63),Z7301,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3610⟩,⟨⟨Z695,Z5998,Z695,Z695⟩,⟨Z1590,Z6861,Z1590,Z1590⟩,⟨Z2664,Z7478,Z2664,Z2664⟩,Z3866⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6232,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1777,(R Z6994 u28 28),Z1777,Z1777⟩,⟨(R u121 Z2964 121),Z7603,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z5052⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5303,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z6542 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2194 43),Z7200,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3447,(R Z7764 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z597 76),Z5630,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1391,Z6758,Z1391,Z1391⟩,⟨(R u121 Z2541 121),(R Z7359 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3670⟩,⟨⟨(R u7 Z722 7),Z6044,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z6889,Z1637,Z1637⟩,⟨Z2735,Z7505,Z2735,Z2735⟩,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z961,Z6296,Z961,Z961⟩,⟨(R u36 Z1838 36),Z7024,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z3117,(R Z7633 u28 28),Z3117,Z3117⟩,(R (R Z5096 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5152 u20 20) u84 84),Z35,Z35⟩,⟨Z1056,(R Z6362 u28 28),Z1056,Z1056⟩,⟨(R u104 (R u102 Z1961 102) 104),Z7078,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7688 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z436,Z5483,Z436,Z436⟩,⟨Z1210,Z6604,Z1210,Z1210⟩,⟨Z2313,Z7241,Z2313,Z2313⟩,⟨Z3522,Z7799,Z3522,Z3522⟩⟩,⟨⟨Z641,(R (R Z5819 u48 48) u112 112),Z641,Z641⟩,⟨Z1481,Z6812,Z1481,Z1481⟩,⟨Z2602,Z7417,Z2602,Z2602⟩,Z3786⟩,⟨⟨(R u76 Z790 76),Z6120,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1692 65),Z6926,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2852 120),Z7542,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4962⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5209,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1089,Z6424,Z1089,Z1089⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z7134 u28 28),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3351,Z7720,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z522 76),Z5517,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6664,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2354 62),Z7275,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3572,Z7852,Z3572,Z3572⟩⟩,⟨⟨(R Z677 u30 30),Z5962,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1555,(R Z6846 u28 28),Z1555,Z1555⟩,⟨Z2643,Z7457,Z2643,Z2643⟩,Z3837⟩,⟨⟨(R u65 Z853 65),Z6188,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1756 102),Z6970,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2952 121),Z7585,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z5017⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5271,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1126 u118 118),Z6488,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2161 u58 58),Z7168,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3413,(R Z7744 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z585 76),Z5573,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1374,Z6725,Z1374,Z1374⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),(R Z7310 u28 28),(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3615⟩,⟨⟨Z701,Z6006,Z701,Z701⟩,⟨(R Z1602 u127 127),Z6870,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u36 Z2669 36),Z7486,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3875⟩,⟨⟨(R Z915 u90 90),Z6248,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z7002,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u121 Z3046 121),Z7612,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨Z387,Z5421,Z387,Z387⟩,⟨(R u71 Z1163 71),(R Z6554 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2207 43),(R Z7205 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3469,Z7769,Z3469,Z3469⟩⟩,⟨⟨Z605,(R (R Z5636 u48 48) u112 112),Z605,Z605⟩,⟨Z1427,(R Z6769 u28 28),Z1427,Z1427⟩,⟨(R u121 Z2548 121),Z7371,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R u71 Z736 71),Z6060,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1646,Z6893,Z1646,Z1646⟩,⟨(R Z2745 u61 61),Z7513,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6310 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1871,Z7033,Z1871,Z1871⟩,⟨(R Z3123 u128 128),(R Z7648 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩,(R (R Z5102 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5110 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1034,Z6326,Z1034,Z1034⟩,⟨(R (R Z1895 u5 5) u38 38),Z7047,(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7657,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z5427,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1172 71),Z6570,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 (R u36 Z2244 36) 43),Z7215,(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,⟨Z3489,Z7778,Z3489,Z3489⟩⟩,⟨⟨(R Z620 u5 5),Z5764,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1459,Z6786,Z1459,Z1459⟩,⟨Z2567,Z7387,Z2567,Z2567⟩,Z3739⟩,⟨⟨(R u71 Z746 71),Z6076,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1657 u128 128),Z6899,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2770 u118 118),(R Z7525 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z4927⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5167 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u69 69),Z6380,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),Z7101,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,(R Z7694 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5492 u48 48) u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1235,Z6622,Z1235,Z1235⟩,⟨Z2328,(R Z7253 u28 28),Z2328,Z2328⟩,⟨Z3545,Z7814,Z3545,Z3545⟩⟩,⟨⟨(R Z650 u69 69),Z5828,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1498,Z6825,Z1498,Z1498⟩,⟨Z2613,Z7431,Z2613,Z2613⟩,Z3805⟩,⟨⟨(R u1 Z817 1),Z6136,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1701 65),Z6939,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2911 120),Z7553,(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z4973⟩⟩,⟨⟨⟨Z87,Z5222,Z87,Z87⟩,⟨Z1104,Z6448,Z1104,Z1104⟩,⟨(R u121 Z2126 121),Z7139,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,Z7730,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z574 76),Z5547,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1352,Z6692,Z1352,Z1352⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7290,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3591⟩,⟨⟨Z684,Z5976,Z684,Z684⟩,⟨Z1565,Z6852,Z1565,Z1565⟩,⟨Z2649,Z7468,Z2649,Z2649⟩,Z3858⟩,⟨⟨(R u26 Z869 26),Z6208,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u36 Z1766 36),Z6979,(R u36 Z1766 36),(R u36 Z1766 36)⟩,⟨(R u121 Z2957 121),(R Z7593 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z5036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5288,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z6512,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z7174,Z2180,Z2180⟩,⟨Z3425,(R Z7750 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z590 76),Z5611,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1381,Z6739,Z1381,Z1381⟩,⟨(R u57 Z2509 57),Z7337,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3639⟩,⟨⟨(R u7 Z707 7),Z6022,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z6881,Z1614,Z1614⟩,⟨(R u120 Z2697 120),(R Z7491 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3880⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6264,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u36 Z1822 36),Z7012,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z3092 u58 58) u59 59) u64 64),Z7620,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z3092 u58 58) u59 59) u64 64)⟩,(R (R Z5069 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5120 u20 20) u48 48) u84 84) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u5 5),Z6342,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u102 Z1905 102),Z7061,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z3206 126),Z7667,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5436 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,Z6580,Z1182,Z1182⟩,⟨(R u76 Z2284 76),Z7221,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3501,Z7785,Z3501,Z3501⟩⟩,⟨⟨Z628,(R (R Z5772 u48 48) u112 112),Z628,Z628⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6796 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2576,Z7400,Z2576,Z2576⟩,Z3775⟩,⟨⟨Z754,Z6094,Z754,Z754⟩,⟨(R u1 Z1666 1),Z6906,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,(R Z7530 u28 28),Z2825,Z2825⟩,Z4933⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5174 u20 20) u48 48) u84 84) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u69 69),Z6400,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1996 7),Z7115,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3325,Z7701,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z479 76),Z5499,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1248 57),Z6632,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2339,Z7258,Z2339,Z2339⟩,⟨Z3550,Z7829,Z3550,Z3550⟩⟩,⟨⟨Z654,(R (R Z5839 u48 48) u112 112),Z654,Z654⟩,⟨(R u126 Z1536 126),Z6837,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2626,(R Z7445 u28 28),Z2626,Z2626⟩,Z3820⟩,⟨⟨(R u1 Z830 1),Z6160,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1715 36),(R Z6949 u28 28),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u57 Z2945 57),Z7564,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4984 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,Z5231,Z247,Z247⟩,⟨Z1110,Z6462,Z1110,Z1110⟩,⟨Z2145,Z7152,Z2145,Z2145⟩,⟨Z3378,(R Z7735 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z578 76),Z5561,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1363 u28 28) u59 59),Z6708,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z7297 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3596⟩,⟨⟨Z689,(R Z5990 u28 28),Z689,Z689⟩,⟨Z1581,Z6856,Z1581,Z1581⟩,⟨Z2661,Z7473,Z2661,Z2661⟩,Z3862⟩,⟨⟨(R Z887 u20 20),Z6224,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1771 36),Z6990,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u121 Z2961 121),Z7598,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z5043⟩⟩,⟨⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R (R Z5294 u48 48) u112 112),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103),(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72) u103 103)⟩,⟨(R u7 Z1143 7),Z6532,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,(R Z7192 u28 28),Z2187,Z2187⟩,⟨Z3443,(R Z7755 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5625 u48 48) u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1388,Z6750,Z1388,Z1388⟩,⟨(R u57 Z2521 57),(R Z7355 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3663⟩,⟨⟨(R u7 Z716 7),Z6032,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6886,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2722,Z7501,Z2722,Z2722⟩,Z3884⟩,⟨⟨(R Z943 u3 3),Z6284,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u36 Z1832 36),Z7020,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z3105,Z7629,Z3105,Z3105⟩,(R (R Z5092 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5125 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,Z6354,Z1051,Z1051⟩,⟨(R u104 (R u102 Z1954 102) 104),Z7074,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7682,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z5441,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6596,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2304,Z7231,Z2304,Z2304⟩,⟨Z3517,Z7794,Z3517,Z3517⟩⟩,⟨⟨Z635,Z5784,Z635,Z635⟩,⟨Z1476,(R Z6808 u28 28),Z1476,Z1476⟩,⟨(R Z2584 u58 58),Z7407,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3782⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z6108,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u1 Z1678 1),(R Z6922 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u63 Z2842 63),Z7535,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4958⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5181 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1080,(R Z6412 u28 28),Z1080,Z1080⟩,⟨(R u57 Z2089 57),(R Z7130 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3333,Z7712,Z3333,Z3333⟩⟩,⟨⟨Z493,(R (R Z5514 u48 48) u112 112),Z493,Z493⟩,⟨(R u121 Z1279 121),Z6648,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2346,Z7263,Z2346,Z2346⟩,⟨Z3568,Z7838,Z3568,Z3568⟩⟩,⟨⟨Z663,(R (R Z5848 u48 48) u112 112),Z663,Z663⟩,⟨(R Z1547 u90 90),(R Z6842 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2635 u59 59),(R Z7451 u28 28),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3830⟩,⟨⟨(R u65 Z847 65),Z6176,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1744 102),(R Z6961 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2949 121),(R Z7578 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z5013⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z5242,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨Z1119,Z6472,Z1119,Z1119⟩,⟨Z2154,Z7160,Z2154,Z2154⟩,⟨Z3386,(R Z7740 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5567 u48 48) u112 112),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1370,Z6715,Z1370,Z1370⟩,⟨(R u63 Z2417 63),Z7303,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3611⟩,⟨⟨Z696,Z6000,Z696,Z696⟩,⟨Z1591,Z6863,Z1591,Z1591⟩,⟨Z2665,Z7483,Z2665,Z2665⟩,Z3868⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6236,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u43 Z1779 43),(R Z6995 u28 28),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7605,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5305,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z6544 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2196 43),Z7202,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3449,(R Z7765 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5632 u48 48) u112 112),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1392,Z6760,Z1392,Z1392⟩,⟨(R u121 Z2542 121),(R Z7360 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R u7 Z723 7),Z6048,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,Z6890,Z1638,Z1638⟩,⟨(R Z2740 u61 61),Z7506,(R Z2740 u61 61),(R Z2740 u61 61)⟩,(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6300,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R u36 Z1839 36) u40 40),Z7025,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R Z3118 u128 128),Z7637,(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R (R Z5097 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5153 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,(R Z6364 u28 28),Z1058,Z1058⟩,⟨(R u104 (R u102 Z1963 102) 104),Z7087,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3317,(R Z7689 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z440,Z5484,Z440,Z440⟩,⟨(R u120 Z1212 120),Z6606,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2316 u61 61),Z7242,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3524,Z7801,Z3524,Z3524⟩⟩,⟨⟨Z644,(R (R Z5821 u48 48) u112 112),Z644,Z644⟩,⟨Z1487,Z6814,Z1487,Z1487⟩,⟨(R Z2607 u118 118),Z7420,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3789⟩,⟨⟨(R u76 Z796 76),Z6124,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1694 65),Z6928,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2855 120),Z7546,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4966⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5215 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),Z6426,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7135 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3352,Z7722,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z525 76),Z5519,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6666,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2358 62),Z7276,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3574⟩,⟨⟨Z679,Z5964,Z679,Z679⟩,⟨(R u63 Z1557 63),(R Z6847 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2645,Z7461,Z2645,Z2645⟩,Z3839⟩,⟨⟨(R u65 Z854 65),Z6192,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1757 102),(R Z6972 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2953 121),(R Z7588 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z5029 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z5273,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1127 u118 118),Z6492,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2162 u58 58),Z7169,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3415,(R Z7745 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z586 76),Z5577,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1375,Z6730,Z1375,Z1375⟩,⟨(R (R (R Z2451 u103 103) u112 112) u127 127),Z7311,(R (R (R Z2451 u103 103) u112 112) u127 127),(R (R (R Z2451 u103 103) u112 112) u127 127)⟩,Z3616⟩,⟨⟨Z702,Z6008,Z702,Z702⟩,⟨(R Z1603 u127 127),Z6871,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u36 Z2674 36),Z7487,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3876⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6252,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z7003,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R u121 Z3048 121),Z7614,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5423,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z6560 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u43 Z2210 43) u59 59),Z7206,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨Z3470,Z7770,Z3470,Z3470⟩⟩,⟨⟨Z606,Z5639,Z606,Z606⟩,⟨(R u76 Z1430 76),Z6773,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2550 121),Z7373,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3716⟩,⟨⟨(R u71 Z739 71),(R Z6062 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,Z6894,Z1649,Z1649⟩,⟨Z2761,Z7518,Z2761,Z2761⟩,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R Z969 u67 67),(R Z6312 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1885,Z7034,Z1885,Z1885⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7649 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z5105 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5111 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1038,Z6328,Z1038,Z1038⟩,⟨(R Z1897 u5 5),Z7050,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u126 Z3198 126),Z7658,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z405 1),Z5429,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1174 71),Z6572,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2245 43),(R Z7217 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3491,Z7779,Z3491,Z3491⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z5768 u48 48) u112 112),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1461,Z6787,Z1461,Z1461⟩,⟨Z2570,Z7392,Z2570,Z2570⟩,Z3742⟩,⟨⟨(R u71 Z748 71),Z6080,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1658 u128 128),Z6900,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u62 Z2777 62),(R Z7527 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4929⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5168 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u69 69),Z6386,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1992 7),Z7104,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3322,(R Z7696 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z470 76),Z5494,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6624,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2332,(R Z7254 u28 28),Z2332,Z2332⟩,⟨Z3546,Z7819,Z3546,Z3546⟩⟩,⟨⟨(R Z651 u69 69),Z5830,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1499,(R Z6829 u28 28),Z1499,Z1499⟩,⟨Z2619,Z7438,Z2619,Z2619⟩,Z3806⟩,⟨⟨(R u1 Z823 1),Z6144,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z6940,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7561,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,Z4975⟩⟩,⟨⟨⟨Z141,Z5227,Z141,Z141⟩,⟨Z1105,Z6452,Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z7143,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,Z7731,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z575 76),Z5549,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1353,Z6694,Z1353,Z1353⟩,⟨(R u126 Z2384 126),Z7291,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3593⟩,⟨⟨Z685,Z5980,Z685,Z685⟩,⟨(R u63 Z1566 63),Z6853,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2658,Z7470,Z2658,Z2658⟩,Z3859⟩,⟨⟨(R u26 Z873 26),Z6210,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u43 (R u36 Z1767 36) 43),(R Z6982 u28 28),(R u43 (R u36 Z1767 36) 43),(R u43 (R u36 Z1767 36) 43)⟩,⟨(R u121 Z2958 121),(R Z7594 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z5037 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5290,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z6520,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z7182,Z2183,Z2183⟩,⟨Z3427,(R Z7751 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z591 76),Z5612,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1384,Z6741,Z1384,Z1384⟩,⟨(R u57 Z2512 57),Z7347,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3653⟩,⟨⟨(R u7 Z710 7),Z6024,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1627 u28 28) u30 30),Z6882,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u120 Z2703 120),Z7494,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3881⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6268,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u36 Z1826 36),Z7016,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z7621,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,(R (R Z5071 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5121 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1047 u5 5),Z6344,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R (R Z1923 u69 69) u103 103),Z7062,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u126 Z3209 126),Z7669,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z422 65),Z5437,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1184,Z6588,Z1184,Z1184⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z7225,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3503,Z7786,Z3503,Z3503⟩⟩,⟨⟨Z629,Z5775,Z629,Z629⟩,⟨(R (R Z1471 u30 30) u61 61),Z6800,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2579,(R Z7401 u28 28),Z2579,Z2579⟩,Z3776⟩,⟨⟨Z758,Z6096,Z758,Z758⟩,⟨(R u1 Z1668 1),Z6910,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2836 63),Z7531,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4935⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5176 u20 20) u48 48) u84 84) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z6404,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z7122,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,Z7705,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z481 76),Z5504,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1274 121),Z6638,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2342,Z7259,Z2342,Z2342⟩,⟨Z3563,Z7830,Z3563,Z3563⟩⟩,⟨⟨Z656,(R (R Z5841 u48 48) u112 112),Z656,Z656⟩,⟨(R u126 Z1541 126),(R Z6839 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2629,(R Z7446 u28 28),Z2629,Z2629⟩,Z3823⟩,⟨⟨(R u65 Z840 65),Z6162,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1726 36),Z6952,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2946 57),(R Z7568 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4985⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5239,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1113,Z6464,Z1113,Z1113⟩,⟨Z2147,Z7155,Z2147,Z2147⟩,⟨Z3382,(R Z7737 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z579 76),Z5562,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1364 u28 28) u59 59),Z6710,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨Z2401,Z7299,Z2401,Z2401⟩,Z3608⟩,⟨⟨Z692,(R Z5992 u28 28),Z692,Z692⟩,⟨Z1582,Z6857,Z1582,Z1582⟩,⟨Z2662,Z7475,Z2662,Z2662⟩,Z3863⟩,⟨⟨Z897,Z6226,Z897,Z897⟩,⟨(R u43 (R u36 Z1773 36) 43),(R Z6992 u28 28),(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨(R u121 Z2962 121),Z7599,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z5047⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5296 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z6536 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,Z7196,Z2188,Z2188⟩,⟨Z3445,(R Z7757 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z595 76),Z5626,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1389,Z6751,Z1389,Z1389⟩,⟨(R u121 Z2535 121),(R Z7356 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩,⟨⟨(R u7 Z719 7),Z6036,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1634,Z6887,Z1634,Z1634⟩,⟨Z2723,(R Z7502 u28 28),Z2723,Z2723⟩,Z3886⟩,⟨⟨Z954,Z6288,Z954,Z954⟩,⟨(R u36 Z1833 36),Z7021,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z3106,Z7630,Z3106,Z3106⟩,(R (R Z5094 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5150 u20 20) u48 48) u84 84) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1053,Z6356,Z1053,Z1053⟩,⟨(R u102 Z1955 102),Z7075,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7683,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5466 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1206 u56 56),Z6600,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2308,Z7232,Z2308,Z2308⟩,⟨Z3519,Z7795,Z3519,Z3519⟩⟩,⟨⟨Z637,(R (R Z5817 u48 48) u112 112),Z637,Z637⟩,⟨Z1478,Z6810,Z1478,Z1478⟩,⟨(R Z2585 u58 58),(R Z7413 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3783⟩,⟨⟨(R u76 Z785 76),Z6112,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1680,Z6924,Z1680,Z1680⟩,⟨(R u63 Z2843 63),Z7536,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4959 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5185 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,Z6416,Z1082,Z1082⟩,⟨(R u57 Z2091 57),(R Z7131 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3339,Z7714,Z3339,Z3339⟩⟩,⟨⟨(R u43 Z509 43),Z5515,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u121 Z1280 121),Z6652,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2347,Z7268,Z2347,Z2347⟩,⟨Z3569,Z7849,Z3569,Z3569⟩⟩,⟨⟨Z665,Z5956,Z665,Z665⟩,⟨Z1553,(R Z6844 u28 28),Z1553,Z1553⟩,⟨(R Z2637 u59 59),Z7454,(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3833⟩,⟨⟨(R u65 Z849 65),Z6180,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z6965,Z1746,Z1746⟩,⟨(R u121 Z2950 121),Z7581,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z5014 u48 48) u112 112)⟩⟩,⟨⟨⟨Z290,Z5243,Z290,Z290⟩,⟨(R Z1124 u118 118),Z6484,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2157 u58 58),Z7162,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3388,(R Z7741 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z5568 u48 48) u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1372,Z6716,Z1372,Z1372⟩,⟨(R u63 (R u43 Z2420 43) 63),Z7307,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,Z3613⟩,⟨⟨Z699,Z6002,Z699,Z699⟩,⟨Z1600,Z6865,Z1600,Z1600⟩,⟨Z2666,Z7484,Z2666,Z2666⟩,Z3873⟩,⟨⟨(R Z913 u84 84),Z6240,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u43 Z1782 43),(R Z6997 u28 28),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7606,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5308,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z6546 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2198 43),Z7203,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3456,(R Z7766 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z599,(R (R Z5633 u48 48) u112 112),Z599,Z599⟩,⟨Z1393,Z6763,Z1393,Z1393⟩,⟨(R u121 Z2544 121),(R Z7361 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3710⟩,⟨⟨(R u7 Z725 7),Z6052,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R Z6891 u28 28),Z1640,Z1640⟩,⟨(R Z2741 u61 61),Z7508,(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6304,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R u36 Z1843 36) u40 40),Z7031,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R Z3119 u128 128),Z7639,(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R (R Z5098 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5155 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1060,Z6368,Z1060,Z1060⟩,⟨(R u104 (R u102 Z1965 102) 104),Z7088,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3318,(R Z7690 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z5488 u48 48) u112 112),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u120 Z1217 120),Z6608,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2318 u61 61),Z7246,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3525,Z7802,Z3525,Z3525⟩⟩,⟨⟨(R Z646 u69 69),Z5823,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1495,Z6817,Z1495,Z1495⟩,⟨(R Z2608 u118 118),Z7425,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3792⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z6128,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u65 Z1695 65),Z6932,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2858 120),Z7548,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4969⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5216,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),Z6428,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),(R Z7136 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,Z7727,Z3353,Z3353⟩⟩,⟨⟨Z531,Z5543,Z531,Z531⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6668,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u62 Z2367 62),Z7277,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3575⟩,⟨⟨Z680,Z5968,Z680,Z680⟩,⟨Z1558,Z6848,Z1558,Z1558⟩,⟨Z2646,Z7462,Z2646,Z2646⟩,Z3840⟩,⟨⟨(R u65 Z856 65),(R Z6196 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1758,Z6973,Z1758,Z1758⟩,⟨(R u121 Z2954 121),(R Z7589 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z5030⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5275,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1128 u118 118),(R Z6496 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2164,Z7170,Z2164,Z2164⟩,⟨Z3417,(R Z7746 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z587 76),Z5579,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1376,Z6732,Z1376,Z1376⟩,⟨(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),Z7314,(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127),(R (R (R (R Z2452 u103 103) u107 107) u112 112) u127 127)⟩,Z3619⟩,⟨⟨Z703,Z6014,Z703,Z703⟩,⟨(R Z1604 u127 127),Z6873,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u36 Z2680 36),Z7488,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3877⟩,⟨⟨Z917,(R Z6256 u28 28),Z917,Z917⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z7005,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z3059 121),Z7615,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R (R Z5066 u20 20) u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5424 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z6562 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u43 Z2213 43) u59 59),Z7208,(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,⟨Z3471,Z7772,Z3471,Z3471⟩⟩,⟨⟨Z609,Z5648,Z609,Z609⟩,⟨(R u76 Z1439 76),Z6775,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2551 121),Z7379,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3718⟩,⟨⟨(R u71 Z740 71),(R Z6064 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1654 u128 128),Z6895,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2766 u118 118),(R Z7522 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩,(R (R Z4917 u20 20) u84 84)⟩,⟨⟨Z1023,Z6316,Z1023,Z1023⟩,⟨Z1888,Z7035,Z1888,Z1888⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7651 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z5107 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35314 ok35314)
