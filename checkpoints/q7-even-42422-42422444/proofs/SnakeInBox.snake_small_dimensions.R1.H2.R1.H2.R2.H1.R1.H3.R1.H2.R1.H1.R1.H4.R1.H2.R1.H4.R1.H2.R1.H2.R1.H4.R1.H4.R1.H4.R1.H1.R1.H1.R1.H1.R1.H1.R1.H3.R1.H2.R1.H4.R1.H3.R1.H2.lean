import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s18159 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7969849208440028119066) (lf 57349) (lf 57349)) (lf 1351139264859291660) (lf 135255904018598) (lf 9060401206)) (node (lf 1302667) (lf 11585104749883086422042) (lf 7986798647) (lf 123157785034792)) (node (lf 12416458903) (lf 1630345) (lf 3277083) (lf 136354475212886)) (node (lf 12819112095) (lf 104576584825608357357961290) (lf 3178833) (lf 828747003226963980))) (node (node (node (lf 872488965) (lf 909828290939273254) (lf 872488965) (lf 872488965)) (lf 4228243499) (lf 1648386740300070990) (lf 1035947767908483083)) (node (lf 5435957257) (lf 12684992669) (lf 1711434936395595868) (lf 15032827956)) (node (lf 972878685320413320) (lf 5436465227) (lf 3309863) (lf 5682263782215928414216)) (node (lf 12953329823) (lf 6241869909) (lf 3211615) (lf 7010555458514021908492))) (node (node (node (lf 1188972292932182022) (lf 972870984980430890) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 35737416622121) (lf 16040911023) (lf 1144000075715215388)) (node (lf 1543675923) (lf 864796144299262110) (lf 3187075) (lf 105558888153142)) (node (lf 8043618172539877081226) (lf 16040714443) (lf 3506485) (lf 7010528434717234380808)) (node (lf 1417379) (lf 140202833862875) (lf 3391859) (lf 7010483405318030360596))) (node (node (node (lf 85771571798154) (lf 999917876880851032) (lf 85771571798154) (lf 85771571798154)) (lf 12550824099) (lf 111830139851395718072385586) (lf 1117015863360159772)) (node (lf 10182981046450943836164) (lf 106115557171377) (lf 3162383) (lf 1117015865373425722)) (node (lf 8117288054694580748428) (lf 12544308438262711230546) (lf 3350935) (lf 5682263784414951669772)) (node (lf 57727649128457) (lf 123709622460577) (lf 3359103) (lf 7969786155846221561878)))) (node (node (node (node (lf 548869) (lf 828753601639006240) (lf 548869) (lf 548869)) (lf 12684992683) (lf 66527500754985) (lf 1035930175722176523)) (node (lf 1695879) (lf 105015911211163) (lf 139654621749478) (lf 1144019866924613672)) (node (lf 12416458901) (lf 1777873) (lf 3440925) (lf 9150621008329054142554)) (node (lf 14966579355) (lf 122610379350171) (lf 3342673) (lf 7969687071156861091852))) (node (node (node (lf 188423) (lf 101166210678822) (lf 188423) (lf 188423)) (lf 7449600047) (lf 13503584176538181550126) (lf 139653010219134)) (node (lf 9731940489) (lf 69823350956087) (lf 69826438225983) (lf 136347495596084)) (node (lf 85231410240267290920763402) (lf 5302214727) (lf 3244331) (lf 666607518621007880)) (node (lf 15100813469) (lf 6241820701) (lf 3342687) (lf 7305766414088694906892))) (node (node (node (lf 221195) (lf 7969849220534656024624) (lf 221195) (lf 221195)) (lf 11215908654132681310224) (lf 140203773452463) (lf 1144000075715231772)) (node (lf 10403094675) (lf 1144019871287591070) (lf 3547567) (lf 139646433148982)) (node (lf 15944730714125) (lf 1712209) (lf 3424567) (lf 7969786148149640167432)) (node (lf 56628540203047) (lf 140202699612319) (lf 3424633) (lf 6494001592850987663380))) (node (node (node (lf 385041) (lf 972881980096708670) (lf 385041) (lf 385041)) (lf 1387172460461703188) (lf 16510501042) (lf 123156845396008)) (node (lf 47832447049751) (lf 869299194036617376) (lf 3293455) (lf 8486484164185122619456)) (node (lf 2214846491) (lf 52232775721031) (lf 3522881) (lf 6493920523659648335884)) (node (lf 10994520702001000833034) (lf 1013431976446263456) (lf 3539327) (lf 8191210135125922136086)))) (node (node (node (node (lf 286739) (lf 792721502327144480) (lf 286739) (lf 286739)) (lf 103915728511117) (lf 16040681643) (lf 1035933474257109003)) (node (lf 7600842271574581133446) (lf 855787295844155546) (lf 136905775325369) (lf 136354475212840)) (node (lf 14563942537) (lf 1663051) (lf 3211553) (lf 101166210834470)) (node (lf 8191210140627843104918) (lf 122610245066907) (lf 3539285) (lf 7305631306099873546252))) (node (node (node (lf 1237127) (lf 8191210143922015158310) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 1958063) (lf 85765396955164)) (node (lf 10805715081) (lf 96111964126363120197550110) (lf 140204310388959) (lf 126458870415412)) (node (lf 120407194837147) (lf 7449731143) (lf 3178801) (lf 5903651732698609958920)) (node (lf 8265006124671624773776) (lf 15101304989) (lf 3162479) (lf 6125012668180596998164))) (node (node (node (lf 1269899) (lf 999895881279586352) (lf 1269899) (lf 1269899)) (lf 12953460909) (lf 15973613744) (lf 9371783744745506291740)) (node (lf 12013723795) (lf 175926223028272) (lf 3227913) (lf 864793388808405050)) (node (lf 88521223397525) (lf 1843409) (lf 3440955) (lf 7305766411889671651336)) (node (lf 88859811120685952352403462) (lf 9371954918371161129118) (lf 3187075) (lf 855785094202769428))) (node (node (lf 647199) (lf 11437512780695877238806) (lf 2023543) (lf 102258474139688)) (node (lf 84023517546408279781031942) (lf 12027664488512300269574) (lf 3211543) (lf 123159932780628)) (node (lf 2080595991) (lf 47834326425623) (lf 3227975) (lf 7453151215494289850380)) (node (lf 12550774955) (lf 61029942616135) (lf 9060139048) (lf 6125039693076896153626)))) (node (node (node (node (lf 1204359) (lf 7305703377987562766374) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 15973564586) (lf 15033491542)) (node (lf 3288473613) (lf 12685107373) (lf 1040507) (lf 123156845723692)) (node (lf 972865490509791368) (lf 5436432397) (lf 3162407) (lf 6124949611188743929864)) (node (lf 10625612834976808796176) (lf 999920078253801626) (lf 3473755) (lf 828753600296828940))) (node (node (node (lf 9740061023700435124228) (lf 8191327237512327004198) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226791) (lf 17114718415) (lf 1144000075715117084)) (node (lf 14027071633) (lf 140200686117039) (lf 140204243271870) (lf 1144040757645852724)) (node (lf 120409073901723) (lf 14966989007) (lf 3375413) (lf 828753600028393480)) (node (lf 1400995) (lf 12913148743045081579550) (lf 3309935) (lf 7674539170375017906196))) (node (node (node (lf 3020136461) (lf 999903583229689918) (lf 3020136461) (lf 3020136461)) (lf 3691421747) (lf 974899) (lf 123155771981852)) (node (lf 7748434236364146507923) (lf 106115691421857) (lf 3195149) (lf 1144016568389910586)) (node (lf 86322065875085) (lf 5839167571) (lf 3162431) (lf 891787499989942280)) (node (lf 126455515504774) (lf 123710025179345) (lf 3416479) (lf 8191048005539336503318))) (node (node (lf 1187975) (lf 34638576050203) (lf 8121147447) (lf 15032827944)) (node (lf 10134659209) (lf 15503843527) (lf 3326231) (lf 1117019159478976596)) (node (lf 6375596055) (lf 1843417) (lf 3162443) (lf 666609717644263436)) (node (lf 1417261) (lf 135805726941383) (lf 1035922479140667403) (lf 7674566195271317061658))))) (node (node (node (node (node (lf 90117) (lf 8191210137324945391642) (lf 90117) (lf 90117)) (lf 11879686315) (lf 130857387475110) (lf 15033491510)) (node (lf 1695883) (lf 105016045559963) (lf 17114800375) (lf 1144016568389681192)) (node (lf 14563942551) (lf 14564335815) (lf 3293467) (lf 1035951074228093018)) (node (lf 14966595743) (lf 104576584816600607743361050) (lf 3244369) (lf 7010456379322219577356))) (node (node (node (lf 1409359877) (lf 936849888703545382) (lf 1409359877) (lf 1409359877)) (lf 7449468971) (lf 1648378493358686254) (lf 126458870685798)) (node (lf 3288604689) (lf 1564735) (lf 1810621) (lf 123157785034804)) (node (lf 1269787) (lf 5436465223) (lf 3326247) (lf 5903624711100845686792)) (node (lf 15100813471) (lf 761947) (lf 3244383) (lf 792710507210866700))) (node (node (node (lf 1187977) (lf 999892582744703018) (lf 1187977) (lf 1187977)) (lf 35737416605737) (lf 17114718415) (lf 837755296490635292)) (node (lf 1812111379) (lf 1144019871287689390) (lf 3252619) (lf 981890277923356726)) (node (lf 1286173) (lf 14966972615) (lf 3522869) (lf 828759097586614280)) (node (lf 1409186) (lf 123710025195679) (lf 3252619) (lf 7305631310497920057364))) (node (node (node (lf 94567664820362) (lf 7969885257028256448574) (lf 94567664820362) (lf 94567664820362)) (lf 12550824083) (lf 2023635) (lf 1144037461124431900)) (node (lf 10537312403) (lf 106115557105825) (lf 3211535) (lf 1144037463137697850)) (node (lf 8117414155484147122316) (lf 102762974726248130400632852) (lf 3375425) (lf 5903624713299868942348)) (node (lf 1400875) (lf 1013431976714764496) (lf 3383707) (lf 855785094336987158)))) (node (node (node (node (lf 155659) (lf 747685506053357600) (lf 155659) (lf 155659)) (lf 11611234445) (lf 197919140266024) (lf 105562176667712)) (node (lf 1433759) (lf 102816351084699) (lf 2039929) (lf 15033073704)) (node (lf 14563942549) (lf 1712265) (lf 3490077) (lf 1117019166458445926)) (node (lf 12819095703) (lf 121510733439179) (lf 3391829) (lf 6125039685380314759180))) (node (node (node (lf 319495) (lf 1071957877524906022) (lf 319495) (lf 319495)) (lf 11879702699) (lf 1958119) (lf 1117019159478976523)) (node (lf 10805715085) (lf 34638576148527) (lf 14093884496544902529118) (lf 15033090100)) (node (lf 85232590831888008332066826) (lf 6375989323) (lf 3309867) (lf 7305586267904576503816)) (node (lf 123705863938193) (lf 761885) (lf 3514795) (lf 7969849200743446724620))) (node (node (node (lf 352267) (lf 855780693203468336) (lf 352267) (lf 352267)) (lf 11879702701) (lf 16040730801) (lf 7084387479601361141788)) (node (lf 12013707411) (lf 1144019321196232862) (lf 3383707) (lf 136354475212854)) (node (lf 18143888187405) (lf 184723389923344) (lf 3522871) (lf 8191147077034557440008)) (node (lf 88858040197222780681601030) (lf 1144037465621479630) (lf 3449251) (lf 828753600833699860))) (node (node (node (lf 647185) (lf 999907975907491910) (lf 647185) (lf 647185)) (lf 34638307581975) (lf 991349) (lf 5771788328)) (node (lf 10256632915856606773254) (lf 869298094524989600) (lf 3326223) (lf 9150566950839874437184)) (node (lf 2214846487) (lf 52232775720983) (lf 3547567) (lf 828743704692031500)) (node (lf 10994520702000933650442) (lf 1013430876934635680) (lf 9060024331) (lf 8191246163922941165590)))) (node (node (node (node (lf 548883) (lf 828755801064947750) (lf 548883) (lf 548883)) (lf 846773498580123788) (lf 1949898) (lf 15033491540)) (node (lf 1187857) (lf 846779546229620890) (lf 16712122584) (lf 139653010145320)) (node (lf 14564139169) (lf 12175256455500754599946) (lf 3244321) (lf 5460866824533992112136)) (node (lf 1318945) (lf 122610245001371) (lf 3359067) (lf 7674566187574735667212))) (node (node (node (lf 1368199) (lf 855775195645329446) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 17114718439) (lf 85765531172892)) (node (lf 11879456905) (lf 96114251522628260181950494) (lf 140204310388927) (lf 136354475212852)) (node (lf 120407060603027) (lf 7449862223) (lf 3211569) (lf 6125039683181291503624)) (node (lf 1335331) (lf 123160135155868) (lf 3244399) (lf 828747003763834900))) (node (node (node (lf 1400971) (lf 891817192172601406) (lf 1400971) (lf 1400971)) (lf 11879686289) (lf 15973613744) (lf 1008911880116764700)) (node (lf 14161207443) (lf 175926223028256) (lf 3260681) (lf 1008911882130030650)) (node (lf 88521223397517) (lf 15101206673) (lf 3473723) (lf 7969849198544423469064)) (node (lf 95668720124038) (lf 1144037465621381278) (lf 3219847) (lf 7969849205141493235732))) (node (node (lf 647215) (lf 16711688377) (lf 8523817079) (lf 105557411676200)) (node (lf 10671546515) (lf 12027736546106338197510) (lf 3227927) (lf 126458870415444)) (node (lf 4228112411) (lf 52232641372183) (lf 3260743) (lf 7674512144379207122956)) (node (lf 102816082649251) (lf 61029942616103) (lf 9060401192) (lf 828750302701420570)))) (node (node (node (node (lf 1204363) (lf 8191147093527231856678) (lf 1204363) (lf 1204363)) (lf 4228259887) (lf 892973) (lf 126452897726550)) (node (lf 5435957261) (lf 12685107357) (lf 1007707) (lf 8486484153190006341676)) (node (lf 972878685320429716) (lf 6241787917) (lf 3211559) (lf 6493884492663606050824)) (node (lf 1297071879269629968) (lf 990912328639266970) (lf 3490139) (lf 7010510422517748121612))) (node (node (node (lf 1188959098322862084) (lf 999890383721447462) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040452263) (lf 17114718383) (lf 8486276978811053899804)) (node (lf 14027202705) (lf 140200686117023) (lf 140204243140798) (lf 102260353220662)) (node (lf 120409073868947) (lf 16040730831) (lf 3391797) (lf 7010510420318724866056)) (node (lf 1466531) (lf 12913288357382577569822) (lf 3342703) (lf 7969687075554907602964))) (node (node (node (lf 80999653353768227677749252) (lf 104465953521726) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 3959857203) (lf 1007699) (lf 123155771998236)) (node (lf 1220629) (lf 106115691389105) (lf 3244301) (lf 8486484160886587736122)) (node (lf 103914654638221) (lf 6107603027) (lf 3244351) (lf 8191327221019652587528)) (node (lf 26940786663433) (lf 123710025179297) (lf 3441021) (lf 828753600967917590))) (node (node (lf 1302673) (lf 11585104751532957909034) (lf 8523800679) (lf 139646432886824)) (node (lf 12416376981) (lf 126457663250566) (lf 3162395) (lf 1144050653250650196)) (node (lf 6375858207) (lf 2040025) (lf 3195211) (lf 8781316788803793485836)) (node (lf 26941055131661) (lf 131407143297191) (lf 15032811527) (lf 7969714100451206758426))))) (node (node (node (node (node (lf 155653) (lf 972862188887408666) (lf 155653) (lf 155653)) (lf 103915728511147) (lf 1108016365720617126) (lf 126450682740747)) (node (lf 1302663) (lf 105015911276715) (lf 16712130791) (lf 981890277923356712)) (node (lf 12416376969) (lf 14027382921) (lf 3326235) (lf 1117015867520909402)) (node (lf 10671579287) (lf 104576584825607806998102042) (lf 3260753) (lf 7305604284502109274124))) (node (node (node (lf 1409392645) (lf 972878685722574886) (lf 1409392645) (lf 1409392645)) (lf 4228243495) (lf 1648386740299874350) (lf 126458870415371)) (node (lf 5436088337) (lf 35738356244535) (lf 1802428) (lf 123158187737140)) (node (lf 50031738724379) (lf 6376005711) (lf 3162411) (lf 6124985639985762959368)) (node (lf 10805813393) (lf 6241869853) (lf 3277151) (lf 855785093665898508))) (node (node (node (lf 1138699) (lf 855785096081817648) (lf 1138699) (lf 1138699)) (lf 91880723694654925561987088) (lf 17114718383) (lf 864776894657511452)) (node (lf 1812127763) (lf 1144019871287689374) (lf 3285391) (lf 123158187737142)) (node (lf 18143888236565) (lf 16040714439) (lf 3359031) (lf 7010555456314998652936)) (node (lf 56628003282983) (lf 140202833862863) (lf 3375481) (lf 7674566191972782178324))) (node (node (node (lf 774704907479523466) (lf 8191246185913173721150) (lf 774704907479523466) (lf 774704907479523466)) (lf 102266595197074) (lf 2023603) (lf 9150620974244193681436)) (node (lf 10470203538) (lf 869299194305118384) (lf 3244303) (lf 123158187900992)) (node (lf 8117414157133615890572) (lf 12544308438262509879316) (lf 3408193) (lf 6124985642184786214924)) (node (lf 90067113590792198824411146) (lf 1013431976714764448) (lf 3441023) (lf 999900282413105174)))) (node (node (node (node (lf 286731) (lf 7969759139746015428640) (lf 286731) (lf 286731)) (lf 12685025453) (lf 1621361843598311464) (lf 123158188318784)) (node (lf 1695903) (lf 855787295844221098) (lf 1693419988264583272) (lf 15033090088)) (node (lf 14563844233) (lf 1777801) (lf 3522845) (lf 855760903269236748)) (node (lf 14966579351) (lf 121510733373595) (lf 3424597) (lf 828750301761896460))) (node (node (node (lf 581639) (lf 7305766428382346068006) (lf 581639) (lf 581639)) (lf 11879702695) (lf 2089199) (lf 1117019160754192486)) (node (lf 11879456909) (lf 69823216705591) (lf 14093884496544902529086) (lf 1035947767908483124)) (node (lf 85232590957989897410068490) (lf 7449731147) (lf 3440941) (lf 7969669054559328321544)) (node (lf 123708011454621) (lf 15101305051) (lf 3309929) (lf 855760901994168332))) (node (node (node (lf 614411) (lf 891809490222497840) (lf 614411) (lf 614411)) (lf 12953460911) (lf 1949904) (lf 1008908581581832220)) (node (lf 14161191059) (lf 1581121) (lf 3178761) (lf 139653010145334)) (node (lf 10478164982626875817996) (lf 15101206735) (lf 3359035) (lf 855785093397463048)) (node (lf 88859811084653856798556166) (lf 1008928926708908190) (lf 3506553) (lf 747678908983590932))) (node (node (node (lf 385035) (lf 999917871512141912) (lf 385035) (lf 385035)) (lf 11437512784544503578662) (lf 958549) (lf 119852807651368)) (node (lf 10256777031044682629126) (lf 5033746499) (lf 3195157) (lf 1117015865776078912)) (node (lf 4228128799) (lf 65426915254343) (lf 3162439) (lf 7010429357724455305228)) (node (lf 11745468587) (lf 6913024035) (lf 126452897726475) (lf 8191327228716233981974)))) (node (node (node (node (lf 548899) (lf 828759099599880230) (lf 548899) (lf 548899)) (lf 1433647) (lf 1949866) (lf 15033524308)) (node (lf 1140957193) (lf 855786745484361882) (lf 136905708208312) (lf 123156845461548)) (node (lf 14564139145) (lf 14698537163) (lf 3277089) (lf 5682227753418909384712)) (node (lf 10625612834976808796176) (lf 120410684874907) (lf 3391835) (lf 7969714092754625363980))) (node (node (node (lf 1630343) (lf 8191246172719034187814) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 16040911055) (lf 864776894657396764)) (node (lf 14026940553) (lf 106115691405487) (lf 140203773386943) (lf 139653010145332)) (node (lf 120409073885339) (lf 14027448523) (lf 3244337) (lf 6493974564656153624584)) (node (lf 2886000675) (lf 1826911) (lf 3260783) (lf 7010456383720266088468))) (node (node (node (lf 1663115) (lf 936853188446388286) (lf 1663115) (lf 1663115)) (lf 12953460881) (lf 1704112) (lf 9150449837458353291292)) (node (lf 12013756563) (lf 106115691421881) (lf 3293449) (lf 123157785247802)) (node (lf 103914654638235) (lf 1712273) (lf 3506491) (lf 855758702970912776)) (node (lf 1035923583015338118) (lf 1144036915530023070) (lf 3375485) (lf 972858890352525332))) (node (node (lf 81605370723245044590002182) (lf 16644571321) (lf 8121147495) (lf 5771804712)) (node (lf 86871553228934) (lf 12027736550504854511622) (lf 3277079) (lf 136354475212884)) (node (lf 6375596059) (lf 1777753) (lf 3293511) (lf 7969660049559096819724)) (node (lf 12550758563) (lf 57731273252903) (lf 15033491496) (lf 7010483408616565243930)))) (node (node (node (node (lf 1335443) (lf 855785095410728998) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 1957999) (lf 126450683002891)) (node (lf 2214731785) (lf 12953559213) (lf 1007675) (lf 1117015864433901612)) (node (lf 972878684649324680) (lf 7315529741) (lf 3227943) (lf 7010393326728413020168)) (node (lf 10805829789) (lf 999919527894007962) (lf 3539291) (lf 747674510937079820))) (node (node (node (lf 9740061023700435124228) (lf 855785095679164458) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040583343) (lf 17114718439) (lf 9371720694350722990108)) (node (lf 7674638256168252833928) (lf 140200551866543) (lf 140203706269886) (lf 981886979388424246)) (node (lf 6862900449933387776138) (lf 13893198023) (lf 3424565) (lf 7305658325498614562824)) (node (lf 11476983971) (lf 105785658223678075989245982) (lf 3482023) (lf 6125039689778361270292))) (node (node (node (lf 95118293082253) (lf 999907981276201030) (lf 95118293082253) (lf 95118293082253)) (lf 3557187619) (lf 1007667) (lf 1116978477548617756)) (node (lf 46732801187861) (lf 106115691389089) (lf 3260685) (lf 9150566947541339553850)) (node (lf 121506840682637) (lf 6107619411) (lf 3277119) (lf 999873891047030792)) (node (lf 57727649128487) (lf 123710025113761) (lf 3506557) (lf 7010510428015306260502))) (node (node (lf 1433745) (lf 11585104751532957909018) (lf 8523800663) (lf 864793387331960872)) (node (lf 14563860629) (lf 1712327) (lf 3195163) (lf 123159932780630)) (node (lf 10805829787) (lf 1794139) (lf 3244363) (lf 6125012663782550487052)) (node (lf 1351139265060642858) (lf 135805189808295) (lf 15033524276) (lf 828753601236353050))))) (node (node (node (node (node (lf 286725) (lf 6494001599448057430048) (lf 286725) (lf 286725)) (lf 97318390292621) (lf 1108016365720617126) (lf 123157785698362)) (node (lf 1433735) (lf 105015911276699) (lf 17114783975) (lf 123158187737128)) (node (lf 10805747849) (lf 14564253833) (lf 3375389) (lf 1144037465285181530)) (node (lf 12819095707) (lf 122610379350219) (lf 3293521) (lf 7674539165976971395084))) (node (node (node (lf 73735) (lf 999900283486847014) (lf 73735) (lf 73735)) (lf 7449468967) (lf 13503584176538181550126) (lf 136354475335800)) (node (lf 5436219409) (lf 69823350956091) (lf 2089087) (lf 15033073716)) (node (lf 50031738740763) (lf 7449747535) (lf 3195179) (lf 6493920521460625080328)) (node (lf 12953329821) (lf 761941) (lf 3318163) (lf 936849886958714892))) (node (node (node (lf 106507) (lf 101166881767472) (lf 106507) (lf 106507)) (lf 11215908654132681342992) (lf 140203773452495) (lf 123155771736092)) (node (lf 10134659219) (lf 9371810785588751483038) (lf 3318163) (lf 15033073718)) (node (lf 18143888236557) (lf 16040845519) (lf 3408183) (lf 7305703361494888349704)) (node (lf 56628540153895) (lf 140202833862815) (lf 3408249) (lf 7969714097152671875092))) (node (node (node (lf 253969) (lf 8191327250706466537534) (lf 253969) (lf 253969)) (lf 169332575739954) (lf 1728691) (lf 9372062967922403770396)) (node (lf 1237015) (lf 869299194305052832) (lf 3260687) (lf 1144019866924793920)) (node (lf 1302559) (lf 48934106587207) (lf 3440961) (lf 6272559594774731063308)) (node (lf 10994466657705893576714) (lf 1013431976714698912) (lf 3506559) (lf 7305766419586253045782)))) (node (node (node (node (lf 548875) (lf 7969786161343779700768) (lf 548875) (lf 548875)) (lf 11879686285) (lf 197920146923560) (lf 123158187737099)) (node (lf 1695919) (lf 855787295844221082) (lf 1693419988264583256) (lf 1035947767908483112)) (node (lf 12416458889) (lf 118761216065672) (lf 3178785) (lf 101166210785318)) (node (lf 14966841503) (lf 122610245066955) (lf 3490133) (lf 7010483400919983849484))) (node (node (node (lf 1122439) (lf 7969849215037097885734) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 1958095) (lf 1144040757645852683)) (node (lf 14026940557) (lf 69823216705567) (lf 14093884496544902398014) (lf 1117012562409111604)) (node (lf 87421711769747) (lf 6375989319) (lf 3457325) (lf 8191029983444245594120)) (node (lf 15100813457) (lf 14832853149) (lf 3342697) (lf 972854492306014220))) (node (node (node (lf 1155211) (lf 972874283515314224) (lf 1155211) (lf 1155211)) (lf 106114751766673) (lf 1949872) (lf 9150422815860589019164)) (node (lf 10403111059) (lf 35738356162593) (lf 3211529) (lf 1117019159478976566)) (node (lf 10478164980977407000588) (lf 1712335) (lf 3391803) (lf 101164197412872)) (node (lf 88859811120685952419553286) (lf 1144037465621479582) (lf 3539321) (lf 792714905257377812))) (node (node (lf 385055) (lf 11437512784544503578646) (lf 958517) (lf 15032811560)) (node (lf 10256777044239291965446) (lf 1630279) (lf 3162391) (lf 1144037463540351040)) (node (lf 6375612447) (lf 48934106488855) (lf 3211591) (lf 7305577262904345001996)) (node (lf 11611234467) (lf 1892455) (lf 1035913683047514123) (lf 999881587628425238)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7010555472807673069606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3288719403) (lf 1654954) (lf 126450682986507)) (node (lf 2214731789) (lf 12953559227) (lf 16711876792) (lf 9371783753541599313964)) (node (lf 828750302433935496) (lf 119860593516682) (lf 3326241) (lf 5903588682303826657288)) (node (lf 1297054836638056464) (lf 999920078253867162) (lf 3440987) (lf 6494001588452941152268))) (node (node (node (lf 1122313) (lf 891803992664358950) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 16040911023) (lf 123155771621404)) (node (lf 11879587985) (lf 106115691405471) (lf 140204243271902) (lf 1117019159478976564)) (node (lf 120407194820755) (lf 14027448519) (lf 3309873) (lf 720650714149552136)) (node (lf 1368227) (lf 69825364451415) (lf 3285391) (lf 7305604288900155785236))) (node (node (node (lf 1155085) (lf 972881985465417790) (lf 1155085) (lf 1155085)) (lf 864788446912544912) (lf 1007735) (lf 9371810766343270563868)) (node (lf 14161240211) (lf 106115691421873) (lf 3326217) (lf 123157785264186)) (node (lf 121506840682651) (lf 15101206673) (lf 3522875) (lf 8191246156226359771144)) (node (lf 126455045701766) (lf 123710025212113) (lf 3391869) (lf 7010456384819777716246))) (node (node (lf 1187979) (lf 1531963) (lf 8121147479) (lf 119852807667752)) (node (lf 10805764245) (lf 98531217821735768159698950) (lf 3293463) (lf 139653010145364)) (node (lf 4228112407) (lf 66526426882133) (lf 3342663) (lf 8191020978444014092300)) (node (lf 6862972516324592599178) (lf 61029808136231) (lf 126452897726504) (lf 7305631313796454940698)))) (node (node (node (node (lf 89070240874630) (lf 891813892429758502) (lf 89070240874630) (lf 89070240874630)) (lf 3154468903) (lf 69826438291535) (lf 139647037456470)) (node (lf 3288473609) (lf 12953559197) (lf 893021) (lf 119852807667764)) (node (lf 972878685320429704) (lf 1695823) (lf 3260711) (lf 630578721601978376)) (node (lf 123705863954589) (lf 1810525) (lf 3162463) (lf 7010528436916257636364))) (node (node (node (lf 1188972292462395396) (lf 855777394668585002) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 1450033) (lf 16040911055) (lf 1116978477548339228)) (node (lf 1204243) (lf 140200551866527) (lf 3162371) (lf 123157785034806)) (node (lf 8043492070650799079562) (lf 14966972619) (lf 3473717) (lf 8191102041038283653128)) (node (lf 12013887651) (lf 123710025195727) (lf 3359091) (lf 828750302298767380))) (node (node (node (lf 774704907479523466) (lf 1071965575314260038) (lf 774704907479523466) (lf 774704907479523466)) (lf 3959873587) (lf 679987) (lf 1008926173768138780)) (node (lf 10182836931262867980292) (lf 106115691323553) (lf 3293453) (lf 1035951072080609338)) (node (lf 6936696433977169445004) (lf 14698569875) (lf 3309887) (lf 5534689831825006821388)) (node (lf 57727112241161) (lf 123709890896033) (lf 3539325) (lf 8191102048734865047574))) (node (node (lf 1695889) (lf 11585104751532957843482) (lf 8523800631) (lf 981886979388424232)) (node (lf 10805764233) (lf 1777863) (lf 3244315) (lf 126458870415446)) (node (lf 10805829783) (lf 52232909840411) (lf 3342667) (lf 6272586616372495335436)) (node (lf 11068532859376786292748) (lf 135255904018630) (lf 126450682724363) (lf 855785094605422618))))))
set_option maxRecDepth 524288 in
private def p18159 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a60248128839700ac0e541e78096079a095c049025504b6024812c85e700b4179405b808e016a178c02d05e10bde01682f685eb00b417a41d1805607420e6c02b0399073e01581ce81e300a407840ed805203b2077c02901dd03ae01480ea84d311bc134436588da0d921b1c46d06c5099e237826683d7012c0f54313809a0c4a246c46b091912ae24c84aa84f7127413d438389360e0a140c49d050109fe24e827e86c311b41b044ad893212b20f4c04b03d115262e58548897f176425f45ab8ba2241a00bc5d1002d15e62e885b08ad717442bc45698ad615a22abc56b0aad150e2b585428a1b15ac286459b8b56166a2c7c5ab0b1d142e2d5850a88c3178c23045618ac216ea2d7c5610b5d16a62b085a88b1315842c445a78b4e16e22d6c5a70b5916962db85a48a2b16dc28a44a18bbe12822dfc5dd094112fe2eb84a088c316fc2304017897e005a49cc27902e6088415849238056248a463c0c50052231a297c1690a5d074e01981d291d711bc475489f80a6227a18bc055062d075e01981d683ab00cc0ea41d9806607620fbc05303ed03d601880f480cb013c032487380a221ca09fc051027d04f6028813c8b87121424945bd847a23a2297c0490186051409444d18b7a14ba0b0c4d10b8614d445c415f82c2128c0af48f982e600ac13588f891170f744454247859e091a17dc03505f524de1ed890383060f4a2afc42d097914c62d3855e8a3b08940158173120614742984935844a05cc13c85310566147628e85c30ab515fe2b0857e89f7174427d493380a20624496493182fe0242293c07b00fe0f52273c52703d501d62738074925f02ec19b8090925b02ec325c3390121190e32182a90c9524ae16781949253012c46d49278ada13322b7c4fd0add249617683129247087c29849218b020d2a2e9c56f0af7174c2bd491f80a608ac04844e1804e00f603a84e10ba2133401e80071165234e12980908ae301d446980ec89cb01d427084e50ba2170c266857100760024178491d806608b4048491b82e6012448d490f804e243a290c26b0a41246e062891984d6236a48bc8e10a51242604f832912112456190802705da0bca489c02705e5244604f832f07ea2422487c009007513ae2758074921b12a4159490b804e03b2484c1e10987009c261490789c201d2459c8b3039917062ec85c108c119c61538670920b0944173490384f20ac2480c8e10a69235e04e81db0432148245cc2cf0491148601388d70b4e14840e58011000e22e246bc02709aa13dc46b455d8b6e1572460c0751182066a295c5a70a5515de2b0857691ff06e40e144e389c601d2442c0750696221427048fd8462113247dc2510425136e013809500b600ec47084da91f3031407541e584f207922f0c0330bc123de02581e491df11ac47748f5854e0b422a7c5d90a9d23ce1ba83e489bf14ac2d384de80bf013c056820f00bd074e11681d291e312842e385d90bad22c603a88b10075178611685e091df11cc24645958bb216522e4c5cb0b9113a6274807491db0d441f5458b8bb2162a456c46f04b609a22a6c2d1115a1532475c25b04cd23a619d809084fb11bc12d827c9187079c293c0751186149a292c5d10a49239e0da83f703a123962e1851c91c7144c470c5c309a1236e014807511a603c213ec2670bb609f226cc5e30a99018e02780628997174c26c44af899612ba468c04b005606d446d81e70a3614662e98526898f00ac46d44c18a32148426084c7099a15d446848df89ca01d2261c07509c2139426084c3099a15c4468c8d1007923762e1857091b706d40e648d985da0dcc17b48d78072001407548d580aa0cd404844c5898a01d2279c5c309e5234e27985c309c9131626284e68a6f131c29b48d180120bca277c5d109dd233e01c88cd80ea22c645884cc919708e4464c03303a514062db850089eb15b428744c5898a13d40754061809e018245bc8b70a31231e0b880ea918b174428c44fd8ba613f22b6c5d10ad9230e2e984e2918322c428748bf80f6095a45ec07509c213042878196917713d42db851e917303ac01c84ef116f174426644ed8ba613b245ac4c70a4122ce2908075098e13a20a0c051028114c60da81ca8283033c0a04245848a01d429888b18ba213822f0c1b703a5175625684cb8bc2132c2ea84a090ef01440a042c588e621da161c2c501160b0a2a5c43309711326264854a8bb7176c2a6453b8bb214ea457c891003d22b62658562915711fc25745458bc61512454c37b0925229e2f085db8bc614e229ec4a10bb614f2247c46b091d16362e5858c8aab166c2d585548b27178c2c948a5816e095a451c5cb0a79093612a824d0121228614f84a4913f08d40fb489d88fe0aa4136489b85320a4a2acc5d10ab1226614e84a480030024002800106460dbc17880ed112f15cc44ac5b709e9224e0c680f48bb7172c2ed4891837611a2447c44d08aa08c4446c3470121222e19c888983060f322cfc5d10b3d221e2418494910b17442c0488180aa0cf418b43df87be12921e7c05511010f2e1e7808d0795220e0c183dd06720f42440c335062d21fe25082d10bae17642b2487d854212921c0c38110f712842c985e30ba90d361a6887986a6024243bc48d095a171443ac5e30bc121ce06b813e90e311ac23c848e90df127412f82a504f5) (ReplayFast.packedGroup 6 0x15560df84688aa7012c10b84e88a1b0ca417682f70ba60c4a285c32d05da0fdc17b450987ee0bd2283c0c506c5137e0f08828897f08940bd88de897b02b410380628973061c144813c895711ec256448f816e11ce0c08090887702dc21cc18301210f9e115820307c706e40fb43d793060bc21e3c0b901561dca1e2c1fb00b6137c47b43c182e2031409443a5845e095a1c2c053046a02421c1c0c1018a1d821b1c0290ae10d7619883f105e50a060c280cf01e908160c38289046a0b020a7c289113d0536064813c808b185c3128363029a17bc0248047008a1674286814e808b08142f68045133a08061d288ec829b18941d882010c4205343178049009a18741ae83b7094a18141c285550c210816102837b0c550806100827f875e1292100c049008e012c150829b0bf217fc304825b0502154c268841b0401092e2c785be840b092c2e385950c4a26742a78205075609fa102c24b0b8e08142ca8625133a1292102c54f029a18bc2358499040a265c25f414f9316053a125c62504960f0430b83a7070617bc0d488ec87830534317847313490e0e1258382874b24f41a880b707c6060c4474383829a18bc235849911da0e0c283850b09b216fc20d85f9040a1292125c39f076226742f7859d0b3614342f3824b06ea0e0c0a6862f08e60d4422683e9083a0ed4255426f84b20aa413743838092011c4cf4363874e185a129c37704a60d8a13fc5ef04fe265215ec29b094909fe024804b131d094e2c785cd091d092e0a6862f033f11cc247414d8c4a053431083ad0782067c2ce85570092012c1c1855f085a0e5c151827f0c120a2420a42058092012c14c8990829b10b40a641ff8496234a0a6c625029a0f1c0cf849b0bda01141d183a503fe120c252862b08d621ec20d85f9082a07b4102887908a107fe25c82a30c4a0f141e3819f0b3216742ab84d10bda01140248047009609fc30482bd10f202442288253047e07fa1d2c6250c3a0f141e3819f0b3213442cb85c90bda0114023804b07ae185c228823f074a12e4117809104a607fe2fc841b03fd0e9624186050c560ddc438414d833e165c0a6839f0c2e0d6c21684b70906187431583770b190536216819f0b3a155c28685970b9218940248047096e12f424182a3094a181431589930bde0e940a68871032623ca0cfc6251342067c1c1c4631335067e024804d0c2e06ac0cf862083570e841c1419f835617bc31289a1133a17b402283970262067c4d184b6833f10ec21c8091033e0d5c1f341ab8c4a0d44312899d1342185c1d48049008e0f9c1f1819306ea05340d5850909761724241860510e218aa4cdc42d096d06ae1518625133a268430b83a9133618841cb8049008e012c252814d0506141c30484d904fd067e0d5819f012126961ba848e8c230a7c14d89930c220a9430449a3890618ac238862513422674216855f094a1054151829f053608d44c982c10aa2067c2e488f3091d2686024804d076a0f04310861d06ba0e124cfc1930299266e024804d13352676024804d073e0eb4310899b8706185a4ccc1f10829265e20d85f888af128422b848e932b129414d860893270124025829b04fe18224c8c609131f17fc4c6c25b050123c6478848e931703742ff458d8b1a0d8243cc33910f10e0e1ad8382900700ac2ba88dd116a237c00681cc8fb3013c05580908faf1f5c0b8898a8faf1f643eb817910051f660bb817302f61f624afc0b912bd262e0ba81730fd121ce179892700710e461a1817d10e60e440d583cc9313060c05c864a912f00a41b985d9112e03c24c3c21b059e0ac24c2c3b102c9260e493803a93030614067813c90e70e44439497f87e2108a4bec37907d125ee0bb826b01d5244604f81db043e06d44884979819205f40a8813c9213087c0da890892ef0df41e6497586720f4a1fcc3f908d1139e025822104f2139a45bc8b7039923e613588f91176072a171c2e30949236613588d89237246c27f44db8042136a4b9c4d3007525c60a3819492df0c942d5496d8062062c04842e185c212924b5c03b12d3135c4b3c589069524c6018893092cb02544b1c0210075258611188de92bf0f740d8495b815a256a15bc2b701212576117818f1259256e1078062911b063c4464959885e02424abc0c701e916f60c580310b7925560e6801505e5254e1a182fa92a308641f98422911b08f4446494f828e065a4a6c25b04f5252e47585db04f51596133853b0aca0b424a4c5ab122d09f613e80de928f0dcc0784945828603924a1c277058124460fd8021122125061f782fa927f2384020493d86a2115249dc23d126b0d14048492f896a0f4a492c4b5047a0b22491c1950a26246e470803a9217016c48584dc922f13340204913815e018a488c1e7122e00e2485c515032d242602d84df03cd056e0ad815d0949241e2a2853891cf22d426a804091b3248c28f8895118d22ce01588b2895f126425748d7809a2422468c2191221130601684c0917300ac49a41e580960792455c3250695224e10d88b88bc7013449245df844a246a2eec02d11cd176619588d889b7011c26d42c589320b122ebc035125d17460b5890a8b9705ac46b45bb8646244a2dcc21f11a109f624e827c8b6f126445545b18062224a01cc027007100fe013803e8077009c01d4041804e01021c2c49b0709)) (q (ReplayFast.packedGroup 6 0x2424d7c46308ca03624d6c0a900c50f1604c83c4858f063c16349ab854e23dc47549a9885610524d3c1e312991a0e0f18682934b015400f49938266264a4d1c3d30731266e047899a934308ac1188414933f10ac1f38414933b022c45f499b80fe095a0e1c1bb0385265600e81c2920f1a2c0e386f28d1303040764683883a1052235c46f08d519f61b9850685a70a9c169467b8826105c0dc899484df2494483826e826304c41cb46738cf61a0c15286888ce319f43388672932f034c2344995882e10c40fb484791fe105a40dc18d023d1d3e4ca84148e97212c3aa81db10651cfe3a5881b03c21cfa3a5c1dd03be1d2a33ec2a9055a19f20cec74f108e076c414412f825e038c0ce815e91f306740c846bb854e0aa435d43e983520fa213dc2a704f5139601684e49133032c0668468834b069447c4743913220540ef87428bb723ac15385da932b0a8420b834104fe0c5a2fac5f50812188a2e9c5d311dd1bc637888fa913b071c44e44e7836a139a4c9c35f072d1ae624688ef0d71263e1528494913307740f0873890170a840f884151132263c09a83af101620d414849918a4a143a44cc899131f07c44c5c417082a0ade1a08316856b0ad415b4899875e226249ac07d00f60b22476c22f059117561bc88ec88fb11f42ea45178b12145a219c433096e113c4ae844c91e3078c0fe45918b220d92453c5b70de3229c49244af88f612ba2f4c33f0799150e01a893488b30dec2f443a3874e0e8c378445788ae150c133845d08b223c235cc4750d71261e130828c93070a3c148805304c30984131801e88af173c22b45e984e6125a256c5e9095925fe2d3857491fb23f422a459d88da16724bbc41d12bf08fc229492584b2099a487c35108990eae1d383ab0cb1234e1bb86aa90030cd446944a186be04ec1cb445b8a82150c2c784a108b60d9225dc801097524361bb865a9217061c16348fb88fe0aa425648f9833a02420b1c12302c5176e2ed894c880f121c20348f7914e12b2479c5c70919092e1258364876f0edc37f425386b2094a469c34108a11aa63c1811e88ef26342ed88ea84a7037423b825288d711ac23686a8916f046c186811691570324072489782fa06c21e2c21b0789224e04b890a89cf05cc27347d381420d2a3e7c0a10fa513763e784dc897f00ac25f488f813a065a43dc179112d21ce198897e90e3089447c47b382ea1eca284c3310a11123e117848e83cb08840f2486d814a22aa435c0a311252186196831290bb0ca42f145dd844617722ecc02d0bb10b1623582c48fdb06243f6483983121e122dbc2a90b6d20d60c789249063060c4af481187ee1302405c39708ce0a4a403c347046e0242400c46505191fee0db88c889cb1394001800f07ad1fde0db81d68f07255c09045c3815e0192260c5c309811d6e0da87828b9b1734400458d8eb616343fd47f5815201823f7c2cb05920a5c14947ed867e0e4c1e847eb876221f23efc61306ee18623dac3f70f691e461ec89768f1310ac2014785872604fa141c42705b60a0a3adc14b028a1e223abc1790e630dcc076472f82f203aa141c4a705910556042801902aa0a0c09e472384d6172a390c15300c11c5e0da88b2898f087c263471587260c5a30dc57311ba225446f800b01d9182e2bd851a8c03089429045f38be61fdc0a487908be7052c0a28784880b121c202450782e2141a2f8c5f10e461c4c0a387208be317c438b81490e6117c60a581450e29170e00a800710e50bae14e825105d50d861ac83608acb00d4017830e892b09642b24089892a22a404480850fe9125624a827306f6170c019883900621fb42f98601010e021430585f104d6186c433460b83be21b22e1c37b0be6182c01880350fd600cc3ef86010fde0fd40ef85c30bed187e3018623038e17d2305c49504e600cc01a85f306de20d41bd8601010e021430585f104d6219430dc61b0591182e0198035106a077c4354601806a00c4017875b0e5e0dbc3ab45f386f612543f285f30c3e021c042803304e6182c1648601055220c23f2c37b0c37120c249449586f6125401880350066218442e87e5104e0dbc2f9c493090a186c30081c70be512560448085092a1fd624183d28e6b074445d80f08bd30b442b485e88e671ccc0ee87348f9f077c0f088068e4f1f3c39381df0f91101601a8033086610123e9c4d30ae6243c17847c182da261a3dfc2191165130626081cc8f6b089c0e644dd9022076c40543c584f207ec26e8129000a00441e244dd8a06140429584dd03ca001c02d47b386fe04b23d5c17b045224321e2c21707891e3e0b880c501e11e1e1c988808f07087c0e8462f81a603d20a6c159029918ae0bb80f08c4b0734310c5230ac2108a2f6c5ed0845187614b84a4896f10cc24384b68c2f06041c245e788de179a308c8b70071152e243854a8c130dec24a46058856113a2ffc7bf0f66051c3b545f984b209a22f7c3ad094917b62d384e88bcf14f447545d38b8e14ec47545918a8616422cbc8990946013c02988fa8b2b16542cb45cd8fa605243d545958b2a1f040a4878e8b2f165c3fa45998a861662264c4c90b9d172602a8053082d16fe0a581450f0d167612583608b3710b422845998b9e12322cbc7b502961e0a2cac145028e1db22c6c1490f2915c63ff87a502921f422abc22d03b1) (ReplayFast.packedGroup 6 0x2254269804094730dcc17a4a378092131251ac44b0ed125460db808b119124ee01a85c901220e1410a8239045e1d9c3b28769036a24ec0e685230ac22542519c31f066e1f4c3b94a318142251a517c9e70e2528b60c580f4945717843b44a2986de03ac3ba816b02261d8a513c33f0eed28962cc858909f1288e05b8930927717241fa83f30ede24ec3bd473587de17b43b982330ece012c116876904761dec01482150aa616ac2d3850f084e023c04584a709521ddc1e983dd0ec60b3c0cd45ed84661d9c025822d0ed208ec3bd8029042a029c19385ec801b05dc014826b0016237c46d88e500220742005c00b001a1cd2510c2390b0e1d9250fc215045a08bc3b2876d036a09ac3c7c1d111761e3a4cbc0d1132d28763b889bd0edd286e16d883493f70dcc4fd4885864a221250cc0930ee602d43898a1793a21de250ac3270ee5284e0c784b5082228464ef83d4941f004c00a80ed117607322bac5730aea225445a80ed00220732506c3050ee5261601780b3012105063148393130a0a6c0a04a0b82da086c2d54a098096088446f4a0782021daa21bc06b00e20c8c1908325064e1dbc3b887770ef601544de89b1086e1da2502c33b096a0f641e94a0380d601c41e380b706460c8419283270ed21dbc3b887770ef610dc4de4a018b0221b24ffc7810ebd1e5e0bc81750f2e1d7a4fec1030ee927ee07a875e8c970cbc325877693f3029c1a549f787ea07740e649f5807e077c3fd876493e7231c3b049f185da0c043b748b3805613ac459857f002a0c4a38bc04b0e2d27be3b382050ec127b6087876a8f93089c19883f70f9a27ac3e447cd83ba1de22c3c22707ee0cc405385990f9a161a4f5c3f70662237447282f3002a1ed24f4c77513cf04543b549e5814e089c0ed87c28f0f028c0b786248c970ca419187710ee6015432546218f0e1d9c31084c68f0f0d0c0c7802f070a02c43b1816b05021d7a312c3f303ba08643c3800d0c491e1e10c802b0bd91846001800d0c2110de1f78183068600d41fd87650ef208640ee85c9086e2624048877301621c4c4d187870ee1268e026832109c11e1e0c189a30f0d278e02087128f0f0fec3b28779006a17244d8876903ba17543c3841111b2060c11e84b505b20b224d1c0f50c5e03441fc45218a421d7a439c75f0f3b1e743b547cd8b4e108a3e4c5b308451e8e10e80a7064621cc2bc89208f3b04043b181690f2f0a043b04781820a1daa0b2c2a100ba05922ffc7810bfd1b1636282ad0da504c61d781308e8710ac2264737868a1cce1fd82fa81df05ac1b780ee8e530c944b54727803a074a392c34505f51c7e1b1861b0e37004c17847198e3e1c9438d81dd0e311c960ef81e10f2d1c7e3d1879d0e3d06763a1819c89bb137439987368dcf0a9c15486be8b5f1c9c2d7872903b61f3236cc0d5027916be2d781dd0e491b2636c86c9054a1b9a3dbc9a10862113a2eac38712090ec61d881a90ba916362c687b68103020c040805500a2268a2d7c1df03c21f22207c021081e1ef42d784d68f630c64411478b82921e2a2f9c5f30f6127862d7852293bf0f4c1d6839a8bb32374179456f8bb215bc3d9489b83e2098c4cc841711360d0409d831693bb08f420a49db87262222480c90104911666191834a88f311e42cc892492d702844b549d992fe0bd2493c9271059275e073811c93ab0d5422a435386a606bc1f5494b84b6252a4d8c347136123be15684790812097c26488ee90730d1c19f841284bf071c12f472b804e00a4016872a9023009c04f821700e91fce0f88291051a035441c84168f0320443f9878093a710ac20949b380a608dc4d9481182961e023bec14b028a1df23e3c225039d1f0e19888108f7b025401c47bb8902071c2fa454d90de0a942a647b18f621dba3c6c78d0ec91ede3ba87bb028e1f1a3d8c7c3028e1eda3c6c7b1028e1ef23c0c78d028a1e023f9c1490fe51e760ed879c93a30784020405b8042016a4e7c0c501d92736062812a9397268449645558aaa07da4e4c33f0e29271e0b5808885af0b5c25248c1843623024e2c1df07ea13024e1c2ed06520bca3bfc04b00921dfa46cc76d0ebe1d843b288d90ecd270610b8248937f02940cb41bd837a08cc46449bd867a0bea4ddc80305e626e60078015116525fe4bf8422936f0ccc214499384760762482c33f062d16861dc812b09fa1682400c801085e104a23fc29d1209067e1bb89b7033d09be23f826e928f009c467491b8046030c0a2809d123604aa491c17906d61a22325c0b5005e063c32548f380a608cc048482d86520bb417847df818605a409547dd82de223a314c0cf1071189e0b880ec85b30b64252462382f2251a30fc0af00c11866216844e8c2710b420a460d813e00e2147c46508c60e5c251828e8c0704d414d828e890703742fc425f84be09b21b0c29f04fd022604e8922810b0d8431388a90c26183430183610c4e18640448087010a00d401980310906121431482c90c3e0aa441683730fb9184e1b084590c4d17d612f82a504d90d864c9862308ea17d41b088f28b17094422743618b16186430987df074e0d824dbc5c70b160d824c9c03500661e223e7c3af1325131601484c48c3700a430d43d78f9e22542e88013000a0f5a283c0490a0d26d606e88ac936702e447449b1846210ea15dc2bb0572))) (q (q (ReplayFast.packedGroup 6 0x1e7418f84430eca00ac06787610092002427484eb0b4e15fc21e877b0bc60cf445945e3819e1d840248009063e110c3b2802b09d615fc21e87710ef60c7c0248009005613ac2bf88df11c213a42d385e306fe1ddc1a188b38ede0fdc21145e3863e0c4c176876f06021c4c3bc84e783be010221ec31f068a0d1c1a0876f0eee139c3b841af88861d9401580cf0ec201240048173035e16d421e831f068a0d1c1a084eb0ede1ddc3b8857f09cf0dfc2f1443d835e16d4067876102e6110c3b2804901a60344004801b00da139c1f783f90ede1de441c89df0ece10f420887770ee20cbc1bf88b293bf00240da8279098e146c438c51903d520e603681dd03be1da44c28712887b104421e846913be2872273c01b003201b404881af0b6a033c3b084430eca20e443884e70ee121c60d788710e4a1dbc2da80cf0ec20124004817308861d9401580d101a6006c00c806d012220e4275857f05da01b4189837d08d2287625883d490e306bc2da80cf0ec20124004817308861d94015801b003201b4048883909d615fc3bb8a1d0ee20dfc18982ed10e128763b084e7805610442738766907320e43bb832f10e31c943b7483980da1c943b783230ee60d5c21683d28b6b006400d806d01260724048833b0ee506be067876102e6110c3b280090032006c036877b035e024c0e480910ee60cdc19c876f0eee0fdc25488390b6a26da41cc1c90ee60ce43bb83350ee20dfc03585a5077506be3bd81af019e1d84024800902e6110c3b2802b085213a42d388390eee21c44cbc3f30ef121c62548009136d20e621489530ede1dac221876507ee00ac0678761009200240b988df11c2237408288710e2510a6198832d143906be3bd84430eca00ac0678019003601b44cb8487035e0c7c19983270eee1dcc1a683d2835f0fbc3bd876102e6012400484e900ea169c2808515085212a43bb883902e602fc00c801b00da02441ea83d306fa06bc0968763054e066a1fec3fd08d1002610a801d11920022221c01d1191093e3d9877080131d9410f8767044a1db412782890886089c3bd806d0012227e3bb8073896a284c1af83d480131d9410f8767044e1dec2088771044a1db412782890ec209dc10c876900da006c10a8443130a1c4c00c848f0ec601cc05f837f0f6613fc28288e10afe0c4c00484f8849f1d9410c876900da006c10a8443044a1db400c8091043e1d9c00e889f049e0b02221c765044a1db410a806d08860b2c113877b06821dc41a2876f05da0d1c3bb821f0ece08943b68073017e09dc144876106fe1ecc282857f0625110e11384430ef527ce5038762910b05bc442495187e6089c0ef81cd0a46162451944278592129c213478f844e0dcc1fb878e91d30c9c198832d0ee61dbc3b880550bad233e193822911bd1cc608087628c1b076c306461b85e623742c1886c8bbf0d1403682310b9226122e8c23111d113e604e803a897f155c3b243838446079a183c61b05e107160368215043a26143b440ef916a1d6a036c5d10ee601b4077876f064e1dec215872480db17443b98167097e1d8c036876d0316061c0c7875f07061ddc0e2877506d603b439884f8838b233c517406d8ba21dcc0e481c5119e1c4c03689510eca00ac0b38225060e177c3af430792a21d9401585d10ee607240368167044a237c472826b03a20044262406d8ba21dcc0e480ef0ede25443b2804900da1d840c2818703121d7c3b68777001a0dac1838774919f12fc3b185d10ee607244a887650ef2077c52687770082135c398c58910d912fe2e88773039225443b2816702fe05f40c087310ebd072605080a514810716077876f038a0c0438941c5897e25443b28225039207143b68a3b147912fe4a8876513e61dd43bc81df097e000c46749f381de0bfc3b748718076002417940ef8ba21dcc077875f030a1d84024816712a21d94015817f0ec602940c5876d044a177e0c688850eed03be2e88773064625443b281670bbe1d8c05280ef06e61ddc0c781890e631db43b08383044a09ac51b40ef8ba21dcc2ef8763064602941eb871301de27a22efc5d10ee60c8c4a8876513da05f40c181810e261d843bb876d01420dcc2ef40ef8ba21dcc19189510eca0dbc077876313da05f40c087130ec21db405085de81df17443b980a5144a25443b280ef0e622912313c7810e2517462e8830b0e2517463bc89510eca077c2e8809d0ec605fc0be81810ebe1d843b6826b13e621c444a800709a600fa2e8c5d112a21d940ef816705fa1dbc1fa89bb044a1db451d8730897f25443b281df149a1ddc02084cd11c213bc25f876d0316061c3af876106d60e0c31348cf92a21d940158167119e01243b08185030e29222e8c9510eca077c525877b00d629343bb832f0ede174448b4a4d92a21d940b3818d031e1d7c300876c949701ac03989510eca059c1998777031a063c524c5210ed92916135876c8ba32314277807312a21d9452283ef098e07340e78767002229243af826b0eda06040c787630eee17441b583030ee929260c687770656291e2088770948b01ac4a8876502ce291c3b68a450eee0634300875e948f063c3bb8a45865626f43b84a438146027c520c76313da1c4a398c1670316061c0c7875f07061cc43bb4a3f843a09224f9c17f02fa27ca51ec18b030e27ce4f9875e9477) (ReplayFast.packedGroup 6 0x154c15285371381079606b83ef000e04043af801d13da1d8c0b581e504921db20f2c1010ebe27b43b1816b039e035c00c801b00da0be418280430ee61de404881c9047a08bc11c877b0ed218943b241cf839e07943b641cf839e1c4c03880d707de001c080875f003a09261358765119217b450641e5839e1c4c18f8019003601b40218091047a1dec0eac3051429073e0e7831f0036007403681d500fa1de40f081df0ed224743b241d5919215fc3b241cf839e01ac02041cf806e0c7c00381010ebe006426688c503aa1dcc1938325086e1dec3bb81cb0eca1de413581df039e1db43b58a1b0179075618f80bf00e204043af84cd09de03b401b800706061dd43bc836b0eee05843b481e103aa280c08c41d589aa14dc26688c500d60c7c06b80070032006c0368091039e1d941fd823911e61dec3b68767147e0a9403a41cf81ae0fbc00381010ebe0064036826b098e1db41c2876682c304043af8019003601b40b040d781ae0bea0b0c95d01761db448e826b0ec9035e080875f001202fc18f8343067a0cdc3bb87710ee605e402681c906c604043af83430eee0dac17f8774800f001c1a1877702021d7c18f8179066e1dcc0e480bf00120cf43b8804d0989001e06b889509a60c0438980070eca05843b48a43142d072e19387370ef5058600e806d03aa08b40f2400786021c4c06b889509a613dc45a800902c2001c3b4806b03a9001e004857f000e00e20b0c1db0c1a001e00381ca81af04043af806d08521db421e806700e205ac0b881d50ec61d843b489ed01aa035c38981610eca076c17d81cf07f20f1c124877a839f002417d83ef039e259c29141618472058221ec1010ebe02fc075442982021d7c05f817701d50ff61fd845283ab04043af80bf03aa08c4116822f04561dec3b2876d0ece1de41f9875b116a13dc4bd439191761d6a0eac1010ebe002405f8019003601b40488985012602dc389876302d603ac2628895000625ca0b0c01b003201b404881010ebe00740bc816b02e21ddc3b18761072203541fe81d480eb05843b480750e4e1d920f2c8e90ef60fec0ea407582021d7c0bb804b005200241358429063e0d0c1a280750eee1dec2ae87aa82c304043af8177009600a400481610ec210f43b884b30eca09ac26181e50ab6237c15882b30f820c8419582cd094e1d8c3b98777106204cc44144c3863e0d0c1a285530eee130c3bd44b382c21d8406b80d5003a0ff4259808f03a9130e29887aa896705843b080d501ae1eca21ec1610ec2035c06a833d087a1ecc3b2443d867a10a6080875f001206d413581e50a5207aa0f2c8e512821d6a0b0c1010ebe05dc15181e3017e048c0b0812d06fa10a40f287650f9a2362214c343067a1ddc1bf877083cb0024080875f02ee00a40f285530b4e1ccc3bd82fb07de108a0f2c31f0e661dec19688810ee10586080875f02ee012c014800909fe14044708075020a1d940b0823b0ef60c9c0d7c2fd0ee5058618f8019003601b404882fb07f61dec1938a18820b140c298852b09fe23940da826b03ca072c1218938820306bc214877b04621da411d8765087a08f43b68a4300121dac0828713020201040b08762887b076c3134429835e10f43b4822b045a1d9c3b284c30a3610a41f785e3098d10a626181af087a1da411687650056033c3b084b30092002421484e30f021dac389809d0e61130e0678761035e10f43b4822f0eda08ac3b38279045a1d940da800910e110f60d7808f01a6034421e876509861dbc3d9c3fd05f5130e21e876514861e0438983310d1e033c3b084b30092002400e81d707de130a347c1e10ef110f63e6843d064e0cc43b9853385fa1dba21ec02b148612cc0d780cf0ec2012400484e90a6e22d421e876d0a661c4c4f6886b0ec514ce259802b019e1d84024800911be06bc047853313d61dba299c2fb07de138221ec08f00fa08d43b381b50f6a10f43b744b3835e023c03e80cf0ec2002400c801b00ce01c40ba816902e61ddc3b1876d111a27b424782390ef61c4c3b4876503b610f43e1876e887b01b4124c93b0ef106be00c801b00da10f404882490ef606bc3b180b9144625dc3b441af84921dec00d801900da10f404881af064e0d543b941af819e1d840b484b30ede06bc3b8853307de26f2299c4430eca00ac06787610092002400d801900da10f4048809309d2169c12484230ef512ce124877b1166006c00c806d087a024404984430eca033c3b0800907ee0cc425941af84921dec459801b003201b421e80910126110c3b280cf0ec2002419681af0ede0fdc259c4b30ec605a44dd44b3812627b43e18712835f06bc21e80d301a20bec2438468835f09243bd832d0622006c00c806d087a024404981af0eda110c3b280cf0ec2034c00480bf13be28443bb424981a6034423484b3087a01b406780d101a606bc3b68a1d0ee222cc00d80190122024c3b08009017e1a3c16582c904ee0b341268769049214cc27e87b3113d2876208868f08d1277e015804902ea01d428082cb04ee1eca259c1af0eda034c06884b308d122ce00d843d08861d943cec8390ef11a3e25987ee887b10f42218765019e034c0e485b50ee60ce419a839d0bc61d840e48773066a1dc419c877706fe0cdc3bd84030eca07243b983370ede0fdc34745e38c4e15fe0ef8778887b)) (q (ReplayFast.packedGroup 6 0x9243b2800b0eee01cc3b081010ebe002405f83930ee2013407481050ef608f43b6817712310416039876100161ddc1c9877106fa035c1248765000e1dbc1fb850c81d3023c06b800b0eee04043af80bf00ce072452187730ed2058407884f10af6074a06bc2490eca002c3bb80070ede04043af806d06de1dd406b81c9148601d43b98769011e0f640b0823104560f343bd876707ee1d6c30581d281af001c3b781010ebe0dbc3ba82490eca002c3bb80730ec202fc00c801b01ae05ac0bb80e90ec61db44f683db039e1c4c096877b0ee20fdc176810513121dcc2dd8573112a28a43b5410587b601f4047893711120ae4099889681af09243b280070ede0a0c3b680d7045e08d411e87690ece1dec02581b507ee1f343df40d781ae0454127877a81af04043af82490eca035c3b582830eda001c3b7836f0eea002c3bb8029001201b446f84eb11c215841658205020a1da450d82db084e1dea082c1db02090816124876500e61d84080875f0052002400e87170ece0a240a7820507ce07e416682450ed10b2e0e38041145d035e080875f001202fc06b428382021d7c1248765001202fc13580d781ae1dec08a84c481af035c080875f001202fc262824f800e1dbc124876507ee1074005877700e61d8400c801b00da01340228771067e0e4c04884070a4d035e124876500161ddc0398761000e1dbc036808f01ae012c02687670ee208dc1c9877b07aa0fdc203804481af040406b875e8493110c124822d0ed2290c080875f04721db40bb873483a701cc3b080070ede0df41c9885d0ee1073e1a384b5126d04b619f89da80eb006400d806d0126072404883390ee5002e00e800b0eca232c3b6800b0eca1c9c3b48a4302021d7c0bc801d03ae1cd4464400b82021d7c005826b03a61db2005c0750ed2001c3b7812d0ef60fdc0e781010ebe05e41b98009017e0be400588da83a701d43b480070ede04b43bd83f7039e01cc3b081010ebe002405f8019003601b43b582db040a1d9c02581d301260724048834f0ee5074e0bc837306c5073e003876f02021d7c05f822b045e1d9c3b6826b0722188a096c0750ed204043af8179000e1dbc1b98009017e08c42da812c80eb04043af8179000e1dbc1b98009017e290c03a877b025b04541b14075948604043af8179000e1dbc1b9800907ee1f3403a411580960134523876680eb200c4dc82f680e701d40394105822a1c4a03ac1d30ef601d43b281010ebe05c402480070ede002405f8019003601b411885b5020a024405d877306461dac33e84c50eee09ac50d876c820b074c3bd81010ebe05c402480070ede00a4004831f06820d1c27587710eee15dc082407383a61dec080875f02e20124003876f005200243b48a43050613ac2bb807306820d1c3b88777020b0bb41b982f080e71da452181010ebe05c4004804900520a0c27585a900ea1d94096876b04d61db408281d30ef6048c00c801b00da01cc3bb824f039e001c3b781010ebe0dcc0b884a7077a0df41bf83170ee1093e003876f02021d7c036812303a61dec3b48105025a01d43b2826b0eda1dac039877706e6290c0b88009009200a414184eb0b52138c27e80bf049e129c1de837f148d093e03682cb082209dc12740738036006425a883505960b54130807305250a0e080875f00ea1d94096826b0eda1da408281d30ef6048c003876f0032006c036832f06521ddc3b884b50822073e16582610fdd04b63b4810500ea1d94003876f02021d7c00c801b00da04b43b681cf063e0c8c3258091078e1c4c2e58762839f1da4096876d1486074c3bd81010ebe05c402480070ede002405f8019003601b446d837306de1ddc3ba8347111a12d4502893713ce02f2096c105148601d43b281cf000e1dbc080875f0032006c036831f064602443b980b5078e1c4c3918762820b290c0e9877b00ea1d94080875f02e2001c3b78009017e01b4047823d046e1db43b3826b04f204140e7812d065e0df43bb844507a9074e03a8765000e1dbc1fc8283011e001c3b780750eca0fdc080875f02e202fc036822b045e1d9c3b681b5143e09e4135878f06de17740e987770eea146c0e484fd0ee61e440964283800e1dbc03a876507ee04043af80bf0032006c03682830126072452182f901221dcc3b4826b06720cd43b6876b0eee1dc416d89430add0a0e003876f00ea1d9414183f98f921da2141c1010ebe01d43b281d30ed609ac3b680070ede0cc40b88009009200a427485a707ee01b414141d3800e074c3b742f9800e1dbc080875f017e006400d806d01260724048877306720cd43bb887b0ee101d603a8249803a075a0f2c4b50a4d074e19881cf82021d7c024817101af02fc00484c480eb0404003812300ea08ec2214075935e0ffa003c1e50e26035c1f7800702021d7c0048019003601d43b2826b0eda1dac0e7806702f205ac0b887770ec61d841a182dd040a123c3b38769036a076c47381cc839f01d43b281e50e2615fc00d81010ebe001c135876d0012035c1f781cf03ca1c4c0e9806d0ed609243b482db0bae1dcc0e487170ece08143b0804909c109260f28713039e035c1f780091486076c30884e083a708bc11a87690ece290c0ed871680eb079438981cf000e04043af8029003a074c0de88c90ef21da43b38239148607843b6817700ea) (q (ReplayFast.packedGroup 6 0x1dcc019806d007e1ddc19c806b8b92024201fc0190ee600cc3bc800d00561c4c03685c901220cec3bd83f1043a1e5c46b4019806601b42e4809103b21de40068349047e00641fe876e80330fbc0158713001a290c3d1877b06821dc448a857709ae2742006c7690ef200341f784bf001a172403683f307ea1dec3b782310a8500360158713003200cc3b281df0bee1dac00c800d006a00cc201808700da286c16d84b705910036015871300661d940ef8031001a1db41128066803300ac389801903be01ca00cc06b0ef61724015871300da17843b2803f123e02443b3801901d3239c26340d78056278a01fc2270b9200ac389806d011e0c7c01f84c10ede175c1a1833d0ee61ddc3b889a312a205d40bd81b50ec21db43b3828907cd00fe0158713007e0032035c5c900da08c4048806d0b92002c3b9802b0e260d043b883450ede24542bb84d7039201ac039c5e10ec901ae01584e70e2500ae036802f0b9200ac3bd80d700e601ac3b48231086a0242035c0e900e6035c1f780f10ede00ac3bd85c9005e01b41918101047602441a0806b0ee2160c17685d880e701cc3b280b30ed202d43b980f10ede0c8c06b83ef005e001c4fc858311ba0bcc1768771036e2692082c92f0ed901ce078876f0ef202d43b980b30ed201fc03e85c9107201ca06bc0f10ede1de42e481050eca035c03e807f016602d441c876900e61dca06bc0f10ede1de4082876507ea00ac3bd85c913da1d8c017806d02021da4005823101ae1dcc048877106460d1c176861b0eed04063b280f100561dec3bc85c9005e01b40ee810101220cec00d877282031de40ee80f10ede0fd4015877b13da1d8c11b823d0ece1db408084c6820b00ac4c9877a81e3010c015877b0bbe1da41a287790b9227b43b1802f00da024410a823b046e08f43b287670eda07740da80f107de0734080c8e50a6a21aa078c02b0e4a1dea015c7790b9200bc003802b07e603c2015c02b01d30c2c3b94075843a237a015c9e901d20114015876f03920cc401685c913da16642c1858911ba0bcc17a82ed06d20dbc3b887770ebe01d419f81c509d503a6015876f0ef21e8c3b480b303920cc420e85c900da100c48e830d0eea16642c188dd05e60bd41768369144e1dc2015c41d00560cdc226402b8ef21724017800701d200ac3b481dd01e31d94077c1b7003d00ae2e481c513da1d8c017806d0166247c4c2891d0ece08bc3b2804b036a1e043b6802b0ebe05b4182826b0ee607440e488e5119d03a62e4806d01d21d94077876901662472077c30512ed03a62e481c513da1d8c074877701e21db4080876901de21aa080c0e90eee03c43b684a90b920714017806d0166247c3b384c70a4615844db40f186661de42e489ed0ec601b43c38769045e2612074c5c9038a27b43b180e900e205b40b4876d0c421d82074c77901d21da452181d50c4903be2e4802f000e14d447281cd0366007a074c5c9038a00bc03680b3123e26143b3822f0eda03a413589fe81d3131c28f855d0a3615ec003806d01de03c445c80e9056503c6263851b0a3206d415381ea81df001c036851d056203a63b0827710ee0df41c98771065a27c4189407384320c8c1fa89f90b0623744728954801f0c8c0b5836f00e6003c38f40d7868208c44c240758ec601b40b781690eee1d8419f814107260f32039c16b06de0c1a035c32313f1006e3b78765043200b40e4831f000e01b42c3877b06820d1c3b88777009a0bb400d88df11ba27ec178401b82de05e43b1875f13da006c38980e9105901a60ed8a43127d019e3af81770a4100fe04e89f280370da44fe400d8b92290c3b481c90ee601b401b80190bae1dbc04e87630ebe00341b7877502261daa006c75f0b92290c3b481c90ee601b401b80190bae1dbc035806700d200343bb892d067200cc3b2883907ea283c2ba82f2801b1d7c2e48a430ed207243b9806d006e00642eb876f00d6006c0068a3900660fd43b2401b8ae615dc44a84d70eae00144fa40198e2602743b18a070ebe290c3b4822d0eca08bc3b6826b03be08c43bd83f304561d9c26388c5099a147c44a806701d6001401f400d80da024c0e487730b92290c3b485d10ef6175c048876f066a0d741768770801702ec2e840098ec61c4c004800b146900262e4806d001208c4496400b80d601c401987650e46076c3b68041106a134c1668515033500263b187130ed2002c3b2871300121fea005c00900da1c8c3b68879096a0c7c1e94009847608f43b287230ed9001e003876f00e61d84004831f065e0ca400d87768013002c004876280170064006800b0eee01d44f6871301ae03a62bb84d70081035e003876f01d21dec005877701ae0d1c0398761105a006e38a8770803303a43bd82490eca002c3bb8019003600243b189ed13621c4c0ed876880130034074877b022a002c3bb807501ae04043af8009017e05ac1b140e981ae09243b28009000e1dbc1fb897f0a11003606b82490eca001c3b781010ebe002407480ef020a1dec1fb800d0eda08bc11a87690ece1f3451084c70ee6148c2bb850b079e1dc2077c08f01ae09243b2800b0eee001c3b781010ebe02fc03381c914861dcc3b48161046208ac078877b0ece13dc1fb80ee820b035c124876502021d7c00480bf047a08dc3b6876702ee09ac49440e981ae) (ReplayFast.packedGroup 6 0x5143c9429f871e2412143c28706e60dac431428790ca0dbc433425588d2093e1af801e83df0ddc34641b1864e0d2a066c0cd01c904ee0f7841481b304ec1af80d88247014c403408186d6055a035c187050e1b62018c255049e1942017c123006200bc11a89dc805f02c40c0808103620b7c017880100d503c61a38450810302c40c0802f010203c40488055082d020618a829e8063048c01780b1054202041d782af00aa00c420a41ad83f616e2040c3af055e06041cc8419047a00c425a8081035a0b22157c083062a0e64446841885430ebc058802f00a603c418a8399111a104a14fc3ad077e0e62144c04b042e237a141c36906d61f9a122c2a10532193c31f829d0caa0a0c10482448403128c1bc8200850708343024245882a184c20e824484d711d4204848c84cb070400f4255849e190a0fac14903e9093e1278657055a1912127c2a7054a1922124c87509550886112822110250916333866508f626aa11dc0d1145905860b48160826702e4099423982d2246a119c18f1409003e052800e845f02942cc422d85321fca113c04b1021081604f89d0839307242a541f582e60f120f5c1db09bd03c601780f083ab00843de41d3828a1f7a074c15101d10746023877e839f00bc45741cd88de115a0e5c46d08b507262028432838b0ebc15e41af852e260a0bbc0ab00c10596055872080e30e4c0384161812e253a0abc171139d055610c89f680b707ec02d4141830e0e1205ec25513a90176021805d017904fe17d830e82670cec018406d853a01b2096c0d104c9049e02588c2822b2654072410586460f5a080c16b032d03c6058861681df1f7447184f881d303240be813e81af1aec36040878856266203cc25108a901d6218895880e7015419f843880e306242f4406d84a20b92019c03301dd01a649286a680cf14f4492404583ea007a01fc18f07a500f60f88416806b0c940bd85aa806308f4239402b9142095a00dc0a300e9006614f82e6801b02944b74007800e0062004c2890972053c43b83af02c9001e3b58007044a1db410c876905b6089c3bd800d00fa01b421682c8800f003403c8007001210dc1e34009800e00ac00d800d017a0024299401b800e01c400d875f001a024c03f807d00ee00ac389806d017623a43b9877b064a00c43bb87650ed6286c3b6879d0c0100c600481cb0edd002600d875f001a00ac1918331065e1dcc1e3877b00121dda003c007003300643b24007807a003404980450ed2001c1668901007a019a003c0450ed200f4018801b0ebe00340158713006a00fc0bc816b0eee1d8c1e38067099a2314003876f13ca20d43bd4007801a00f403f807900ee001c00f81b312820732033c00d0126035a01fc03d007e0032022c03d00621dac16d803500361d7c00680b70ec605ac01fc093005600fc389403d801a01fc03e80770f3900d6025804913dd00c600d875f001a024c01587130eda05dc01887650afe1802018ca2b00561c4c347800d012600ac389801b0ebe1db40bb80190c021d9200cc1b7001a01f4464401587b604b2006c0190ede00c400683430f2e1dda006c0190ede00ac389800d002a1d940ed803100361d7c0bb876d00da00d41c28767007a13344628941098d00f60158713001a00543b281db14860102018c0670ece014c01880190ede00d400680150eca0864015871303b6290c013806d007a237c0268771067a024411b877b008a0fbc3084045802a1d944cb804480cf00c400680150eca086401587131486009c02588df007b00ac389800d002a01a43b2403180321dbc0d780310eee003400a87650432290c015871303b6006c033876d00321dbc01a832706421dec3b88055111900c600680150eca0864521802b0e26076c00d80670eda00643b7803500da0c94199832b0ee61dec3b8823d11a9006e003806d01e90066003806d003601c407a8018803700543b2801b00561c4c00681db0432290c260401b87ea1de200cc0190ee6003400a8765043200ac38981db148601b43af876b00360fbc018877b06761304197877700120f7401e810503b609ac3e3851f118a2254266862b000a183201ec36f02261dd2018c02b0e26003400a87650432076c52187c28037003400a8765043200ac38981db1486009c00d877b07ee0cc4022803c8037003400a8765043200ac38981db14861de41fa88d70ee21044074876680330bbc00680150eca0864015871303b6290c03689e500360c8c3bd80190ece014c11b809100621d7c03985eb007d01ce0bb80870ed9006600a876500561c4c00681db04320c8c4f2877b05de006c0da80190eda08f403980870ebe25b402880550ec21dc417680690a5215f40f581270625021e11e800700da05c40bc816b0ec21ddc3b18051012205542528157071204fa039c0150eca012c191802b0e26003410c81db148600fe0138948803300543b2804b064600ac389800d0432076c5218027129205dc4394015801a006411d895f0032003401587130d1e085411d877b04661d9c11c876d011e290c0158713007e245c0258a4300561c4c013806d0a4a15ac2bc85ab141610940bd81730ec6129c15787770ec20f741e881eb0fda0df400a88610ee100fe11d877b066214ca00cc03300da00643b988d50ee201cc01f876e80e700643b9803300da0cdc035403f8032))))) (q (q (q (ReplayFast.packedGroup 6 0xd0418b8055040217ba00ec35100aa0cd418b801d01b20c24249835506160bf40d683890112255c06380fb0116007c132839101ca06ec0db838b0c062284015819d088e0862044c28101a606bc084825503720b3414080e71352105417784310896059c0bf81d902be11fc090808903de076c0ee82cb06d2196a044c15f03a2035c2c686370b5e1c640ed81dd012e0094016832f032a022428784070e91048626e81ef07ca19a2069c0d304c20422069c46901a60482084c1bb02590366184801d092606b419a831706aa039c1858055021204dc1b1824f04aa0364183839702fa128c20a844b0426070a0bec41102ab0f9c22741378212015444881b9072a0bbc0c8811d034209d2084c0551132007c1c880e503720e5447c82ee81cf018c03081c103e1035e417875310c6219c43488d1109100761aa830906160bf419a8317035a0e2402a846307921e24084801d0372070420a82ef00c61074218844b0262039406b817d030a046206bc463026211c402a8397051e128c0738489026e0bac0ed81dd01ae0da41b981f50e5a07843f040d788b2035a09bc48b08b2111c0aa85cd0d2623dc141866b124a19d2073c0e712620b9c1e884470b2a18d431c863304de18c2084c2fd0f120c2419a831700aa0d8c09b87b7034a03cc08443d1888a0baa084c191135e12240848496826f04dc3db81a4879317840db860503ad077639f871910861d7441d891110a1076e1e481db0eb2077439e41db83c2076c41b43c9909a1d1c0ef8818843321643a68853108a207442d832f04310c1e2348891041303541b141ad80aa06b41c489750f6e0c1a0dac09d008106b619a83170726175414f83890116060c0c683c306160c24104844f083a10ac20881d90792124c2328295035a0bac22c86930cde1a1c3788678835b11641464155835a1c743d4879b0f421e7c3d683f5081a06d44f0815485d71d2c17581e103be205a175c74503ba1cea0d6c2eb0ea21d143aa873b0e820fd40d642eb89b6103c17543c9891222441b188990231082622584a5082a082447f43898abe10b419f844d089e0c5c1e48388866f11fc14e83d0857f00b4026832911bd048e16f8619024602ec19a82c90c2608ac19b83c90abe0afc1f1409981320a2210cc09f04322712206c1df08190a1e277856d06e60cbc38d875685070a0c14344478ce219ca222c2cb00610fde40f832f104d049e0da821f024d0a8615087f9054216fc3dc43d187ee0f42221c3e305dd0e9e1d38698845b0e9c372412184ea04820f8c3af0f9e08b20c3c1f1030d0fae215858a846b022c11a82ee84e309642fc827101b6275a1d6c3ad07d50fee0528884873309441fd422d8732007a0d3c1f1045a12ea00cc1a70031110628b886c8733014402a839881e30f4c4ba80f081c7038c08c443f81ba1644241429785462532090c121023a05fc07a41f383e60a5a21ec41b0c7910ee0e386da86a7078c1888416837b06f430941ef83de1a42163c23d058d068e1bc835303450b2616482de85df01d420a42c792160b1c1cb41a38122068c17742c9885a0f3c22642a5874e1b52146c2a50dce1b120c3c28d05920a340c3829286a70de425183528873206c35442a58dc61bbc15286cc81af1b2406b82ad0d761b4202cc499093a1c3432880590d2d0bae41f884b03f61eb20fac84f100a210443487d503ea1eba165c2cb0b5d01b603682ea886f052448444359462251c04a87a687e30fc41f983f510bd0fc640f83f1105501b62cb806c800f008c0108006833702740cd44338f7619ba02ec1a500b910a6050803a884f234c35341b1814e06c212fc47504bd016e04a805a833302940cc4105813a0412004c187001110661a38a1280a705d42d0404580a60112203c0a3141500360b7800c833305bc0cc4405893a179a1c4c5c907110ffe1d3868a87fb0484063811e87f70a741e843b78f1a1df43c587f084c70edc38140d984c603621fcc3a70d4d0e061d386c6852f0a5c1c043f78156084a0f7c1ef0d150f96406879503f6203a1a7c34f07990f6e47f89a887af243432c43d5883618ea1e8c06104250f3603a844c80db162c03c813300d90e76127839c834b0d3c1aa809080bb069404881ff00b90f1e11f844e878b063c04842ef875a0fac1f283c305dd094e1d48252877f1124223809087030ad41c043a187420d6c2c888ac877b10fc2208090824710b42264085810a048a12ac08504a9093e042824e8723021445741af810a06ba100c085040109960428264826702140994141810a0502022c085008901ce042807280eb021403a438f810a2352005c08500150e2604289ca870b02144d94381810a261a15dc0850575069604281a486c702144d242b5810a0ad2130c08504c10d360428982868b021430b4337810a247a199c08508750cb604283848657021424741ff810a07fa189c0850fb10c1e0428878860b021444642f9810a257217bc08512650936042824c8123021404842ef810a0d32172c42d13310b7e2168412803f021400f42d589360e02157c2d509490216157808485b71fac03142cb89ba052c38c42b986460bc2159c37d02550a1e14387e885630d6424c859c855f0de41a8856484d305bc0cb424b88d20a2c2aa41cb839609a422e845f0495097e152825f099209aa150c2a10292051c3e242a1800e) (ReplayFast.packedGroup 6 0x9dc13c881d05b20b1a08bc0c50e72008401c80af104613e42698515022d03c607887ca818b03140bec301103d031605487990162202401c80af10460c64410890513920df43fe814702d205f40e9812b0f9603140af417d8a0a1624117415f81f21f6a087c30d0072043c057807700fe01f409c88090666166c49b41398f321ce40578823024304b4289811782c20c643fe89c91041043e05480ad0e72205409080af10460bfc05dc81f0646024c4b44039815e208c4138039103e02ec3cc8139101202e404cc10f016e20540588739015e208c192841110260264067c12d0a5102660fd8217005a079c0d98363022e02640ba81790ffa033c3ed411791c2045a09fc0f70fb504e6023802d015e208c1fd810f015e208c09c87390166205410b8813082202e209cc16f021e10740578823064a01fc3878711025a168c18c831b063a208418b841106fa08841dd847d0771043e415810f102a02cc39c80b7101202bc411886d0b0604b6470896482270df418b410f808e00b40578823043a06c41fd8583101223840588112817700e440f88270176209c410804d015620240568815005a02bc411810f01a6204a087c20b108d02ee0578823064a024c1a580ab101202a439c80af1046024c087800c8073209c01c80bb104204b43cc810f815a043a096c827007202ec410812d0e7202cc087c815043a085c087882a825b02bc4118325012625a44b240bb815e208c19280bb0b0623840968815015a02cc0898798825b04b43cc8117026f0c0439c412d81521ce4090c205105102ee057882306321e6405689f9102900e60578823104e0c940148799015202b4055881500721ce440480af1046024c006c0270b061604470800d000600ea01cc0af13f2208a014c0af1046209c1928093008e00e43ed802902f213ac2d48319104222041be83b906d6010e17f8824807302bc4118827064a024c03f807d00ee010c40480b114461ce440a8021017600e426b858913f102ee39c81eb102902d605787b08087011c0578823104e02d4021800c81730c644104043804e010c39c40b58126133418089630e7102be05d80af016a20543cc87390172045e0f581d481e3050c0a387fd01921e1205cc0b901e1043e20888128173045c26784cb099a1494087882b016a1ce405c8809015e1e6405d881500f61044409821700b607ec0a1814703d21ff413b83fd027903c641080f105fa207a078c117104a13342b6810f105602d439c8027015e1e6402380b9101202ec40a807b065220b42038369103a209c25a835701e1045e05c8809021e20ac0908093015e1e6409687cb0606045a096c4d30a2a052c0cb412182de05b441382331039045e40f84d30a2a043c41580b50e72009c05c8809015e1e6405d88150126045c19483f710420f641198071103a1ff41678970822f13340238407103a08cc413828701fa1f6a089c9650e71043e05d8815043a02d439c8027015e1e6401080470172202404982fd103e0cc418484f9099a16ac0b587db016a02e403d8782821316043e940fb87f20e0407d8109045a0ffc12183a30756127c492898f092a14fc15282a309a20a6c09a88f1052104261d5839f114103ee1d383ab073e21f2079c9b50a72164c26c81ab06a6263206cc0d90e15039e23681ca81b318b410083b10cca1be41d485ef0e120d6c35b843f0d9d035e0f185da81a7085c1fd40cd804625aa045c3390789022602589608067202c0d3402b80aa0074015831700fe02341e6402b803a1154044838900561fb41c68033133e26a42508044806700ac1c6801d006601e41b0861d05c20b8c08a8981116d00ce015839501120e243f6801d00aa00cc3e7813104ca070c4cd89a108d22614244837b027d00ce015838d006608342524033805600cc4ce8995027900ce015838d072a02241c487ed00aa128409c80e503860c544d0898508d22294140811906f61222018c0c10e5d001e003803a8057022400e838900aa00c4251844d01160d04208839701a60d7c47e820d094600cc015824d051900ae4ad807b133a00ac17082e3019a17fc323864d055a198a02cc3d70cc100ce231803312b6074447e80d700f6059c4ce802b05c20b8c06686090b2a19841eb8059061a215a06bc1d1130a093407a88a90fae09d402c4031803a0e2402a834d01ae0d04252808b07161d0c018824d08b206842448191021211a202cc0590e9a216441e881d0f4a215410f8021064a10d202cc74d103a077c42d4031803a035c1a087430aae09fc044808b069a0f9c4ad838900aa01640fc826503fe03cc0b381910062043c180830d020e0a343e887e30ffe20f440e87a510aa214c42b8001013610da018c19101b200c417d830f02261d3426d87a481b3064414682fb061e044c085857080b3007406b87430aae12941c5827f01120eac0458231083a256c1a683e703a208fc1c48257114a267404980b3132a015400f889101ea03943eb8117023212441ba82ff0e5601642ca82a10be20edc2f98007044a0c8c458405988d6016432980d90cce10f40e6864081b30a9c326405980b2194c168887f0ac60f54124843c81af0074226408b853e0e1c00e8389089a129410684111352022c0e1846908b21222045c387003a23f4252820d117e022a069c2610529022e19f808907120f4a044c01d089a)) (q (ReplayFast.packedGroup 6 0x5c427784fb0b56231c1e08215055609dc160881c803b05c404a89650632133426b882109f616244e6837d062e0c7c1a5400f801e0c2c4118001003a043441281430602207c191815f02d604041b780130a1d007604b800c803704b4289400d83522022002c4270d650006000830906160bf44128739103e00143ed836f001a208401a882d0f3215cc30f889502b200e2006c81f104a1f6c1b78829066a007401f8181023d001600085c90006001419a801d046a25b2002c821000203dc17e881f06161ce41848825000a187c3cc803506d20032002c00101ee202417e881f10420c2c39c8309104a050c002800d8872209a002c36900861f72000c005104e208c001800d01ee1f6c0008327064220ac410843100e500060028827001a060c00d8825000600041b7881f0686254c48184870b920efc2004001801a010440f800102e21ff40a888aa8083001441381831046000c18083430e7217240508091042a141c3fe80c902a225e444b81f3003d000600d88251046000400984cd008210a439c4041820e003600d882510462024006830101f2207c3ed836f064605ac0098581045d004e2b684ef05e2004c076400d8036047c06380050b62209a002c823001a050c00287db01f21ce4024804110110126002813e808311043ee4005801a050c4118325003620940bc836b00921ce402084ef00be03b4404800501dd0126006814310460c0440f804b001d0036411832500362094006880901ee1f6c02f80410091017e1b5817909de167c04083b90ffa0df4074404181420c94490400d9046006c00687db0326047c180881f050e2802006c82301f21ce4436816f014a160c2c2800d11c214544b2804103361e64120805f1029012608387388037006c17f881e8037042c40480fd0fb605ac0868739004e208c05280fb0e1e0c8c082837306e2209c2e4806b0ffa012402384ff11be006c40a895b0f32051c18e89cd06320b5200dc0030036086c41583051039011e39c88e1008d01ae39c802700e20624410806b11c225940208799033a056402f406b8b920c8c00182bf042a02441a3882b0112087418c8813102a12f43cc404b814a0a1c2878100808f2594020879912b60672021c4f5105900fe2e4881f0006024403a821510560fc419889d88073055c3fe403786de00d649389648053112c40a400f820e2022004c73900920b64171881d102a086c0ce8a308007003c3cc80a90e7202b440a8009104e00d440480af104600a4409820b000500a6013804b01a5000e007879901521ce401380ad102a00244138035101205bc0578823064a000c2328467012601f40df81f704960a143fe881d00920b3c460400f801e02bc411807f005100d603d807d00fe0c4c3cc800f015e208c014c319062e2082007c00306fa003c01487fd006a1e640a487cb0196251201ac00306fa00a43fe800f028602ac40481450f96032c0724029801e050c05788230012209c192800300f60354035813d103a0a2c0bd881300521e6405480ad01561ce440a8809044e0b3c28a819a805302bc411800308ca119c18c83071041003e01b8809006a1e640048827001e01bc01480b5103e0264410400f812602bc4118009104e0c9401a8799006e202405880b7102a00fc00183b900721f6c11d881d0436003a01fc5a50b0a0d2a01cc009104e0dcc1b58043103d00de004882702de024c0cb8009104e02bc2208822806b02bc4118009104e000c04980a9015a02ac39c88151012009c01b823b103a0ba4167821b0332143c01a897d0c1d00de05588090152024c3ed81010a26238401c400980121ce40548799008e2024057882300f600dc06280b8806f002439c8037008e2024001807700121ce405487990166205401f889280ef05b40b5881d04761f6a01bc0a90f32000c232846700ee00943e580cb039d002602380370176002408f40c5829603c2004c047101202ec3ed816b006e009c00180af1046024c17f881f064604e40568815019e23841448813037e00240268049104208243fe4009800600dc023880905fe207c09c80ad102a009c05d87db02d602bc41183230126033c4708289102606fc233807b018a207400d882b050a106406a814d0011033e01b8038818b00dc023880905fe207c09c80ad102a02bc4118323004e101c26680388177000c03d80d101e9011e03b807f00fa0ccc40a807b06261e6405887390006119423380af10460c6441089c90ffa00fc26d81490f96032c1c8403f800601f403b81f903f6204c0dd826103ed00e639c8965036a1e64056819c801f1ce40108815008e024c0f589468007043c41280c5019e1e640558809015e208c056881500f6045c40f80031056087400787830fb5000e0578823022e207c19180cf0f32043c0628739015620240568815007201fc05d84f90006042440e84b503ca0eb401f4109804e101c08440bb815e208c05d8117818a1ce40678799015a205401c895307de20a40ce820509aa16b420540cf80ee01fc01c807d022e20241998815018a1ce40238027076a02bc41180930e1e0c6418d831d104227243fe80cf10560c9c10e8965099a15e42d58425084605cc25740cf807202bc4118319104227243fe8905053e175403b807f00fa045c4048333102a031439c8411102611a410b81fb0962064406781e88323) (ReplayFast.packedGroup 6 0x134c11085150026021200ac00f1056002c40e8015104e064c0008003004a009c00e8221010a063408d4027805a05f2012c0a50146009a00ec827001e20ac1a3800b103a05b40038821009a00043e5800309d216ac29b850f004a1e64027801d0286051403287fd03f206240488231048e205200ec16d000e208402685ab0a1e00744df8027902a112c411402582da00043e5814b005e0074014400f801620740b680071042013400087cb0452003c3cc8025012e00bc00d8011804e0042007c00b103a08a40b680071042013400087cb001e1ce40138023013a004646684f8801f002c40e82290602207c016800f02da001c410804d0006029402488bc801700fc00d80010f96008c413803f09f200443cc814b0015004626784ed099a1494470809d00021f2c0118027031e000c19c832d10260a8c02789130c3e0c1404581f9028620ac10a8383011207a4008816904f900fe00087cb104600fc0668738807f208c0018827005e1e64027830510560c0440f800710420bb4414835d11ba160c1174015802a209a017c0010f96052c0174015800e208417f881f05da0ca4016804d00021f2c0018309061a208c39c8829014a008c01d85c9008e133427f856d09de0bcc1f88305103a05b42038a09102602140c4818d0ffa1f6c06181450a5e271c2a680ea800f00fc00087cb00821e6417f881f0086208c017809b0296052440487fd02221ce400384cd02061f6c1438015104d010e184803e8083000c030806303820d8c0208317075e012a020c043007e0c24411804105fe207c39c80a1008e16cc19188290006018419f8341104e1f3c41583f10806098c210404b8006012c031404380060b6c0304041861a00fe01f830100821e64001806100a2209c412881f06d20fdc01f80010f96010c3fe80c302860c2c029837d10520adc1f8840307d21bfa01fc051104e01043cc83110e7200fc04f895b1029014602087990006018c2ea804b90fa0182024c14300c1010e0358043104601043cc804b0092054c404816f014a11040cb404980821e64188804310461fd4024404b80821e641888043104601240a187f480931ce4050803e808701043cc83110006272441383cf071a010c0a187f50b861ce401f809f013a205440482e304220f7c44b4043879e0e5402087991392010c098861e8087000c0208799071e01841e780410f32272441380550622054c3e7880902de010c39c809d007d010e10a89ad003e07e40f681b30276204c0f3899100a1010600087cb008220240a5806f005e209c02187fd07260f3a021c041101200043e5814b005e030c0b4804b0a220f3c27e82b28083015400087cb00e61ce44b280430ffa05240208049005d010e03983110086209c1c9888b062201cc02188270e72015c40f8095104600bc0a1862900e1015e18880730086209c02b873880e70c04185881f00021f2c411802f013605243fe80ff00e31f6c0358323050e2482037c311008600043e5814b061600ba021c739012a00fe41080010f961ce4011803f0e52208a01fc3b5104a00043e5873900460cd401d84cd0ada13bc49187db05fa207c1fb882906d200fc17a816703160fc4272881d08220882018c9270075002e017801b005e00043e5802512ca136c20d84cd099e156427784fb09da010c40a800b0ffa112c00087cb0186000c20a83e7045609dc209838f02ce04a2005c8150b92002c2258414801720540fc80010f96078c1f381b9029e08ac13b881d05ee209c03780df03fa14b4451892500621eac3ed800b105501be00087cb017e03041b187db0826002e0c2800a808707e40fd88ff102500be41180b9005e208c00087cb004a010c413832512d604da021c02f104601bc4048043026d01be017813700af01544b2888113920df402087fc805f208c04d80010f96009402b881f0632208402a806f101201c44e489050ffa0df401787390082001a017c02f005501c6411881f0646209c4b5834b0e72160414380ff0fb501be18c8821013608bc2c28515032e05840b787fd00d72724413404180021f2c0a480c3099a133c27d84cb025600043e58149000605d40b98827103a0cfc1a2832b0081017e0a1814b00b7187c3cc404b80021f2c0a2804b00350146118823d102a007440e404b80021f2c0b489bf10460f3c1be823880930df41e7401d814624aa009c0010f9606340c181890fb620243fe81450201003e185882280030074009882306161ce4007861f0f32000440f882512ca133427780e5018e03243ed87fd06de055a009c001103e0074412800f00060c8c02485830b022384030879912ca1ce407c81070fb620241b7816b00250126000801d06920c3c000881f020e08bc4044001826e0004010c2fd1045000602487990042000418c882100aa0cf4440896b00060c94193882710560f0c1de82fa8093000c0078060803b0de4000400f8002003c3cc800305b5006e1858738801f050c0078739003a202400d8823008702544b2812109a6209c28a82688037006c3fe801d1012003c39c8051012a050c0018965099e134c2658515032e1f740b68827103a0ce40a082f90083204c02d881480370074404800f0e72006c0b0401d801e050c00081510ffa04fc0b8801d07ba0f844138825010213c427e89cd06fa0dfc1e78820803b1ce400e88228073))) (q (q (ReplayFast.packedGroup 6 0xac0068935074900363db85c913aa11544b6830906160472000c02f005200040fc80368003003401b803f007a202c3a781b904ea002435e867f03ae10ec000400d806e01040068041004e19b4004869f04be1ab2020c027007e1b0c342800911de1ba2006c0270ba601040218027081219dc01e825b0e9e00340f1855104f5010e01e869b0fd61c0a020c0d7135100fe0038036804f00dc01e880b0d5e00dc01e86dd000e003c375874f01ae009a01ec011005e1c1432f8003000a094c37e403b811a01fc1a740158752005201bc8ff131500be22c80370016267409188ed005d00e6161802b0cf500de005844f08aa00e401b85c9082e0f3c4ca830b038a00ac0998a2d06f6039408c40398822211a01bc459001600d609182c3001600ba011c5c9004500ce23d86831355001e008800680630044002402f8056211a016c0031296005a014c2c9004d003e014842d001d00a61728122804f00443834019853604d447f8018804b004400b400b8022002a00ec011000500661308292801b228c492400b800e000c0e0800b002e23ac29c84d9001a0b7c20b828d134d00360e0800b002e23ac29c84d900560074161400b807a226c1b1400784a227540058019000d002e2c5807900da165c2de82dd0616001c132830901c5001e03c858b067607042cb829d073208dc04884110342129423f83b3011605041ce40038006001c12886050cde002c35986b10812000c003825113aa162c03c841d0676003423f8019066e06841c2400d80161acc00385fd05460aec16286b480171164003c003000e1ac4004c0870015001e0048007001a1aca003c7e5000e000c2fe802391360992006c4090cdd001e35a86a10d4a005c00388fb0bca15242194007802e1a9435086b50902002420e83f30bea15242b3800680130fbc352800303f217ec00486b508f6003435986b90b8e17142e7854f10ea15142b486a111f616dc20e841f0046005c16988f510de17d40b780a3024d008e4cc8002801b000c00486b507de1a94454866f08ca1a843fb81c7055220cc3db82c30532061a004c7e5037a0022001c0250d4a19bc00686b100461acc3f286b508f61a543508003108e00ac20e8935074a113a012c02308b21aca006c023001a1aca004c6a10cde09d4004402382461ad41fc8005033e1aaa010c67b062e023c03f808d0885007621686130826078c14b8388803723fc1b0898a802f001400b801d0dc2181c0e486e301f6006a00ec00d002f1a0435186df002e1f9437187f70dae1afc0e386a3002e129c1bd84590da60a3416188a704de0dac417401b833e1b5a00bc6e1081211e435f401581ba039a008c93d0b922684008890f085e0adc0d185ee802704940794011882e080c423400f82aa1052005c99f0c0900260e38000800f0f1c47a4005800a001c00440058dca1b1c00286990d161a9c49285390a8a001c379800b0f760a6436a4007800e003624288a880171b94379868b000a1a643638481120e1a9c12c89250a7215143dd826d113a1b5415180330ded002636389070fee002c003c0070dea001434c868b0012102437989d30056021c1f582c280131bd436384790d4d001e35386c70dea185423c868b0812001a002c0050011002e1398000801307e41ed868b0dea1b1c379826b0b8e14ec034400783921bca002c41b000e1b1c07d8004800f12643f286f6800b1a9c23780668007090c15484ac8003002c404800105fa208c003882106321e640ad81768003002c404800901fe1ce40008003000e208440f800b101200d40ad87988003000c004881f00162024003882100021f2c002882301fe1ce401180a100610016001800b101200240038821103e03fc39c803500b5000e0058809001205fc40f8005001a20941b488270022003c4118975110e016400087cb00060a043fe814900c21e62007c00b101200140074011903e00344128369104e0014005880907ba208c0058809001f001c410831902ee1e62006c00b1012040c0044005801620240048103001e207c006814300162024004817f000e18bc07a8281017e00141d7839a800b20941b4882706ce0db439c80010f96008c003882105da00b40058809009a1c3c38883cb1116221c4118005014200ec26684cf0ada005c27689c307da097407084610b820ddc29c854704e21b2a006c00b0019003e005880901fe00263ed80091046207c00787990036001c4108309006e2092007c7db0012208c005880902b6187a004c0071042002c404800306321e640bb806302ca050c0ae87fd0012029c1078814801305c400087cb0182207c0058809000e208400484f109e613f415f812b042a0dfc413818306260d1c415821d044620541038812801305c400087cb0182001c410881f065200b40058809009a1a243ab836f104e20940c181110e72008c01d800900721332005c013103e003c0178799001605bc00087cb00060c0439c80490021004e007802f0f32002c411816f000e208400182ed002620941b482b90ae6145402489be8027003c01787990016208c052816f00060c3402385130092065a007c00f001605bc00087cb0036004601184f911c6223a007c00100be1f2a005c0071042002c19483210042207a005c00f1056002c40e816d104e001c410804d00021f2c00180150e72008c04e84f90022) (ReplayFast.packedGroup 3 0x106c013874f01ae000a01dc35906c900061d780008073020c01d400b8016036201bc00b048900b600587008057002c376402980161982013c00b0d39008600586fa803f002c32a401b8016199a00cc65d0017006c003800f0036002c3a781e300321fac014401b8016006c016800a8033002c006c80b0b920062005c00b004e04542e480210cf60c5401b8995001e122c244802b003e00e4448838b055e0b5c0064027807a122c13a8995008a009c4c5403d8b9202f401d8847056a00aa01bc9a9001223fa016c00f005900d6097805c805b172401c8019803200da014c28d0059009e4238995006a07140728315001e)) (q (ReplayFast.packedGroup 2 0xea000c00700260024000801e8013003c010801b003a00242ed8033001500860098001800221f2009c007004600940078029004200740098037003600343a783a103c6082c06d816308ed00a6018801d002600440158028806b008c00b400d8b92003400087b70072044c20b867b041600d4132402b8056) (q (ReplayFast.packedGroup 1 0x3c07d8001000a005400d801900b20ac2003c40500030004008841b004d0006000801100690006000849f0022007412d82670a82163c016800501ba) (ReplayFast.packedGroup 0 0x1780110006004400080fb000d00060088001001a0af400b40018022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18159 : (runProg 6 (evenMask 217) (s18159,get4 s18159 0) p18159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h38 h48 h64 h76 h84 h90 h91 h100 h102 h107 h114 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u50 := (R u114 Z2560 114)
  have u116 := (R u120 (R u114 (R u100 Z2704 100) 114) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u98 := (R (R (R (R u114 (R Z2607 u113 113) 114) u116 116) u118 118) u122 122)
  have u82 := (R (R (R (R u114 (R Z2608 u113 113) 114) u116 116) u118 118) u122 122)
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u18 := (R u82 Z864 82)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u114 (R u100 (R u98 Z1741 98) 100) 114)
  have u106 := (R u114 (R u100 (R u98 Z1752 98) 100) 114)
  have good : Claims4 f s18159 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z7366,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1101 u18 18) u30 30),(R (R Z2661 u113 113) u116 116),(R (R Z4334 u91 91) u107 107)⟩,⟨(R u71 Z324 71),(R Z1472 u30 30),(R u57 Z3033 57),(R (R Z5108 u48 48) u84 84)⟩,⟨(R u76 Z578 76),(R u100 (R u98 Z1848 98) 100),Z3446,(R (R Z5800 u48 48) u107 107)⟩,⟨(R u71 Z739 71),Z2316,Z3689,(R Z6922 u28 28)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7591 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1143 7),(R (R Z2846 u53 53) u56 56),Z4631⟩,⟨(R u7 Z341 7),(R u126 Z1546 126),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z5320 u48 48) u90 90) u91 91)⟩,⟨(R u76 Z598 76),(R u7 Z1981 7),Z3505,Z6732⟩,⟨(R u76 Z790 76),(R u62 Z2354 62),Z3752,Z6983⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z7683 u116 116),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,Z1187,(R u117 Z2864 117),(R Z4951 u90 90)⟩,⟨(R u1 Z389 1),(R Z1600 u91 91),Z3318,(R (R Z5434 u91 91) u107 107)⟩,⟨Z651,(R u71 Z2019 71),Z3569,Z6820⟩,⟨(R u114 (R u82 Z897 82) 114),Z2430,Z3835,Z7073⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R Z7763 u28 28),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,(R u121 Z1279 121),(R u57 Z2948 57),(R Z5040 u48 48)⟩,⟨(R Z462 u12 12),Z1643,Z3382,(R Z5570 u48 48)⟩,⟨Z700,(R Z2157 u34 34),Z3613,Z6885⟩,⟨Z989,Z2498,Z3880,Z7244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z7413 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u82 Z1107 82),Z2675,Z4403⟩,⟨(R u71 Z329 71),Z1487,(R (R Z3069 u91 91) u107 107),(R Z5126 u84 84)⟩,⟨(R u76 Z584 76),(R u100 (R u98 Z1855 98) 100),Z3454,Z5830⟩,⟨(R u71 Z746 71),Z2325,Z3696,Z6928⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z7595 u28 28) u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),(R Z2851 u53 53),(R Z4670 u48 48)⟩,⟨(R u71 Z361 71),Z1560,Z3231,(R (R Z5380 u90 90) u106 106)⟩,⟨Z620,(R u7 Z1990 7),Z3521,(R Z6746 u116 116)⟩,⟨(R u76 Z797 76),(R u62 Z2367 62),Z3757,Z7002⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7701,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1207 u56 56),Z2869,(R Z4965 u91 91)⟩,⟨(R u65 Z418 65),(R Z1604 u91 91),Z3339,(R (R Z5480 u91 91) u107 107)⟩,⟨Z657,Z2030,Z3575,Z6835⟩,⟨Z935,Z2443,Z3860,Z7096⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z7792 u116 116),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1311 u28 28) u30 30),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z5066 u48 48) u84 84)⟩,⟨Z512,(R Z1657 u128 128),Z3388,Z5627⟩,⟨(R u7 Z707 7),Z2194,Z3619,Z6890⟩,⟨(R Z1047 u53 53),(R Z2505 u128 128),Z3886,Z7262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7442 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1116,(R u117 Z2761 117),Z4451⟩,⟨(R u71 Z333 71),(R Z1497 u125 125),Z3107,(R (R Z5176 u48 48) u84 84)⟩,⟨(R u76 Z590 76),Z1871,Z3470,(R Z6411 u28 28)⟩,⟨Z754,Z2334,Z3715,Z6939⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7602,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),(R u120 (R u117 Z2855 117) 120),(R (R Z4905 u84 84) u90 90)⟩,⟨(R u71 Z365 71),Z1574,Z3254,(R (R Z5398 u48 48) u90 90)⟩,⟨Z629,(R u7 Z1996 7),Z3545,Z6764⟩,⟨Z808,(R u126 Z2390 126),Z3818,Z7055⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7730 u116 116),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u120 Z1223 120),(R (R u120 (R Z2928 u118 118) 120) u128 128),Z4978⟩,⟨(R u65 Z427 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3353,(R Z5512 u107 107)⟩,⟨Z679,(R u120 (R u100 Z2073 100) 120),Z3593,Z6849⟩,⟨Z943,Z2451,Z3866,(R Z7128 u28 28)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1365 u28 28),Z3018,(R (R Z5088 u84 84) u91 91)⟩,⟨Z519,(R Z1787 u36 36),Z3424,(R (R Z5761 u48 48) u106 106)⟩,⟨(R u7 Z716 7),Z2204,Z3645,Z6895⟩,⟨(R u117 Z1058 117),Z2619,(R (R Z4130 u84 84) u91 91),Z7294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7581,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1135 7),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R Z4594 u48 48) u107 107)⟩,⟨(R u7 Z337 7),(R u126 Z1535 126),(R u62 (R u57 Z3125 57) 62),(R (R Z5270 u48 48) u106 106)⟩,⟨(R u76 Z594 76),(R u38 Z1928 38),Z3498,Z6718⟩,⟨(R Z782 u48 48),(R Z2345 u125 125),Z3738,(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z7627,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u71 Z1172 71),(R u120 Z2859 120),(R Z4920 u84 84)⟩,⟨(R u71 Z369 71),Z1588,(R (R Z3259 u125 125) u128 128),(R Z5411 u90 90)⟩,⟨Z641,(R u71 Z2012 71),Z3563,(R Z6808 u28 28)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z2423 u48 48),Z3824,Z7063⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z7738 u28 28),(R u38 Z267 38),(R u38 Z267 38)⟩,(R u57 Z1239 57),(R u57 Z2941 57),(R (R Z5014 u48 48) u106 106)⟩,⟨Z436,Z1635,Z3373,(R Z5558 u107 107)⟩,⟨Z683,(R u57 Z2086 57),Z3606,(R Z6867 u116 116)⟩,⟨(R (R Z968 u84 84) u91 91),Z2485,Z3875,Z7185⟩⟩,⟨⟨(R u71 Z319 71),Z1461,(R u57 Z3022 57),(R (R (R Z5095 u48 48) u84 84) u91 91)⟩,⟨(R u76 Z574 76),(R u100 Z1797 100),Z3430,(R Z5781 u106 106)⟩,⟨(R u7 Z723 7),(R u100 (R u76 Z2286 76) 100),Z3661,(R Z6899 u116 116)⟩,⟨Z1076,Z2656,Z4235,Z7302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z7367,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u82 Z1103 82),(R (R Z2662 u113 113) u116 116),(R (R Z4342 u48 48) u91 91)⟩,⟨(R u71 Z326 71),Z1476,(R u121 Z3045 121),(R Z5114 u84 84)⟩,⟨(R u76 Z579 76),(R u100 Z1849 100),Z3447,(R Z5818 u48 48)⟩,⟨(R u71 Z740 71),Z2320,Z3691,Z6923⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7592 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1145 7),(R (R Z2848 u53 53) u56 56),(R Z4654 u48 48)⟩,⟨(R u7 Z342 7),Z1553,(R u126 Z3209 126),(R (R Z5333 u48 48) u90 90)⟩,⟨Z599,(R u7 Z1984 7),Z3506,Z6733⟩,⟨(R u76 Z791 76),(R u62 (R u38 Z2356 38) 62),Z3753,(R Z6990 u116 116)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z7685 u116 116),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1193,(R u117 Z2865 117),(R Z4952 u91 91)⟩,⟨(R u1 Z392 1),(R Z1601 u91 91),Z3322,(R Z5435 u91 91)⟩,⟨Z652,(R u71 Z2021 71),Z3570,(R Z6829 u28 28)⟩,⟨(R (R (R u82 (R Z911 u66 66) 82) u84 84) u90 90),Z2431,Z3854,Z7075⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z7778,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,(R u121 Z1280 121),(R u121 Z2956 121),(R Z5041 u48 48)⟩,⟨(R u76 Z467 76),Z1646,Z3384,(R Z5571 u48 48)⟩,⟨Z703,Z2159,Z3614,Z6886⟩,⟨Z1023,(R Z2501 u128 128),Z3881,(R Z7248 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z7421 u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1108 82),(R (R (R Z2689 u36 36) u50 50) u56 56),(R Z4434 u107 107)⟩,⟨(R u71 Z330 71),Z1490,Z3071,(R (R (R Z5150 u48 48) u84 84) u106 106)⟩,⟨(R u76 Z585 76),(R u100 (R u98 Z1857 98) 100),Z3456,(R Z5845 u48 48)⟩,⟨(R u71 Z748 71),Z2326,Z3708,Z6933⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7596 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),(R u120 (R u117 Z2852 117) 120),Z4703⟩,⟨(R u71 Z362 71),Z1564,(R Z3232 u64 64),(R (R (R Z5383 u48 48) u90 90) u107 107)⟩,⟨Z621,(R u7 Z1992 7),Z3524,Z6757⟩,⟨Z799,(R u62 (R u38 Z2368 38) 62),Z3763,Z7005⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7703 u116 116),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u120 Z1212 120),(R u120 Z2914 120),Z4966⟩,⟨(R u65 Z421 65),(R Z1605 u91 91),Z3341,(R (R Z5492 u48 48) u91 91)⟩,⟨Z663,(R (R (R Z2055 u36 36) u48 48) u56 56),Z3579,Z6836⟩,⟨Z938,(R Z2448 u107 107),Z3861,(R Z7097 u28 28)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z7830 u116 116),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1358,(R u62 (R u57 Z2966 57) 62),(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨(R Z514 u12 12),(R Z1658 u128 128),Z3390,Z5630⟩,⟨(R u7 Z710 7),Z2196,Z3620,(R Z6891 u28 28)⟩,⟨(R Z1049 u53 53),(R Z2506 u128 128),(R Z3903 u84 84),Z7275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7568 u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1126 u118 118),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z4562 u48 48) u106 106)⟩,⟨Z334,(R Z1498 u125 125),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5177 u48 48) u84 84)⟩,⟨(R u76 Z591 76),(R Z1897 u53 53),Z3471,Z6713⟩,⟨Z758,Z2336,Z3733,Z6941⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7603 u116 116),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),(R u120 Z2856 120),(R (R Z4906 u84 84) u91 91)⟩,⟨(R u71 Z366 71),Z1579,Z3255,(R (R Z5401 u48 48) u90 90)⟩,⟨Z632,(R u7 Z1997 7),Z3546,Z6780⟩,⟨Z811,(R (R Z2396 u102 102) u106 106),Z3821,(R Z7058 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7734 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u120 Z1224 120),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z4984 u48 48)⟩,⟨(R u65 Z428 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3355,(R Z5514 u48 48)⟩,⟨Z680,(R u100 Z2074 100),Z3594,Z6852⟩,⟨(R (R Z964 u84 84) u91 91),(R Z2452 u107 107),Z3868,Z7141⟩⟩,⟨⟨(R u7 Z316 7),(R u76 Z1439 76),(R u57 Z3019 57),(R (R Z5089 u84 84) u91 91)⟩,⟨(R u76 Z520 76),(R Z1788 u36 36),Z3425,(R (R Z5769 u48 48) u106 106)⟩,⟨(R u7 Z719 7),Z2207,Z3647,Z6896⟩,⟨Z1060,Z2620,(R (R Z4154 u84 84) u107 107),(R Z7297 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7585,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u7 Z1137 7),(R u62 (R u38 Z2792 38) 62),(R Z4602 u107 107)⟩,⟨(R u7 Z338 7),(R u126 Z1536 126),(R u62 (R u57 Z3130 57) 62),Z5287⟩,⟨(R u76 Z595 76),(R u38 Z1939 38),Z3500,Z6720⟩,⟨(R (R Z783 u12 12) u48 48),(R Z2346 u125 125),Z3739,Z6962⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z7630 u116 116),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u71 Z1174 71),(R u120 Z2860 120),Z4932⟩,⟨(R u71 Z370 71),Z1589,(R (R Z3260 u125 125) u128 128),(R (R Z5422 u91 91) u107 107)⟩,⟨Z644,(R u71 Z2013 71),Z3564,Z6809⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z2425 u48 48),Z3825,Z7064⟩⟩,⟨⟨⟨Z268,(R (R Z7739 u28 28) u116 116),Z268,Z268⟩,(R u57 Z1242 57),(R u57 Z2943 57),(R (R Z5022 u48 48) u107 107)⟩,⟨Z440,Z1637,Z3375,Z5561⟩,⟨Z692,(R u57 Z2089 57),Z3609,Z6878⟩,⟨Z976,Z2487,Z3876,(R Z7217 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1469 u30 30),(R u57 Z3029 57),(R (R Z5101 u84 84) u91 91)⟩,⟨(R u76 Z575 76),(R (R Z1817 u97 97) u107 107),Z3441,(R Z5788 u106 106)⟩,⟨(R u7 Z725 7),(R u100 (R u76 Z2288 76) 100),Z3663,Z6900⟩,⟨Z1079,Z2658,(R (R Z4285 u48 48) u90 90),Z7303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7393 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1104,(R Z2664 u116 116),(R Z4351 u91 91)⟩,⟨(R u71 Z327 71),Z1484,(R u121 Z3046 121),(R Z5119 u84 84)⟩,⟨(R u76 Z580 76),(R u100 Z1851 100),Z3449,(R Z5821 u48 48)⟩,⟨(R u71 Z742 71),Z2321,Z3692,Z6925⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7593 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1146 7),(R (R Z2849 u53 53) u56 56),(R Z4655 u48 48)⟩,⟨(R u7 Z343 7),Z1554,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R Z5345 u48 48) u90 90)⟩,⟨Z609,(R u7 Z1986 7),Z3517,Z6735⟩,⟨(R u76 Z795 76),(R u62 Z2358 62),Z3754,(R Z6992 u28 28)⟩⟩,⟨⟨⟨Z194,(R Z7688 u28 28),Z194,Z194⟩,Z1203,(R u117 Z2866 117),(R Z4953 u91 91)⟩,⟨(R u1 Z398 1),(R Z1602 u91 91),Z3324,(R (R Z5436 u48 48) u91 91)⟩,⟨Z653,(R u71 Z2022 71),Z3572,Z6830⟩,⟨Z924,Z2435,Z3858,Z7077⟩⟩,⟨⟨⟨(R Z297 u102 102),Z7779,(R Z297 u102 102),(R Z297 u102 102)⟩,(R (R Z1282 u90 90) u91 91),(R u121 Z2957 121),Z5049⟩,⟨(R (R (R Z491 u66 66) u90 90) u106 106),(R Z1654 u128 128),Z3385,(R (R Z5610 u48 48) u106 106)⟩,⟨Z704,(R Z2161 u34 34),Z3615,Z6888⟩,⟨Z1044,(R Z2503 u128 128),Z3883,(R Z7254 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z7430,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u82 Z1113 82),(R (R Z2690 u36 36) u50 50),(R Z4442 u48 48)⟩,⟨(R u71 Z331 71),(R Z1495 u125 125),(R (R Z3093 u28 28) u64 64),(R (R (R Z5158 u48 48) u84 84) u107 107)⟩,⟨(R u76 Z587 76),(R u100 (R u98 Z1859 98) 100),Z3458,Z6067⟩,⟨(R u71 Z749 71),Z2330,Z3710,(R Z6936 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7598,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1161 71),(R u120 (R u117 Z2853 117) 120),Z4704⟩,⟨(R u71 Z363 71),Z1566,(R Z3233 u64 64),(R Z5392 u90 90)⟩,⟨Z625,(R u7 Z1993 7),Z3530,Z6760⟩,⟨Z800,(R u126 Z2377 126),Z3799,(R Z7007 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7716 u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u120 Z1217 120),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z4972 u48 48)⟩,⟨(R u65 Z422 65),Z1606,Z3351,(R (R Z5493 u48 48) u91 91)⟩,⟨(R Z676 u30 30),(R u100 Z2061 100),Z3589,(R Z6839 u28 28)⟩,⟨Z940,(R Z2449 u107 107),Z3863,(R Z7105 u116 116)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z7849 u116 116),(R u7 Z309 7),(R u7 Z309 7)⟩,(R Z1363 u28 28),(R u62 (R u57 Z2971 57) 62),(R (R Z5080 u84 84) u90 90)⟩,⟨(R Z515 u12 12),(R u1 Z1672 1),Z3413,(R Z5636 u48 48)⟩,⟨(R u7 Z713 7),Z2197,Z3642,Z6892⟩,⟨(R u117 Z1053 117),(R u57 Z2522 57),Z3955,Z7287⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7578 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1129,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z4564 u48 48) u106 106)⟩,⟨(R u7 Z335 7),(R Z1499 u125 125),(R (R Z3120 u122 122) u128 128),(R (R Z5201 u48 48) u90 90)⟩,⟨(R u76 Z592 76),(R u117 Z1911 117),Z3472,Z6715⟩,⟨(R Z779 u12 12),Z2339,Z3735,Z6942⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7615,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),(R u120 Z2857 120),(R Z4908 u84 84)⟩,⟨(R u71 Z367 71),Z1581,Z3257,(R (R Z5402 u48 48) u90 90)⟩,⟨Z635,(R u71 Z2007 71),Z3547,Z6782⟩,⟨(R u1 Z823 1),Z2401,Z3822,Z7059⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7736 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u120 Z1228 120),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z4989⟩,⟨(R u65 Z430 65),Z1633,Z3357,(R (R Z5544 u48 48) u106 106)⟩,⟨Z681,(R u120 (R u100 Z2075 100) 120),Z3595,(R Z6854 u116 116)⟩,⟨(R Z966 u84 84),(R Z2453 u107 107),Z3873,(R Z7168 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z1442 u84 84) u90 90) u91 91),(R u57 Z3020 57),(R (R (R Z5093 u84 84) u91 91) u107 107)⟩,⟨(R (R Z545 u91 91) u107 107),(R Z1790 u36 36),Z3427,(R (R Z5772 u48 48) u106 106)⟩,⟨(R u7 Z720 7),Z2242,Z3649,Z6897⟩,⟨(R u117 Z1067 117),Z2623,(R (R Z4162 u48 48) u84 84),Z7298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7588 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1139 7),Z2825,(R Z4603 u107 107)⟩,⟨(R u7 Z339 7),(R u126 Z1541 126),(R u62 (R u57 Z3131 57) 62),(R Z5296 u48 48)⟩,⟨(R u76 Z596 76),(R u38 Z1940 38),Z3501,Z6722⟩,⟨(R u76 Z785 76),(R Z2347 u125 125),Z3741,(R Z6969 u116 116)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z7643 u28 28),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u71 Z1175 71),(R u117 Z2862 117),Z4936⟩,⟨Z386,Z1594,(R (R Z3261 u125 125) u128 128),(R Z5423 u91 91)⟩,⟨Z646,(R u71 Z2016 71),Z3566,Z6811⟩,⟨(R u65 Z849 65),Z2427,Z3830,Z7069⟩⟩,⟨⟨⟨Z287,(R Z7751 u28 28),Z287,Z287⟩,(R u57 Z1244 57),(R u57 Z2944 57),(R Z5027 u107 107)⟩,⟨Z459,Z1638,Z3376,Z5564⟩,⟨Z693,(R u57 Z2095 57),Z3610,(R Z6881 u116 116)⟩,⟨Z977,Z2489,Z3878,Z7218⟩⟩,⟨⟨(R u71 Z321 71),(R Z1470 u30 30),(R u57 Z3030 57),(R Z5102 u84 84)⟩,⟨(R u76 Z576 76),(R u100 (R u98 Z1845 98) 100),Z3443,(R (R Z5789 u48 48) u107 107)⟩,⟨(R u71 Z733 71),Z2295,Z3665,Z6919⟩,⟨(R (R Z1098 u18 18) u30 30),Z2659,(R (R Z4288 u48 48) u90 90),(R Z7322 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7412,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1105,(R Z2665 u113 113),(R Z4396 u48 48)⟩,⟨(R u71 Z328 71),Z1485,(R u121 Z3055 121),(R (R Z5120 u48 48) u84 84)⟩,⟨(R u76 Z583 76),(R u100 Z1853 100),Z3451,(R Z5822 u48 48)⟩,⟨(R u71 Z745 71),Z2323,Z3694,Z6927⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7594 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),(R Z2850 u56 56),(R Z4666 u48 48)⟩,⟨(R u7 Z344 7),Z1557,Z3211,(R (R (R Z5375 u48 48) u90 90) u106 106)⟩,⟨Z615,(R u7 Z1987 7),Z3519,Z6737⟩,⟨(R u76 Z796 76),(R u62 (R u38 Z2365 38) 62),Z3756,(R Z6996 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7695 u28 28) u116 116),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1206 u56 56),Z2868,(R (R Z4959 u48 48) u91 91)⟩,⟨(R u65 Z415 65),Z1603,Z3326,(R (R (R Z5466 u48 48) u91 91) u106 106)⟩,⟨Z654,(R u71 Z2023 71),Z3574,Z6832⟩,⟨Z926,Z2437,Z3859,Z7078⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7791,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1310 u18 18) u28 28) u30 30),(R u121 Z2963 121),Z5056⟩,⟨Z493,(R Z1656 u128 128),Z3386,(R Z5624 u107 107)⟩,⟨Z705,Z2191,Z3616,Z6889⟩,⟨(R Z1046 u53 53),(R Z2504 u128 128),Z3885,Z7258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7440,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1114 82),(R (R (R Z2692 u36 36) u50 50) u56 56),(R Z4443 u48 48)⟩,⟨(R u71 Z332 71),(R Z1496 u125 125),(R (R Z3094 u28 28) u64 64),(R Z5167 u84 84)⟩,⟨(R u76 Z589 76),(R (R u100 Z1869 100) u116 116),Z3469,(R Z6409 u28 28)⟩,⟨(R u71 Z751 71),Z2332,Z3713,Z6937⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7601,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),(R u120 (R u117 Z2854 117) 120),Z4707⟩,⟨(R u71 Z364 71),Z1569,(R Z3234 u64 64),(R Z5395 u90 90)⟩,⟨Z626,(R u7 Z1995 7),Z3531,Z6761⟩,⟨(R u76 Z802 76),(R u126 Z2384 126),Z3800,(R Z7032 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7728 u116 116),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1222,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z4977⟩,⟨(R u65 Z424 65),Z1614,Z3352,(R Z5501 u91 91)⟩,⟨(R Z677 u30 30),(R u120 (R u100 Z2062 100) 120),Z3591,(R (R Z6846 u28 28) u116 116)⟩,⟨Z942,(R Z2450 u107 107),Z3864,(R Z7126 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z1364 u28 28),(R u62 (R u57 Z2972 57) 62),(R (R (R Z5081 u48 48) u84 84) u90 90)⟩,⟨(R Z518 u12 12),Z1765,Z3422,(R Z5637 u48 48)⟩,⟨(R u7 Z714 7),Z2198,Z3644,Z6894⟩,⟨(R u117 Z1056 117),Z2613,Z4103,(R Z7290 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7579,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1132 7),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z4571 u106 106)⟩,⟨(R u7 Z336 7),(R u126 Z1530 126),(R (R (R Z3123 u116 116) u122 122) u128 128),Z5234⟩,⟨(R u76 Z593 76),(R (R Z1919 u97 97) u102 102),Z3475,Z6716⟩,⟨(R (R Z780 u12 12) u48 48),(R Z2344 u125 125),Z3737,Z6960⟩⟩,⟨⟨⟨Z141,(R Z7616 u116 116),Z141,Z141⟩,(R u71 Z1171 71),(R u120 Z2858 120),(R (R Z4914 u48 48) u84 84)⟩,⟨(R u71 Z368 71),Z1582,(R (R Z3258 u125 125) u128 128),(R Z5410 u90 90)⟩,⟨Z638,(R u71 Z2010 71),Z3550,(R Z6791 u116 116)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2413,Z3823,Z7061⟩⟩,⟨⟨⟨Z247,(R Z7737 u28 28),Z247,Z247⟩,(R Z1229 u84 84),(R u57 Z2938 57),Z4990⟩,⟨(R u65 Z431 65),Z1634,Z3359,(R (R Z5552 u48 48) u107 107)⟩,⟨Z682,(R u120 Z2076 120),Z3596,Z6866⟩,⟨(R (R Z967 u84 84) u91 91),Z2482,Z3874,Z7179⟩⟩,⟨⟨(R u71 Z318 71),Z1447,(R u57 Z3021 57),(R (R Z5094 u84 84) u91 91)⟩,⟨(R u76 Z573 76),Z1791,Z3428,(R (R Z5773 u48 48) u106 106)⟩,⟨(R u7 Z722 7),Z2245,Z3651,Z6898⟩,⟨Z1070,Z2632,(R Z4170 u84 84),Z7300⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z7590 u28 28),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u7 Z1141 7),Z2842,(R Z4618 u107 107)⟩,⟨(R u7 Z340 7),(R u126 Z1542 126),(R u62 Z3191 62),(R (R Z5319 u90 90) u91 91)⟩,⟨(R u76 Z597 76),Z1977,Z3503,(R Z6729 u116 116)⟩,⟨Z788,Z2348,Z3750,Z6973⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z7658 u116 116),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,Z1182,(R u117 Z2863 117),(R Z4950 u90 90)⟩,⟨Z387,Z1595,Z3317,(R (R Z5424 u48 48) u91 91)⟩,⟨Z647,(R u71 Z2018 71),Z3568,Z6815⟩,⟨(R u65 Z854 65),Z2429,Z3833,(R Z7072 u28 28)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z7753 u28 28),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u57 Z1248 57),(R u57 Z2947 57),(R Z5029 u48 48)⟩,⟨(R Z461 u12 12),Z1640,Z3378,(R Z5567 u48 48)⟩,⟨Z699,(R u121 Z2128 121),Z3611,Z6884⟩,⟨Z980,Z2495,Z3879,Z7224⟩⟩,⟨⟨(R u71 Z322 71),(R Z1471 u30 30),(R u57 Z3031 57),(R Z5107 u84 84)⟩,⟨(R u76 Z577 76),(R u100 (R u98 Z1846 98) 100),Z3445,(R (R Z5797 u48 48) u107 107)⟩,⟨(R u71 Z736 71),Z2310,Z3670,Z6920⟩,⟨(R Z1100 u30 30),(R (R Z2660 u113 113) u116 116),(R Z4295 u90 90),(R Z7353 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18159 ok18159)
