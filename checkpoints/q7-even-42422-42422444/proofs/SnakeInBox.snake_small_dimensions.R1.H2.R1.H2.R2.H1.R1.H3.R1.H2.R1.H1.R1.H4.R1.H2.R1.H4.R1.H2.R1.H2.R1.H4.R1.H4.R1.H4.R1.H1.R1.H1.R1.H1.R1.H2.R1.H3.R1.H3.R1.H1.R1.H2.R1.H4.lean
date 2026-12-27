import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s38934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 882809986475393086) (lf 57349)) (node (lf 11476983971) (lf 8264979098121896673304) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 954873077803057216) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526567) (lf 8191020976244990836744) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 84122371432581) (lf 125353654517800) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055082509) (lf 8456142888) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 954875279644983372) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 7010456379322219577356) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 109955995140103) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 954857684640202796) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 1103503963624030216) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 101165002588180) (lf 3293449) (lf 3293449))) (node (node (lf 84122707067016) (lf 119855828156506) (lf 84122707067016) (lf 84122707067016)) (node (lf 15235342531) (lf 1008918473160097844) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701903) (lf 1103503965503078436) (lf 69825498701903) (lf 69825498701903)) (node (lf 3350935) (lf 828759099465662500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335429) (lf 3187075) (lf 936857581124190278) (lf 1335429)) (node (lf 125905692565667) (lf 8412616101106624823320) (lf 125905692565667) (lf 125905692565667)) (node (lf 114362699792520) (lf 1026937269984591936) (lf 114362699792520) (lf 114362699792520)) (node (lf 66527500509225) (lf 747672311913824264) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1400971) (lf 1026915282369413164) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 8456241192) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 9150566961834990714964) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 882806691430170636) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 126450682822667) (lf 12013756563) (lf 12013756563)) (node (lf 104465954128022) (lf 8412634126500250615852) (lf 104465954128022) (lf 104465954128022)) (node (lf 66526963769429) (lf 134699570364428) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 7305604289999667413014) (lf 3195163) (lf 3195163))) (node (node (lf 981886983952621706) (lf 1117018059967332363) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 117111478853827) (lf 1035951066443415604) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332690018385) (lf 134701986414640) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162443) (lf 828759099599880230) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 109960223064075) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 9150566928849641881624) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 136347898544192) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 882780300735184904) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 123151745187847) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 1117009263874179112) (lf 7449600047) (lf 7449600047)) (node (lf 14027432137) (lf 9150612001129799385178) (lf 14027432137) (lf 14027432137)) (node (lf 1007709) (lf 76972793987084) (lf 1007709) (lf 1007709))) (node (node (lf 954846693886673028) (lf 109960223506504) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 9150611975841031946284) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357895706) (lf 1103496267847827476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326247) (lf 936831192845123606) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 918817891967893528) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 1116994970222854202) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876195) (lf 134703328460868) (lf 1876195) (lf 1876195)) (node (lf 3490133) (lf 7305703380186586021930) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 1116976279532273688) (lf 1105927) (lf 1105927)) (node (lf 10994466657705893576714) (lf 954857684640038952) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849541) (lf 9150566955237920948296) (lf 121509793849541) (lf 121509793849541)) (node (lf 17181819088) (lf 828743704692031500) (lf 17181819088) (lf 17181819088))) (node (node (lf 1433735) (lf 918836583665713163) (lf 1433735) (lf 1433735)) (node (lf 11215841098488869093392) (lf 900814488306352172) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 16442679400) (lf 14295916691) (lf 14295916691)) (node (lf 2105593) (lf 7010501419716539875348) (lf 2105593) (lf 2105593))) (node (node (lf 1302679) (lf 1008922874092453972) (lf 1302679) (lf 1302679)) (node (lf 11732696719070832476190) (lf 116553870213172) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6241869901) (lf 1103478676064174106) (lf 6241869901) (lf 6241869901)) (node (lf 3375413) (lf 792718203792261146) (lf 3375413) (lf 3375413))) (node (node (lf 532505) (lf 837753097467363352) (lf 532505) (lf 532505)) (node (lf 15503777987) (lf 8412670162993851039802) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076771388835266596) (lf 8255242328) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342687) (lf 104465953390654) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548869) (lf 3342703) (lf 7674737355146901635140) (lf 548869)) (node (lf 15235113123) (lf 837753102030815256) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 1035937872303685696) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857387704486) (lf 7305586267904576503816) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 684626317392527492) (lf 136348770959400) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786292748) (lf 1008908577555300392) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731143) (lf 981896877409255500) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 6272631652368769122316) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 112159514787904) (lf 11879456905) (lf 11879456905)) (node (lf 11363716796102272647188) (lf 1116987273641459756) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9003002017000365523092) (lf 1103463281961631756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 855765300040679444) (lf 3162383) (lf 3162383))) (node (node (lf 101165338624136) (lf 1026943867054456843) (lf 101165338624136) (lf 101165338624136)) (node (lf 1613893) (lf 112158642372660) (lf 1613893) (lf 1613893)) (node (lf 12913153249393756454942) (lf 134702523793446) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3547567) (lf 8191147092427720228900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3416479) (lf 111057654448202) (lf 1597575)) (node (lf 1026915284114751620) (lf 7822338305145354944536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 1008926169741606976) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878251) (lf 792708307113869320) (lf 16040878251) (lf 16040878251))) (node (node (lf 81000834017446539126980612) (lf 94566456066059) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 846771849111306380) (lf 1026930672914726952) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750363153) (lf 9150593983432754987092) (lf 53331750363153) (lf 53331750363153)) (node (lf 13872496543863466164312) (lf 101164465717260) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1677893651) (lf 136348770959424) (lf 1677893651) (lf 1677893651)) (node (lf 16711622809) (lf 8265096202707324796972) (lf 16711622809) (lf 16711622809)) (node (lf 66526426865689) (lf 1103466581033435156) (lf 66526426865689) (lf 66526426865689)) (node (lf 3473693) (lf 738672809240461334) (lf 3473693) (lf 3473693))) (node (node (lf 221197) (lf 1117019160485757030) (lf 221197) (lf 221197)) (node (lf 125908377182403) (lf 1117018059967332404) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517712) (lf 134703731900490) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457357) (lf 891813892429758502) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 83572212170776) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 9150593950447406153752) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 8412634141893413404744) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648386740299874350) (lf 909801897425715208) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 647199) (lf 125351036878859) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 119855223881768) (lf 16040468655) (lf 16040468655)) (node (lf 15101206729) (lf 1117012562812010586) (lf 15101206729) (lf 15101206729)) (node (lf 2105565) (lf 675621313871790100) (lf 2105565) (lf 2105565))) (node (node (lf 10256524826167014998022) (lf 954875280517398604) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295844221082) (lf 1116987274044571692) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733373595) (lf 1103512760522489876) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195179) (lf 6272640667264605274138) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 1026904284635398168) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167501956) (lf 8043681238323460374586) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007363) (lf 1103496271203270726) (lf 15504007363) (lf 15504007363)) (node (lf 3277145) (lf 891806191687614506) (lf 3277145) (lf 3277145)))) (node (node (node (lf 581639) (lf 3489988619) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 1116987273641295912) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 9150593976835685220424) (lf 121510062301325) (lf 121510062301325)) (node (lf 17181573296) (lf 7453151215494289850380) (lf 17181573296) (lf 17181573296))) (node (node (lf 1695919) (lf 981886979388424203) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 1008900880973856812) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1103466580228128776) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 747678907909849108) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346069) (lf 1035944471588290644) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592305) (lf 136347495432244) (lf 4362592305) (lf 4362592305)) (node (lf 794717) (lf 1103496268250480666) (lf 794717) (lf 794717)) (node (lf 3506485) (lf 855768597501820954) (lf 3506485) (lf 3506485))) (node (node (lf 794689) (lf 954846689523826712) (lf 794689) (lf 794689)) (node (lf 44535120453701) (lf 8412697184591615311930) (lf 44535120453701) (lf 44535120453701)) (node (lf 134155788370084) (lf 5534653800828964536328) (lf 134155788370084) (lf 134155788370084)) (node (lf 3375461) (lf 107764488273988) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548875) (lf 3252619) (lf 8781541999571487998020) (lf 548875)) (node (lf 55528894275619) (lf 981868287690801176) (lf 55528894275619) (lf 55528894275619)) (node (lf 99135754527523827993837576) (lf 981896874993221696) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 57731273498697) (lf 7305604282303086018568) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 900803498022609030) (lf 94562295316491) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511147) (lf 109955995140136) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989007) (lf 1008918475173527628) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 738667311682322444) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 119852807749643) (lf 1204243) (lf 1204243)) (node (lf 12416606359) (lf 8265042159511796252716) (lf 12416606359) (lf 12416606359)) (node (lf 14161600663) (lf 1103472078054785036) (lf 14161600663) (lf 14161600663)) (node (lf 3293455) (lf 7674755343157132083220) (lf 3293455) (lf 3293455))) (node (node (lf 6107127827) (lf 1117015861950873696) (lf 6107127827) (lf 6107127827)) (node (lf 55531042054213) (lf 1035944469373550644) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025195727) (lf 1103512761730449446) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342661) (lf 7674737337554715590692) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 9150503878454858579992) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 1026943867054456896) (lf 13893214411) (lf 13893214411)) (node (lf 15973761194) (lf 101164197281800) (lf 15973761194) (lf 15973761194))) (node (node (lf 112711552835717) (lf 9328656436) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 954875276826345512) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 1026937271729553492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17181909236) (lf 7305793435686459179020) (lf 17181909236) (lf 17181909236))) (node (node (lf 5704458261) (lf 1008916274136809479) (lf 5704458261) (lf 5704458261)) (node (lf 34638576050203) (lf 8265123224305089069100) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426767385) (lf 1103475377126588436) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244321) (lf 101165136805910) (lf 3244321) (lf 3244321))) (node (node (lf 761869) (lf 126453166358630) (lf 761869) (lf 761869)) (node (lf 125908377215173) (lf 136347898544180) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709958095056) (lf 16443179112) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244369) (lf 999900283486847014) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074084997) (lf 837753102634795032) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 1026904286380720152) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 8043735289215570313288) (lf 59928551661581) (lf 59928551661581)) (node (lf 1958063) (lf 74773770731528) (lf 1958063) (lf 1958063))) (node (node (lf 1187975) (lf 136347495333895) (lf 1187975) (lf 1187975)) (node (lf 12819226791) (lf 123153758814248) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 9150621011627589025888) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1810621) (lf 828747003763834900) (lf 1810621) (lf 1810621))) (node (node (lf 1252017190627065862) (lf 1035940071326973963) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12685107373) (lf 954865381221548084) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 1103478675795738646) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457325) (lf 6494019610548032061466) (lf 3457325) (lf 3457325))) (node (node (lf 12819095703) (lf 774702702281457688) (lf 12819095703) (lf 12819095703)) (node (lf 12027736542807803314182) (lf 900822188511789114) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 1103496271471706186) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 7305766433879904206896) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 112155286634507) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 109955995041832) (lf 12550791339) (lf 12550791339)) (node (lf 990906280989769868) (lf 1026930674659786824) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974899) (lf 666609717644263436) (lf 974899) (lf 974899))) (node (node (lf 139277) (lf 1026922976333217803) (lf 139277) (lf 139277)) (node (lf 3557187619) (lf 837764092986343468) (lf 3557187619) (lf 3557187619)) (node (lf 51133264076821) (lf 1103478674856214536) (lf 51133264076821) (lf 51133264076821)) (node (lf 3318163) (lf 828759098391920660) (lf 3318163) (lf 3318163))) (node (node (lf 1677893641) (lf 1117009265149542484) (lf 1677893641) (lf 1677893641)) (node (lf 5033730115) (lf 981894675969933364) (lf 5033730115) (lf 5033730115)) (node (lf 15101305051) (lf 1103473179177041956) (lf 15101305051) (lf 15101305051)) (node (lf 3440955) (lf 891797394520850458) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 1035911484024455192) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 9150593969139103825978) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029942616135) (lf 5534689829625983565832) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506533) (lf 936859785516154954) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 107759119564868) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 83571339952152) (lf 29140078338053) (lf 29140078338053)) (node (lf 114912455598217) (lf 1117004865827602496) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273269289) (lf 738665111585325064) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 352267) (lf 954857684640038923) (lf 352267) (lf 352267)) (node (lf 103915460059277) (lf 123151745286184) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 1035940072937799756) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 828755799320117260) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 123154631229504) (lf 10403094675) (lf 10403094675)) (node (lf 12819259543) (lf 900814491930394668) (lf 12819259543) (lf 12819259543)) (node (lf 14094483606) (lf 882782501033508876) (lf 14094483606) (lf 14094483606)) (node (lf 3227927) (lf 1071938082557329428) (lf 3227927) (lf 3227927))) (node (node (lf 120409073901723) (lf 123153758814219) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681115941660810297348) (lf 1026940568519524404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967070879) (lf 1103486374122078256) (lf 14967070879) (lf 14967070879)) (node (lf 3260743) (lf 999889283538681892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 10847144904496058220550) (lf 8412670144302153367576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698537163) (lf 1035953265466703936) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 855758702970912776) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891447050372) (lf 116557292929076) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228243499) (lf 112158642372648) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573321) (lf 8412724223781565628506) (lf 123709085573321) (lf 123709085573321)) (node (lf 1040507) (lf 891789697939456012) (lf 1040507) (lf 1040507))) (node (node (lf 117108257235077) (lf 1035937874518523976) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104749883086422042) (lf 8412724198492798189612) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 1103489670777962516) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 7305793441184017317910) (lf 3211559) (lf 3211559))) (node (node (lf 253975) (lf 83566373699608) (lf 253975) (lf 253975)) (node (lf 117111747289221) (lf 981886979388473402) (lf 117111747289221) (lf 117111747289221)) (node (lf 140752589652176) (lf 1103503967247908926) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375445) (lf 7305793449980110340134) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 954846692946640920) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331929636) (lf 94561490010152) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 100344827939109294114897932) (lf 9150539933640156676168) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248936145) (lf 6051198665889813790732) (lf 17248936145) (lf 17248936145))) (node (node (lf 1302667) (lf 102263641604154) (lf 1302667) (lf 1302667)) (node (lf 35737416622121) (lf 1117019159478976552) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107586579) (lf 1035953267077333092) (lf 6107586579) (lf 6107586579)) (node (lf 14093884496544902529118) (lf 7453178241490100633620) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671562903) (lf 981901273039798283) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 1116994970222805044) (lf 69823350956063) (lf 69823350956063)) (node (lf 999919527894007962) (lf 1103496267982045206) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 765696604954247194) (lf 3244337) (lf 3244337))) (node (node (lf 253977) (lf 7822194189957278826520) (lf 253977) (lf 253977)) (node (lf 13893181639) (lf 9150503897146556252218) (lf 13893181639) (lf 13893181639)) (node (lf 59930162274341) (lf 134704133898320) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211615) (lf 7674737344151785357360) (lf 3211615) (lf 3211615)))) (node (node (node (lf 79791760533807327459983364) (lf 119852807553035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 123151745187880) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 8043735291414593568844) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 675616916899020812) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 1116994970222805003) (lf 3288473609) (lf 3288473609)) (node (lf 1532083) (lf 8412553061706957799468) (lf 1532083) (lf 1532083)) (node (lf 102762974726248130400632852) (lf 1103490769484300296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3178761) (lf 882806691967041556) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 1008926172627337306) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161584323) (lf 1117002666804314164) (lf 14161584323) (lf 14161584323)) (node (lf 15101305037) (lf 1103490771363348516) (lf 15101305037) (lf 15101305037)) (node (lf 3244351) (lf 1071941381092212762) (lf 3244351) (lf 3244351))) (node (node (lf 11208532131) (lf 7379535382582227583000) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 1026922978078392378) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798918) (lf 7231790284410349322248) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457383) (lf 122058139484248) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 90117) (lf 3260783) (lf 891817186803892286) (lf 90117)) (node (lf 12013854883) (lf 8412553050711841521688) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 981894675969933376) (lf 57730333745221) (lf 57730333745221)) (node (lf 127008828350631) (lf 5682272789415183171592) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 110510650499205) (lf 126452897726504) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416781) (lf 102258876825640) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 8265123241897275113548) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 7305604284502109274124) (lf 2007251) (lf 2007251))) (node (node (lf 9731940489) (lf 109960223064128) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 981879282807078956) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 134699302060040) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326217) (lf 999900282278887444) (lf 3326217) (lf 3326217))) (node (node (lf 101165338640532) (lf 119855223881739) (lf 101165338640532) (lf 101165338640532)) (node (lf 14161633475) (lf 1026932871938015284) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701855) (lf 134701181108260) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408193) (lf 7231916400593078714404) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597573) (lf 3219847) (lf 108858631192646) (lf 1597573)) (node (lf 125905692565637) (lf 8486403077401597247512) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362699776136) (lf 1035944469373550656) (lf 114362699776136) (lf 114362699776136)) (node (lf 13282128667113555558440) (lf 828755799051681800) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1663115) (lf 1035922479140667403) (lf 1663115) (lf 1663115)) (node (lf 846773498580123812) (lf 918844280247222312) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 981901275455766612) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 891813890684928012) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161240211) (lf 136347495432199) (lf 14161240211) (lf 14161240211)) (node (lf 101167016493206) (lf 9150503889449974857772) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332287332377) (lf 1103503963892465676) (lf 53332287332377) (lf 53332287332377)) (node (lf 3375389) (lf 7453178242589612261398) (lf 3375389) (lf 3375389))) (node (node (lf 981886983751221386) (lf 1117018061242564708) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907571876035) (lf 1117015860944044084) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510338137) (lf 134702926594110) (lf 6510338137) (lf 6510338137)) (node (lf 3195211) (lf 792724800862027814) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 83565568262151) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 981868290106933272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162635) (lf 7822338331533634011208) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438291535) (lf 7674737322161552801800) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385035) (lf 123151745187851) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 116556688949288) (lf 11879702699) (lf 11879702699)) (node (lf 15101206733) (lf 1026940570264436826) (lf 15101206733) (lf 15101206733)) (node (lf 893021) (lf 1071933684510818316) (lf 893021) (lf 893021))) (node (node (lf 116558232961156) (lf 109959619084299) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911211163) (lf 1026915281496997932) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 134700107235348) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3408169) (lf 82470352125974) (lf 3408169) (lf 3408169))) (node (node (lf 6375596059) (lf 954846689523728408) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 102263037624378) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789635) (lf 1103503967650562116) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 792726999885283370) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 1116976279800709144) (lf 73735) (lf 73735)) (node (lf 10994520702001000833034) (lf 1008900880973791272) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 112713566560397) (lf 981894678385999944) (lf 112713566560397) (lf 112713566560397)) (node (lf 17181819056) (lf 7010429357724455305228) (lf 17181819056) (lf 17181819056))) (node (node (lf 1695879) (lf 918836587893719098) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 918828887084269612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794259) (lf 1103458883646619656) (lf 1794259) (lf 1794259)) (node (lf 17249018081) (lf 738671708655091732) (lf 17249018081) (lf 17249018081))) (node (node (lf 1253401) (lf 1026937272333533268) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 119852807749684) (lf 12819325103) (lf 12819325103)) (node (lf 761947) (lf 134702523695130) (lf 761947) (lf 761947)) (node (lf 3391797) (lf 855785094605422618) (lf 3391797) (lf 3391797))) (node (node (lf 794649) (lf 83567179104280) (lf 794649) (lf 794649)) (node (lf 15503843527) (lf 9150539925943575281722) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304034852) (lf 134705073422430) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408225) (lf 104465953521726) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 891820484265033796) (lf 548871)) (node (lf 8338730055520019054755) (lf 900803493190172696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 1117002666804314176) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008761233574) (lf 7674521149379438624776) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 7379382255801213173892) (lf 8456044555) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532857727317475340) (lf 1026922976333217832) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 8412724216084984234060) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 6493992581253686394892) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 116557292929088) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461588500) (lf 7527172396562072010796) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1098999269653250196) (lf 666609718919331852) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211535) (lf 882786896731209748) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1026943869671735392) (lf 1269787) (lf 1269787)) (node (lf 46734412128323) (lf 981901273039798324) (lf 46734412128323) (lf 46734412128323)) (node (lf 12913288357932668928030) (lf 1103490771497566246) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178821) (lf 101166076461092) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 3441021) (lf 114356189331536) (lf 1204363)) (node (lf 125355399856260) (lf 8043699234030272217112) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175202411205714526218) (lf 1026940568519524416) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040681643) (lf 855785093397463048) (lf 16040681643) (lf 16040681643))) (node (node (lf 95117487743109) (lf 102258474123275) (lf 95117487743109) (lf 95117487743109)) (node (lf 846773498580074636) (lf 1035937872303685672) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 101553310987325458780586000) (lf 1008922873220038740) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583272) (lf 101164465848332) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3556941843) (lf 8456241163) (lf 3556941843) (lf 3556941843)) (node (lf 16644513944) (lf 8412670155297269645356) (lf 16644513944) (lf 16644513944)) (node (lf 66526963769417) (lf 1103472078591655956) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490077) (lf 828753600967917590) (lf 3490077) (lf 3490077))) (node (node (lf 761883) (lf 1117019159478976523) (lf 761883) (lf 761883)) (node (lf 117111747322053) (lf 125352782102580) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025212113) (lf 134704134553680) (lf 123710025212113) (lf 123710025212113)) (node (lf 3490125) (lf 909828290939273254) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 83571943833624) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 1008889887871205400) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 8486421118188385828936) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538181550126) (lf 936823495189987336) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647215) (lf 125353654517812) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 1026943867054456872) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 8486529217773582450784) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105533) (lf 675621314945531924) (lf 2105533) (lf 2105533))) (node (node (lf 10256524826167014998022) (lf 981896874993221643) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295844155546) (lf 102258876825652) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 1103472078725873686) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244331) (lf 828753601236353050) (lf 3244331) (lf 3244331))) (node (node (lf 10671579287) (lf 1035911484024356888) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 8265042167208377647162) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 134703462678598) (lf 15504007331) (lf 15504007331)) (node (lf 3342681) (lf 93465468403754) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122439) (lf 102258474024971) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 94566456066088) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793800333) (lf 1008916276150272072) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007735) (lf 7674512144379207122956) (lf 1007735) (lf 1007735))) (node (node (lf 7600842271574581133446) (lf 981886982677020730) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 1026915279751774252) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 1103472077786349576) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 828755799856988180) (lf 3252619) (lf 3252619))) (node (node (lf 1677910025) (lf 1035944469373550603) (lf 1677910025) (lf 1677910025)) (node (lf 175926223028272) (lf 8456241204) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820749) (lf 84670247796762) (lf 6241820749) (lf 6241820749)) (node (lf 3522869) (lf 7305793443383040573466) (lf 3522869) (lf 3522869))) (node (node (lf 6510092313) (lf 981868287690702872) (lf 6510092313) (lf 6510092313)) (node (lf 48933166964805) (lf 981886981804605498) (lf 48933166964805) (lf 48933166964805)) (node (lf 1099004218327990436) (lf 5682227753418909384712) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391845) (lf 936857586492899398) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 936856480538820676) (lf 286739)) (node (lf 29140078370853) (lf 1008889885857677336) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614661) (lf 1008918473160097856) (lf 114912455614661) (lf 114912455614661)) (node (lf 57731273498665) (lf 7453178234893030866952) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1138699) (lf 900814492802809900) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 112155286831144) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 9150611993433217990732) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 828753600296828940) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 123151745286151) (lf 1543675923) (lf 1543675923)) (node (lf 12819308711) (lf 8412616112101741101100) (lf 12819308711) (lf 12819308711)) (node (lf 14966907031) (lf 738667312957390860) (lf 14966907031) (lf 14966907031)) (node (lf 3326223) (lf 909808494495481876) (lf 3326223) (lf 3326223))) (node (node (lf 6107389979) (lf 1117015860944044043) (lf 6107389979) (lf 6107389979)) (node (lf 55531042086981) (lf 1117009263874179124) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321423) (lf 134702523826218) (lf 15101321423) (lf 15101321423)) (node (lf 3162439) (lf 891802892078989348) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 918817895323631640) (lf 56628003282983) (lf 56628003282983)) (node (lf 120410282221763) (lf 1035951066443415616) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973564586) (lf 101164197412872) (lf 15973564586) (lf 15973564586))) (node (node (lf 774698310208405636) (lf 109960223064116) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259887) (lf 1008918473160097832) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632368042000) (lf 9150621005030519259220) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140754200461496) (lf 882782498684698636) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 46732801155093) (lf 1026930675263766600) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 8412697176895033917484) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691792317210304249880) (lf 1103478675661520916) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277089) (lf 101165136936982) (lf 3277089) (lf 3277089))) (node (node (lf 1279072873453092876) (lf 136347898544139) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111478853765) (lf 900822184887844922) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589668572) (lf 1103489673596534846) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260753) (lf 101166210678822) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221568645) (lf 837753102903230488) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 9150620972045170425880) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 8265096218100487585864) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911055) (lf 1071931485487562760) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 136347495333899) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 1035953265466703912) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1035951068054077536) (lf 1728595) (lf 1728595)) (node (lf 140753864720572) (lf 7010456383720266088468) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 87421443301523) (lf 1117004865827602443) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685099180) (lf 981886979388424244) (lf 12685099180) (lf 12685099180)) (node (lf 999920078253867162) (lf 134702523662358) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522861) (lf 828755800259641370) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 774702703086764056) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 7822338323837052616762) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 59930430971973) (lf 134703731245130) (lf 59930430971973) (lf 59930430971973)) (node (lf 3490139) (lf 855780692129726512) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 116557292929064) (lf 1122313) (lf 1122313)) (node (lf 12550758563) (lf 112155286732840) (lf 12550758563) (lf 12550758563)) (node (lf 990904631520952460) (lf 9150620998433449492552) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007715) (lf 8781316788803793485836) (lf 1007715) (lf 1007715))) (node (node (lf 3288473613) (lf 1026922978950807610) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 7379535393577343860780) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 134702523547656) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 792714904183635988) (lf 3449251) (lf 3449251))) (node (node (lf 5972893717) (lf 116556688949259) (lf 5972893717) (lf 5972893717)) (node (lf 5033746499) (lf 1008916274136809524) (lf 5033746499) (lf 5033746499)) (node (lf 14832853205) (lf 1103478676735262756) (lf 14832853205) (lf 14832853205)) (node (lf 3506491) (lf 891797395594592282) (lf 3506491) (lf 3506491))) (node (node (lf 2885984291) (lf 1116976278525083672) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 1008908579568877626) (lf 57729796874311) (lf 57729796874311)) (node (lf 61029942616103) (lf 5682263782215928414216) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539301) (lf 111063023157322) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3473785) (lf 1071964470836396100) (lf 1106053)) (node (lf 55528894341157) (lf 7527172385566955733016) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362699792580) (lf 112158642372672) (lf 114362699792580) (lf 114362699792580)) (node (lf 66527500738633) (lf 738665112659066888) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 614411) (lf 981879282806915083) (lf 614411) (lf 614411)) (node (lf 103915728511141) (lf 125351036977192) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972615) (lf 1117004866230616140) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 765688908372852748) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 125353386082368) (lf 12013707411) (lf 12013707411)) (node (lf 12013854871) (lf 7822338316140471222316) (lf 12013854871) (lf 12013854871)) (node (lf 14899789974) (lf 1103490769752735756) (lf 14899789974) (lf 14899789974)) (node (lf 3277079) (lf 999880488116797460) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 1035953267681312868) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115943859833552900) (lf 1117012562409111604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1008928926708908190) (lf 1103489672657010736) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293511) (lf 90166933520420) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 10847144907794660253702) (lf 8486457120597125791768) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14698504387) (lf 1117018059967332416) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 7305793433487435923464) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 116553870114827) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1008922871206674472) (lf 7449468971) (lf 7449468971)) (node (lf 14027448521) (lf 8486511200076538052698) (lf 14027448521) (lf 14027448521)) (node (lf 1007707) (lf 891789699013197836) (lf 1007707) (lf 1007707))) (node (node (lf 83572884127876) (lf 1035937872303685643) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559963) (lf 9150593961442522431532) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 882786899080019988) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 7674737329858134196246) (lf 3227943) (lf 3227943))) (node (node (lf 516127) (lf 837753097467265048) (lf 516127) (lf 516127)) (node (lf 125907840311429) (lf 1008908577555349562) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859683) (lf 134702925938750) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 7674737338654227218470) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 954846693215076376) (lf 11074183301) (lf 11074183301)) (node (lf 10920940892388331913224) (lf 94562295316520) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912724082885) (lf 954873080621727816) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248936113) (lf 6124985642184786214924) (lf 17248936113) (lf 17248936113))) (node (node (lf 1433739) (lf 102258876825611) (lf 1433739) (lf 1433739)) (node (lf 35737416605737) (lf 126452293746728) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 1117018060370149476) (lf 1745107) (lf 1745107)) (node (lf 14093884496544902529086) (lf 693635712381304852) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671562903) (lf 1008922871206674439) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705567) (lf 102263037575220) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 134700241453078) (lf 1810525) (lf 1810525)) (node (lf 3260721) (lf 765696606027989018) (lf 3260721) (lf 3260721))) (node (node (lf 532511) (lf 8264916047727113371672) (lf 532511) (lf 532511)) (node (lf 127007486189767) (lf 918836587021303866) (lf 127007486189767) (lf 127007486189767)) (node (lf 107598678076773038304280644) (lf 1103512764549021776) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244383) (lf 891809490222497840) (lf 3244383) (lf 3244383)))) (node (node (node (lf 79791760605864921497911300) (lf 123151745089543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 125351036878888) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 8265096220299510841420) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 6051225687487578062860) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 1116994971498381370) (lf 5435957257) (lf 5435957257)) (node (lf 1466531) (lf 9150422824656682041388) (lf 1466531) (lf 1466531)) (node (lf 102762974726246480931749908) (lf 1103492968507588616) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211529) (lf 891813891221798932) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 1026940568519524363) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235326147) (lf 109959619084340) (lf 15235326147) (lf 15235326147)) (node (lf 14832804045) (lf 1103492970386636836) (lf 14832804045) (lf 14832804045)) (node (lf 3277119) (lf 828753601907441700) (lf 3277119) (lf 3277119))) (node (node (lf 11476967587) (lf 7527109335172172431384) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 9150620990736868098106) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118798886) (lf 7305577260705321746440) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309929) (lf 12348883032) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 104460584681534) (lf 155653)) (node (lf 15235080355) (lf 8486340027006813945880) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1008916274136809536) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143297191) (lf 828744803935240200) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 110511187370117) (lf 126450682626059) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068262641749675245580) (lf 900822184887795752) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 8412697194487219961932) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 7453178237092054122508) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 109960491499584) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703204) (lf 1008900880973955116) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1098999269653364884) (lf 1103512759717183496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195149) (lf 101165002719252) (lf 3195149) (lf 3195149))) (node (node (lf 828746454143238280) (lf 119856096591962) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15235375299) (lf 1035940071326974004) (lf 15235375299) (lf 15235375299)) (node (lf 69825364451407) (lf 1103512761596231716) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440961) (lf 7305703376888051138596) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204359) (lf 3375485) (lf 1071965570348154950) (lf 1204359)) (node (lf 94569074278532) (lf 9150485864056349065240) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 1117009263874179136) (lf 1663051) (lf 1663051)) (node (lf 13282196222757233557544) (lf 765686709349597192) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1155085) (lf 1116987273641295883) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 954873077803057192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 8412724220483030745172) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 909828289194442764) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 136348502523968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104465954029718) (lf 918828890439909420) (lf 104465954029718) (lf 104465954029718)) (node (lf 66526426865737) (lf 134699570495500) (lf 66526426865737) (lf 66526426865737)) (node (lf 3391773) (lf 693636811892932630) (lf 3391773) (lf 3391773))) (node (node (lf 8043618172539877081226) (lf 125352782102539) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747289283) (lf 123153758814260) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510338129) (lf 134703329247300) (lf 6510338129) (lf 6510338129)) (node (lf 3244363) (lf 855785095410728998) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 83571943735320) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 8412724187497681911832) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 8043699260418551283784) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 891787498916200456) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647179) (lf 123154631229492) (lf 647179) (lf 647179)) (node (lf 11879702695) (lf 1008926169741606952) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 9150621008329054142554) (lf 123709085556881) (lf 123709085556881)) (node (lf 1711434936395595868) (lf 999876090070286348) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 116558434312324) (lf 109960491941960) (lf 116558434312324) (lf 116558434312324)) (node (lf 102816351084699) (lf 9150620983040286703660) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 1103503964429336596) (lf 122610379350219) (lf 122610379350219)) (node (lf 3457321) (lf 7305649328194964455450) (lf 3457321) (lf 3457321))) (node (node (lf 4228112407) (lf 981868287690604568) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 7527172404258653405242) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789603) (lf 134703328591940) (lf 15369789603) (lf 15369789603)) (node (lf 3178841) (lf 101166479114282) (lf 3178841) (lf 3178841)))) (node (node (node (lf 188423) (lf 83571944439832) (lf 188423) (lf 188423)) (node (lf 10994520702000933650442) (lf 1026915279751708712) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849485) (lf 8412724213885960978504) (lf 121509793849485) (lf 121509793849485)) (node (lf 15973613744) (lf 7231790286609372577804) (lf 15973613744) (lf 15973613744))) (node (node (lf 1433759) (lf 954865384644313146) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681310224) (lf 954857684640104492) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728707) (lf 1103463281693196296) (lf 1728707) (lf 1728707)) (node (lf 2105569) (lf 738671709728833556) (lf 2105569) (lf 2105569))) (node (node (lf 1677910037) (lf 1026937269984591883) (lf 1677910037) (lf 1677910037)) (node (lf 12819325087) (lf 123151745286196) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 1103486372645683226) (lf 6510321749) (lf 6510321749)) (node (lf 3424565) (lf 101165405241370) (lf 3424565) (lf 3424565))) (node (node (lf 532497) (lf 900803493190074392) (lf 532497) (lf 532497)) (node (lf 8486430125394151096454) (lf 954865384040333370) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 125909316706469) (lf 134706147213416) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440993) (lf 909834889216999492) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 8191246189211708604484) (lf 155659)) (node (lf 1351717) (lf 918817891968090136) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 109959619084352) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857387475110) (lf 675614716802023432) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 900799099506311300) (lf 94561490010123) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786243596) (lf 1035930175722176552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448523) (lf 8486511192379956658252) (lf 14027448523) (lf 14027448523)) (node (lf 134155586912434) (lf 7010501415318493364236) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 14027202705) (lf 116553870213131) (lf 14027202705) (lf 14027202705)) (node (lf 12819308723) (lf 7822320301741961707564) (lf 12819308723) (lf 12819308723)) (node (lf 14967005383) (lf 1103464381473275916) (lf 14967005383) (lf 14967005383)) (node (lf 3244303) (lf 891794095985967124) (lf 3244303) (lf 3244303))) (node (node (lf 3959676955) (lf 1035951068658057312) (lf 3959676955) (lf 3959676955)) (node (lf 46734412161093) (lf 1008922871206674484) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913288357382577569822) (lf 134701315194918) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195205) (lf 855774095059959844) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 3473789) (lf 999913473465630800) (lf 1335435)) (node (lf 1026915284114751620) (lf 8265060162915189489688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 1117012562409111616) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15235375275) (lf 891813890416492552) (lf 15235375275) (lf 15235375275))) (node (node (lf 112709673787525) (lf 9060220980) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 1117002666804314152) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 8486529211176512684116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583256) (lf 7305766414088694906892) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5704425491) (lf 9329164352) (lf 5704425491) (lf 5704425491)) (node (lf 1531963) (lf 9150539918246993887276) (lf 1531963) (lf 1531963)) (node (lf 53332287234073) (lf 738671711003901972) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522845) (lf 765694407004733462) (lf 3522845) (lf 3522845))) (node (node (lf 1812111373) (lf 1117019160754192486) (lf 1812111373) (lf 1812111373)) (node (lf 125907840344261) (lf 1117019159478976564) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490641) (lf 16443179096) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178833) (lf 936849888703545382) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 83566373568523) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 8486529178191163850776) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 9150503904843137646664) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 936823496263729160) (lf 1958119) (lf 1958119))) (node (node (lf 81605370723245044590002182) (lf 126450682724359) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1035951066443415592) (lf 12819226795) (lf 12819226795)) (node (lf 14027399313) (lf 9150612004428334268512) (lf 14027399313) (lf 14027399313)) (node (lf 2007261) (lf 6051225691885624573972) (lf 2007261) (lf 2007261))) (node (node (lf 1252013892092182534) (lf 1026932871938015243) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 846779546229620890) (lf 900822184887795764) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 1103473178237517846) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309867) (lf 7305658335394219212826) (lf 3309867) (lf 3309867))) (node (node (lf 12819095707) (lf 1116976278524985368) (lf 12819095707) (lf 12819095707)) (node (lf 12027628456416746422278) (lf 8412616119798322495546) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1859779) (lf 134703462809670) (lf 1859779) (lf 1859779)) (node (lf 3359067) (lf 101166881636400) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 4295294987) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 102258474123304) (lf 11611234467) (lf 11611234467)) (node (lf 990906280989769924) (lf 8486529204579442917448) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974947) (lf 666609716570521612) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1008908580172857402) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1116987273641361452) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1103473177297993736) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 7453250299084138692628) (lf 3260675) (lf 3260675))) (node (node (lf 5972893719) (lf 1117009264881107028) (lf 5972893719) (lf 5972893719)) (node (lf 1597507) (lf 918844280247222324) (lf 1597507) (lf 1597507)) (node (lf 761941) (lf 134700509888538) (lf 761941) (lf 761941)) (node (lf 3359035) (lf 7453376403172240179226) (lf 3359035) (lf 3359035))) (node (node (lf 10625756967207314849808) (lf 1008889885857579032) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 57729259987013) (lf 8412724206189379584058) (lf 57729259987013) (lf 57729259987013)) (node (lf 134155788124324) (lf 828739306377019400) (lf 134155788124324) (lf 134155788124324)) (node (lf 3424613) (lf 108864000032838) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 936856481612562500) (lf 548883)) (node (lf 55528357437477) (lf 1026904284635594776) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514274869385) (lf 1026932871938015296) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500755017) (lf 693629115311538184) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 106507) (lf 918828887084204043) (lf 106507) (lf 106507)) (node (lf 103915460059301) (lf 116553870213160) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893198023) (lf 1026932873683042380) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 7305658327697637818380) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 123154362794048) (lf 1812127763) (lf 1812127763)) (node (lf 12819308695) (lf 8486403088396713525292) (lf 12819308695) (lf 12819308695)) (node (lf 14899888326) (lf 134702523580428) (lf 14899888326) (lf 14899888326)) (node (lf 3162391) (lf 936830093333495828) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 1117015862219309152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926090784102505085681668) (lf 116556688949300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321375) (lf 134701583630378) (lf 15101321375) (lf 15101321375)) (node (lf 3211591) (lf 891802893152731172) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 8043735262827291246616) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758980291) (lf 1117015860944044096) (lf 13758980291) (lf 13758980291)) (node (lf 15168258218) (lf 1071957875511640072) (lf 15168258218) (lf 15168258218))) (node (node (lf 918813498284261508) (lf 112155286732811) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449485359) (lf 1026932871938015272) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 1035944470984310868) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712106168) (lf 7453376395475658784780) (lf 16712106168) (lf 16712106168))) (node (node (lf 5704687637) (lf 1026930672914726923) (lf 5704687637) (lf 5704687637)) (node (lf 11585104751532957909018) (lf 9150566939844758159404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12691900403601361141784) (lf 134702523645972) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195173) (lf 7305766419586253045782) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 136348771008632) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 918836583665762362) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564942032) (lf 1103496270666399806) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293521) (lf 1071957877524906022) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10000375941) (lf 83567178874887) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 1035911485635477528) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344237589254090412032012) (lf 8412670170690432434248) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911023) (lf 5534689831825006821388) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 136348770959412) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 1117018059967332392) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1117015861346893920) (lf 6107603027) (lf 6107603027)) (node (lf 69826975227999) (lf 7231817312605183361044) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10268893331) (lf 1117004867103031372) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 1008908577555300404) (lf 1564735) (lf 1564735)) (node (lf 999920078253801626) (lf 1103486372377247766) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178801) (lf 7305676349792728727578) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 7379472332187444281368) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 8265060181606887161914) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930430971941) (lf 134704133767248) (lf 59930430971941) (lf 59930430971941)) (node (lf 3539291) (lf 7305793455477668479024) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40134926082057) (lf 116553870016523) (lf 40134926082057) (lf 40134926082057)) (node (lf 6862972516324592599178) (lf 116553870114856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 990906280989720716) (lf 1035937873914544200) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1007699) (lf 7305586270103599759372) (lf 1007699) (lf 1007699))) (node (node (lf 5435957261) (lf 1035930175722176523) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 7527109346167288709164) (lf 3959840803) (lf 3959840803)) (node (lf 51132995510293) (lf 1103486371437723656) (lf 51132995510293) (lf 51132995510293)) (node (lf 3514795) (lf 792714905257377812) (lf 3514795) (lf 3514795))) (node (node (lf 48929945329673) (lf 116557561708628) (lf 48929945329673) (lf 48929945329673)) (node (lf 13356277955) (lf 1026930672914726964) (lf 13356277955) (lf 13356277955)) (node (lf 14832853197) (lf 134702523777060) (lf 14832853197) (lf 14832853197)) (node (lf 3522875) (lf 909811793030365210) (lf 3522875) (lf 3522875))) (node (node (lf 2886000675) (lf 83571339853848) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 8486529196882861523002) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273252903) (lf 828743704423596040) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359079) (lf 111063023288394) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 909835983359918150) (lf 1138821)) (node (lf 55528894275589) (lf 7822320290746845429784) (lf 55528894275589) (lf 55528894275589)) (node (lf 936859236700815496) (lf 981901273039798336) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500738601) (lf 828753600028393480) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155211) (lf 1008900880973791243) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 126450682822696) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 8265123246295321624660) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 7305703363693911605260) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 125351036977163) (lf 14161191059) (lf 14161191059)) (node (lf 12819161239) (lf 8043699245025388494892) (lf 12819161239) (lf 12819161239)) (node (lf 122059885166742) (lf 1103492968776024076) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293463) (lf 1071938082557460500) (lf 3293463) (lf 3293463))) (node (node (lf 837756402512576650) (lf 1035953265466703883) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115943860034904068) (lf 119855223881780) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1843297) (lf 134701986283568) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 1071946878650351652) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 9150539907251877609496) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 125352782102592) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315497005) (lf 7674728314962298044424) (lf 7315497005) (lf 7315497005))) (node (node (lf 385041) (lf 116557561364532) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 1026937269984591912) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 9150593986731289870426) (lf 15101206735) (lf 15101206735)) (node (lf 1007675) (lf 8781541968785162420236) (lf 1007675) (lf 1007675))) (node (node (lf 954846693886673028) (lf 1117002667811340360) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103916399648939) (lf 1008900882987483180) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 1103490770289606676) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260711) (lf 891795195497594902) (lf 3260711) (lf 3260711))) (node (node (lf 778271) (lf 83567179005976) (lf 778271) (lf 778271)) (node (lf 125908377182341) (lf 1026922976333267002) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040483) (lf 1103490773510832196) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 891803991590617126) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 1008889888475185176) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 900814488306286632) (lf 1400875) (lf 1400875)) (node (lf 121510062301387) (lf 8265123239698251857992) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040730801) (lf 6272559594774731063308) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695883) (lf 102263910039610) (lf 1695883) (lf 1695883)) (node (lf 35737416572945) (lf 136347898544168) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698586323) (lf 1117019159881777254) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544902398014) (lf 6493992585651732906004) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1253527) (lf 1008922873824018516) (lf 1253527) (lf 1253527)) (node (lf 11732417495893935505438) (lf 109955995140148) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321755) (lf 134700241584150) (lf 6510321755) (lf 6510321755)) (node (lf 3309873) (lf 7453277323980437848090) (lf 3309873) (lf 3309873))) (node (node (lf 794655) (lf 8412490000317058220056) (lf 794655) (lf 794655)) (node (lf 15503794375) (lf 8043735281518988918842) (lf 15503794375) (lf 15503794375)) (node (lf 107598678076773038304280612) (lf 134705073340504) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277151) (lf 936845486496284720) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760605869319544422404) (lf 123154362794024) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 126450682724392) (lf 59926672416811) (lf 59926672416811)) (node (lf 6376005711) (lf 8412670172889455689804) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 6272586616372495335436) (lf 679987) (lf 679987))) (node (node (lf 401425) (lf 102263037575179) (lf 401425) (lf 401425)) (node (lf 1466515) (lf 900814488306450476) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400518164) (lf 1103496267042521096) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3227913) (lf 909828289731313684) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462601) (lf 1035947767908483083) (lf 101715094462601) (lf 101715094462601)) (node (lf 13624729795) (lf 954875276826345524) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 1103496268921569316) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 747687705076613156) (lf 3309887) (lf 3309887))) (node (node (lf 12013838499) (lf 7822257240352062128152) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 1116994970625966138) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214755541699262988326) (lf 7674512142180183867400) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342697) (lf 130854232637528) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 7453376426261984362564) (lf 286725)) (node (lf 12013887651) (lf 9150422813661565763608) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 1026930672914726976) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857387704518) (lf 7231799291609604079624) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 110511187435657) (lf 126453166161960) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532859376786292772) (lf 918836583665713192) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989319) (lf 9150566957436944203852) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 693631314334793740) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 112155286831115) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703188) (lf 1026915279751872556) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1098995421161226388) (lf 666609718516678668) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244301) (lf 855765298966937620) (lf 3244301) (lf 3244301))) (node (node (lf 101165338640520) (lf 1026943869403299936) (lf 101165338640520) (lf 101165338640520)) (node (lf 8338874188302428700867) (lf 1117004865827602484) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451359) (lf 1103478676869480486) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522881) (lf 792723700276658212) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 3391869) (lf 936859780147445834) (lf 1335431)) (node (lf 125355869642914) (lf 900803496814116888) (lf 125355869642914) (lf 125355869642914)) (node (lf 50032947060803) (lf 116556688949312) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040878283) (lf 828759097586614280) (lf 16040878283) (lf 16040878283))) (node (node (lf 5167751181) (lf 1116987274916986924) (lf 5167751181) (lf 5167751181)) (node (lf 846773498580123788) (lf 1008916274136809512) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750395977) (lf 8486511196778003169364) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528440295513) (lf 936849886958714892) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1220629) (lf 136347495432203) (lf 1220629) (lf 1220629)) (node (lf 104465551376534) (lf 8043735273822407524396) (lf 104465551376534) (lf 104465551376534)) (node (lf 48933972287513) (lf 1103464382010146836) (lf 48933972287513) (lf 48933972287513)) (node (lf 3440925) (lf 693636812966674454) (lf 3440925) (lf 3440925))) (node (node (lf 221205) (lf 125353654730852) (lf 221205) (lf 221205)) (node (lf 125907840311491) (lf 1035953265466703924) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510288977) (lf 134703463465030) (lf 6510288977) (lf 6510288977)) (node (lf 3391821) (lf 882806693175001126) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 83565568262155) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 8486511163792654336024) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 8265060189303468556360) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648378493358686254) (lf 891787499989942280) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 385055) (lf 125353386082356) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 1117012562409111592) (lf 12819243183) (lf 12819243183)) (node (lf 14027432081) (lf 1035947769519194202) (lf 14027432081) (lf 14027432081)) (node (lf 2105589) (lf 828744804740546580) (lf 2105589) (lf 2105589))) (node (node (lf 1237015) (lf 954875276826345483) (lf 1237015) (lf 1237015)) (node (lf 855787295844221098) (lf 1035922480751755308) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350171) (lf 134700107366420) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162411) (lf 738675007189975066) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 1008889885857480728) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 7822320309438543102010) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892579) (lf 1103512763743715396) (lf 1892579) (lf 1892579)) (node (lf 3227993) (lf 7674737340853250474026) (lf 3227993) (lf 3227993)))) (node (node (node (lf 319495) (lf 9060122664) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 1035922479140667432) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 8486511190180933402696) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753461969072) (lf 7305577262904345001996) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1695903) (lf 954865381221548043) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 981879282806980652) (lf 11879702701) (lf 11879702701)) (node (lf 1728659) (lf 1103464381204840456) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 828753600833699860) (lf 3187075) (lf 3187075))) (node (node (lf 13745439023113) (lf 1026937272601968724) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015844126878) (lf 125351036977204) (lf 105015844126878) (lf 105015844126878)) (node (lf 6510321741) (lf 1103489671180615706) (lf 6510321741) (lf 6510321741)) (node (lf 3473717) (lf 101165405372442) (lf 3473717) (lf 3473717))) (node (node (lf 794641) (lf 918817891967991832) (lf 794641) (lf 794641)) (node (lf 1646665) (lf 8265123232001670463546) (lf 1646665) (lf 1646665)) (node (lf 134155788370116) (lf 5460866824533992112136) (lf 134155788370116) (lf 134155788370116)) (node (lf 3514795) (lf 936856486981271620) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 891820485338775620) (lf 286731)) (node (lf 29139809902627) (lf 954846689523925016) (lf 29139809902627) (lf 29139809902627)) (node (lf 57730333745161) (lf 954875276826345536) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 6272586614173472079880) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 900803497552822404) (lf 837764092583575563) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 1116994970222805032) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448519) (lf 9150593979034708475980) (lf 14027448519) (lf 14027448519)) (node (lf 2007157) (lf 738667310608580620) (lf 2007157) (lf 2007157))) (node (node (lf 936845489248239752) (lf 116557561364544) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12416606375) (lf 8043681230626878980140) (lf 12416606375) (lf 12416606375)) (node (lf 14967005335) (lf 1103466580496564236) (lf 14967005335) (lf 14967005335)) (node (lf 3260687) (lf 891794097059708948) (lf 3260687) (lf 3260687))) (node (node (lf 3959644179) (lf 1035951066443415563) (lf 3959644179) (lf 3959644179)) (node (lf 55530505183301) (lf 1026937269984591924) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321435) (lf 134701315325990) (lf 15101321435) (lf 15101321435)) (node (lf 3227973) (lf 882795693897973796) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 3506557) (lf 122052770775128) (lf 1597579)) (node (lf 125355869642884) (lf 8412634115505134338072) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416455883) (lf 119855223881792) (lf 120410416455883) (lf 120410416455883)) (node (lf 15973761226) (lf 936849886690279432) (lf 15973761226) (lf 15973761226))) (node (node (lf 112711552868493) (lf 4295393291) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 109959619084328) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 9150611997831264501844) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988130267224) (lf 855760900920426508) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3556974613) (lf 954873077803057163) (lf 3556974613) (lf 3556974613)) (node (lf 34638576115739) (lf 954857687458938924) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526963769369) (lf 1103473178103300116) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178785) (lf 792716004769005590) (lf 3178785) (lf 3178785))) (node (node (lf 172045) (lf 126452293746699) (lf 172045) (lf 172045)) (node (lf 112713432342661) (lf 126452293746740) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214564942032) (lf 12349038680) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211601) (lf 101166210547750) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 83572212269080) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 9150611964845915668504) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458639373) (lf 918844283602698312) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958095) (lf 999873890375893000) (lf 1958095) (lf 1958095))) (node (node (lf 1187979) (lf 126450682724363) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1117015860944044072) (lf 16040452267) (lf 16040452267)) (node (lf 15101206673) (lf 1026943868799320160) (lf 15101206673) (lf 15101206673)) (node (lf 2007229) (lf 6493947549655459119124) (lf 2007229) (lf 2007229))) (node (node (lf 1252017190694215686) (lf 1026932874555457612) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 855786745484361882) (lf 918836583665713204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410684874907) (lf 1103475377260806166) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391789) (lf 747682206444732442) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 83571339755544) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 9150485882748046737466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859747) (lf 1103512763877933126) (lf 1859747) (lf 1859747)) (node (lf 3391835) (lf 101166881767472) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 109960223064104) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 4295393320) (lf 12550774955) (lf 12550774955)) (node (lf 936861435992506508) (lf 9150611991234194735176) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974931) (lf 8191020978444014092300) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 1008908580441292858) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 94566456131628) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 1103475376321282056) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293443) (lf 765693306419363860) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346057) (lf 1117009263874179083) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 954873077803057204) (lf 4765294659) (lf 4765294659)) (node (lf 761933) (lf 134700510019610) (lf 761933) (lf 761933)) (node (lf 3391803) (lf 7674737332057157451802) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 1026904284635496472) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 8486511182484352008250) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 630578720528236552) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 1071965575314260038) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 999906875724726340) (lf 548899)) (node (lf 55528894308389) (lf 1116976278525181976) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455614601) (lf 1035940071326974016) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500754985) (lf 828752500516749320) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 221195) (lf 918828891312324652) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 119852807749672) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 9150621000632472748108) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 747674509863337996) (lf 958517) (lf 958517))) (node (node (lf 10134659219) (lf 123151745286155) (lf 10134659219) (lf 10134659219)) (node (lf 12416508055) (lf 9150485875051465343020) (lf 12416508055) (lf 12416508055)) (node (lf 14899888278) (lf 1103489670241091596) (lf 14899888278) (lf 14899888278)) (node (lf 3211543) (lf 81370840498196) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 123154363039840) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926681079912863791333380) (lf 1008926169741606964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070927) (lf 134702523875376) (lf 14967070927) (lf 14967070927)) (node (lf 3227975) (lf 936838889426518052) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 8265096191712208519192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698520779) (lf 123153758814272) (lf 14698520779) (lf 14698520779)) (node (lf 130857051963562) (lf 855758701897170952) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7527046280383705464964) (lf 112159514787892) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 1035940071326973992) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 1117009264277127252) (lf 14027448525) (lf 14027448525)) (node (lf 140754200461496) (lf 7674737324360576057356) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 117108257235091) (lf 1026930675532202056) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957843482) (lf 981879285223211052) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12691900407449987383320) (lf 1103486372243030036) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162407) (lf 855766399552307222) (lf 3162407) (lf 3162407))) (node (node (lf 253979) (lf 774702701744554008) (lf 253979) (lf 253979)) (node (lf 125908377247941) (lf 954865381221597242) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589668560) (lf 134702925807678) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342673) (lf 855775195645329446) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 918817895927611416) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128457) (lf 1116976278928293912) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939107644646129676) (lf 8486457146985404858440) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 5682263784414951669772) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 8456142859) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 125352782102568) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 9150621013826612281444) (lf 6107586627) (lf 6107586627)) (node (lf 69826438225983) (lf 7305604288900155785236) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268893331) (lf 112158642372619) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 1026922976333217844) (lf 69823350956091) (lf 69823350956091)) (node (lf 990912328639266970) (lf 1103489670912180246) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211569) (lf 7453250302382673575962) (lf 3211569) (lf 3211569))) (node (node (lf 999903581552459926) (lf 7527046284777389129752) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490512067) (lf 8412634134196832010298) (lf 13490512067) (lf 13490512067)) (node (lf 57731139018789) (lf 1103503968455868496) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162463) (lf 7453376415266868084784) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79790579942186610048679940) (lf 116557561364520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 119852807651368) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1117002667207360584) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 675616915825278988) (lf 1007667) (lf 1007667))) (node (node (lf 139273) (lf 1116994971229945914) (lf 139273) (lf 139273)) (node (lf 3959840787) (lf 8264979109117012951084) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632900) (lf 1103489669972656136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3383707) (lf 855785094202769428) (lf 3383707) (lf 3383707))) (node (node (lf 5972893705) (lf 1008926169741606919) (lf 5972893705) (lf 5972893705)) (node (lf 13624713411) (lf 1035937872303685684) (lf 13624713411) (lf 13624713411)) (node (lf 15101305045) (lf 1103489671851704356) (lf 15101305045) (lf 15101305045)) (node (lf 3162431) (lf 84669375381530) (lf 3162431) (lf 3162431))) (node (node (lf 3422904355) (lf 837753097870065688) (lf 3422904355) (lf 3422904355)) (node (lf 57730333745223) (lf 9150611983537613340730) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029808136231) (lf 7010429355525432049672) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424615) (lf 114361558171728) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 936857580050448454) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 8265042148516679974936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514207752328) (lf 1008922871206674496) (lf 110514207752328) (lf 110514207752328)) (node (lf 57731139051561) (lf 747672310840082440) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1269899) (lf 1026915279751708683) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 136347495432232) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 8412697198885266473044) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 792710506137124876) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403111059) (lf 125353654517824) (lf 10403111059) (lf 10403111059)) (node (lf 104465954128038) (lf 8265060173910305767468) (lf 104465954128038) (lf 104465954128038)) (node (lf 53332287332425) (lf 1103496267310956556) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 6272586621870053474326) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 1035953267949748324) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713432342723) (lf 1026943867054456884) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510338141) (lf 1103503966308384816) (lf 6510338141) (lf 6510338141)) (node (lf 3457353) (lf 828755801064947750) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 83571943604235) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 954846692342661144) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 1117019159478976576) (lf 1679437) (lf 1679437)) (node (lf 1639370194458083372) (lf 882780299661443080) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 647185) (lf 119852807651339) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 1035944469373550632) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556937) (lf 1008926171754922074) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007725) (lf 909804096448970764) (lf 1007725) (lf 1007725))) (node (node (lf 116558434312338) (lf 1117002668079775816) (lf 116558434312338) (lf 116558434312338)) (node (lf 103916399583387) (lf 8486529189186280128556) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 1103492969312894996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309863) (lf 891795196571336726) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 900803493189976088) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 1035930175722225722) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504023779) (lf 1103496271069052996) (lf 15504023779) (lf 15504023779)) (node (lf 3473749) (lf 891803992664358950) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 1035911486239457304) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 918828887084204072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 8412697192288196706376) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248690353) (lf 6493920523659648335884) (lf 17248690353) (lf 17248690353))) (node (node (lf 1302663) (lf 900822189115768890) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 94562295382060) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 134703328747588) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544365527102) (lf 828752501322055700) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1237139) (lf 1008922871206674443) (lf 1237139) (lf 1237139)) (node (lf 11732696719620923834398) (lf 112155286831156) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6241869909) (lf 1103472078994309146) (lf 6241869909) (lf 6241869909)) (node (lf 3326257) (lf 792718202718519322) (lf 3326257) (lf 3326257))) (node (node (lf 204817) (lf 9150359763266782461976) (lf 204817) (lf 204817)) (node (lf 13893165251) (lf 8265096210403906191418) (lf 13893165251) (lf 13893165251)) (node (lf 107598678058756990325784612) (lf 16442523736) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3318163) (lf 96764003287088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014209030) (lf 125353386082344) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 136347495333928) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 9150539935839179931724) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 828747003226963980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 663569) (lf 102263910547514) (lf 663569) (lf 663569)) (node (lf 12550824099) (lf 918828887084367916) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 134699301928968) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 936849887495585812) (lf 3260681) (lf 3260681))) (node (node (lf 101715094446217) (lf 1117012562409111563) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161600707) (lf 981896874993221684) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701915) (lf 134701180977188) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326271) (lf 7453250307880231714852) (lf 3326271) (lf 3326271))) (node (node (lf 15235063971) (lf 8043618169236979400728) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 918844280247222336) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526599) (lf 666607517547266056) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195245) (lf 130854232637544) (lf 3195245) (lf 3195245)))))))
set_option maxRecDepth 524288 in
private def p38934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33438788050fba1622825c0532095466603580510119465e38780cca22705f48895195821a123c0755193821a1244075408982f20222866c063019a018c86651718f261be2384c0cd22e21c228c8c2d506cd44de89b81eca1db43b4066518f856e42fa8c6c10d2311462e3ca87a390461e8a8c4c0a1058603aa8c3c063019a1c2441086f900f6001c117479785d203aa386c0cd0e121c3441088110df21e5c03c80090799461603782c501d5460e20084aaa303130c334510fa21e07b28bec1c1012e45f28bfc0d701d20baa8bec11521e945ee01d80a8a2f31bf43a5515d81f212048ae517588f2018c1b99174a2ef018c8bac3f5079d45ce07c84870bea45728b4d169019945c641087ad095945be0828668a2db018c1fa83d2a2d7016423651698e1a1bf403d47138e2603322c6c6d70b19459e36b83608297018c0b5814aa2cb045c0a1516381a6039417551618b4a415a8afc6fd0f61457612b83fb0dd7018c375480d8e120332117c22f046d19fe414880d0cfd456e0318247007e01da8acc33106b9455e37e8758a2ab05ac07b824b056243228a9c0630082101c03c515186d20b928a7c5a50961453636b864aa193018c87e87df0e7e08d40098007219143f603187010e3a43f2876d0ed0475452e031816b029d1dee402877a8e5f033439781eca1af006406690d70dd11d363ef874c8f1f20443c7514983f60a9a3cec7810f39451e0fd82248e171c2c0665057819a12c482b8708a28b0b2433051438dfa1c1a8a0c1150291097e198825ea27f073486a513d8132097a896c691225944ee1ab836aa27320dc3b7c8290edd44de38c8730a26b016c09d5133820a0a7417550cb813a041414e90ca8ddf1f7c37751318d5644be36288151052209a3a2c80b0e891ab634884d50a52157c35646f58dea1f02896c69f0d551f3e41487cea2570b5c894c6410cc5205e40c88168e231c440665127899216e23ddc8290f75449634b82ef060d448e2618666a2430bbc182511f8c1e410a419c8351066429288ec49301d5446e24f859a8de3040c378511983f2089285cc0d301b242e2885c69705de442a88bc261222b033486b87488e8f20843a3511382060222888c8110e75443e39886fd90221bf285ec067049642f2886c065029543d603290f4a2170c1484a83348edb20d43b651018d2e0c1485186aaa1ef1d243ab82e0a17b00f403b470590461c1237bd0bd05c11b7637b86dca1e3208c3a450eda1ee1cea39bc06722011bc604e90ec8dcf1cdc39f86e70de21be43cd90f0a2131c3406646eb819a1c2438686e70dd61be43cb90f1a1e201ea883c8110f2d441639f87df0f35440e3ae82e0a20307d411b50ff86e60f5287ec077000a05223abc8230ead43ee051848d01d543e687c80cc8e33204438c50f98e3243de408870ca1eb033438686eb0e320542879c2e30ebb1bc43ae50f180120f3a877c09d21711c564108714a1db013405950d180ca4342875c065007e03dc0b590e980ee42ee06690bb0df1439e20983c2a1cb0b341b350e385a20d9a862d0c50e6d43860df8148a1bf0b4419150dd90421cda86dc06b01111c8641187208f2720843c950d9819a1c3437587970799435e411870aa1ab0b1c1b350d3819a1cbe85d872ea1a30454867c0cd219b1c3437587190295432e02b80b28e371c6c402873ca193052403b90c78e2a431641086f8a187105c28a50c18de21cfa117c73f019a1bc43884227844e008411741a1813e06820d2c09f034942fe0fa8234834b047c0d250bd819a1d5485dc8210e1142e602a80b2a16f0b1c331408f80d6023a85ac06f05a207e412150b38d3e1b6c81b86a8a163008c01a8224a0a3014c82850af8db61bde41986f7104b209436250ad813e069281cc69f207142ae34e83ab0af6140a84ad0950ed91ace34e86b2a153080c102868c8d5b13e43e086ad0deb1bd440e50a782ba0c8a852c69f2131422e845876ca14720543b1c8290ec51bce40b86f30f0a0daa850c2d706d51ac634c86e10d61427e0f48b38a13b41ac01b509b8b521eec41487e2a1331ae436e50979066425641a8760a0db0c1c3b2c6c520da1d92849c6910d59203e407867e8f7b20643de509180b608a2847c7d30fce1dca846c7b90f9b20d43e6508b906a204a844c6990d61421e40c8764a10b0b3413a50838aea10dc23650818b52205c40c87e4a0ff007c01983c0a0fb07ec14a8274a0f701ac0848088a0ab0df482a4e439c86392c1f98e448d6f1b8c35b4e43a0ea39341fb8e42a0f30d441a6507781a6035c2cd477790421dda83ac40907e2391a839c79920e3201438d506f8d8a1fb4836c819105541ae0fe81ff0d1941a633086690592419e24f80eaa0cb15e423850638d0e145a830c479095d1f5e41087d6a0bf15e423a505d96120d445e0505b8d321ada82cc06b0212023282bc8210f5941560518495087916b62d685ab0da5412605183772091414e247807108260dd41f2505180d6042c20c808ca09f12442cd504d80d6123c20b83e4a09701ac08584190115412622d848d0879411e362836b104e20a43c15045840209d2821c6910d56177440a87eb90521faa820c287207f1b143a8880b105940f62bc86d2a077157429f44b98972132c07550398d561b6c81bc813206b20d441950338246067a818c4df09c200da354c6910d51) (ReplayFast.packedGroup 6 0x23d4467927185de0ce2937d12f212549b693487d0a4d704d44675269902e424a933c491099e03aa932c4d50a85498e033879b220e4304884800f046d498604d84850fcd497e00f8224a4bb15d42ab525b80b202d292cc05b0455495e1e79255a2e201ea413c065104e41cc0a8525385660da41ae52518d3608aa927c04101f2095c203807aa49b171c317524b85660da4388877d06b949260798449008a02a2923c04107de0f3c922d17100f1490e02680b4a48300940cf523f8b2e138c2a8523d8396047c0ce45b78a9640ca2d8c5b70d9216c291dc1c5221948e627185710b1e154291bc0f5008a11340545235833a06840918550a20703cc881871ca30709e48c151ab8b9e46aa919c5ff0d1948c61c0837f0d1948be2bc846ca18b431411b5141a2821c6c11a522d8226463c38d910ca457123c1f2522989b6140a913c6b10655489626a853ca44707c48ad90c50469488623e87e6a43f0414877521d80da0744075521b881601e438187b70961486608491d6a42f17042f351d7809e475a8ecc2b703ea026403391d8a42b1c640a7521382fa1cfa908c47f0e111d2e3a587192281483e32f86d2a41b16f42f0520b85764422904c0e909a1481e2bd86d2a40b0be41a65203858e07548c9520183aa419a8ffc5c70c6947f626d90aaa3f7169c25551f986de0f328fbc64f01d547d602f83c0a35b074403691aca3e717bc1f251f1a2fa0f128f7c237002e0f3a8f6c2b10be6191a833c2d520cd47ae2e08634a3d31c6c11d51e785de0cca8f2d121212a0cca8f1c57b0a09478624784d0a17b1be485e51df820e11a405a51dd86ea0f028edc7410f3a0f4287bc0fd21ed476638890c10469475e0bf90daa3ab009c11251d38eba0b928e8d15d00fd473e835822ca39b43148c751cb893a0dd41f251c9837e45728e3c36f079d471613b80b2a38716f482151c1899219a28dfc2d5237b127407551bb898219a28dcc7ad095546de838910ca1ef0abc87b51b5a0de17828d9d18f0e3643828d3c10708ce02da8cac3750789460e15781f321ef43dc130517d86f60de4346517b80ee45de86390e0a2e701dc8aec6f922ab1c548865151809e436a8a7c73d20e205428a6c17b0275442e0b590e0a20b1c640a850ffa20a0f3a876c11502a143ae245914c845f019c11750b380ce43b236ec6b90db941d604d915ca0770ac48b946e780d21b9a81cc1b921d520d603391a684bf026412f483181f6460a417c47d229d20b615991508b1b122c2c64829857a45f2413c48321fd208e35c9038829306e40a4482180e246520a5c1b9029520660dc9154902311ec8bb480f812a45ea406c6bd2215202e35c90b29013102c83a407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa2a0c6bb0a8114f635d853c8bbf1a4c2ef45e18d26178211ac067046902a604a80a884c302641304195812e06521e8c06907a10f3e03483ce8857026c21543cd80d20f321eac06907a90f4e03483d28473019c11c423d80ce08f211bc067046d08ee033823a82a301940a8414d80ca05320a7c065029d10a604d842886131a5c18443078d2e0c1a185c697061513f634a84fc89f71a5427d44f98d2a13e2182c6970609099604c8264885b026c21646ab8d221aaa36cc6b90db10cce35e83328a871aec2a1453f8d7614fa403c6bb20750ce635e8338866f1af419b43358d7a0cd2357c6910d5d13de34a84f68db71ae436d46df8d721b7a131c09904c5178e34985e28bb71a4c2ed45dd8d261772044c06d0111201640c880e8fef20643fb47ed90321fb2400c829104d1e9e41487a68e9f20a43a7472590521c923e3c8110f8d1f9e410880c8f432084400478990421e823c3c7890f0d1dd63c487748ed71e243b547538f121d4a396c7890e591f4e3f387d28f831f9c3e047ab8fce1eaa395c7e70e551fe640587f88f53202c3d4479f90161e7a3f7c80b0fdd1fd641a87f48f031e0440447fd8f021ff23f0c7810fc11f2e3c087ca8f6f1e043db47918f021e423efc7df100d1fee3ef87fa8fbb20143ee47c9900a1f22399c8050e6518fe411863e8dd3208c374478d90461e3239ac8230e691b1641886c4905720bc3624827904e1b123ffc82d0d891bb641586c48c7f1ffc31f40198dda0062374c6e9003146c619881c105720d728c7c067231d438608a806521c146be081804d21b5448634b9120a10b028484246b78d321ada83ec0a120f910f6051843c8173027405c40b7813a02da2f4c69b0bd1090e037824284eb028413a504581424112282c69d0a090f9603883e4811701ac045409180d6024205ac09d016902ce04e80b28bcf1a6c2f345ed8d3617b22f5c69b0bd5142e34e850a8a0f1a7428345038d3a140a284c69d0a110236035808c8d6b1a6435a5033813e40ca0cfc09f033d067604f819c8347027c0d1505980a241628d6c2d5223946ae2e680368ea31d9c4058750a17b03e485e51138dca16ba3abc04d00da444a3a4c7570e9145060e08067228146a62cd915989c6155a85fd0fd0efb1f7c3be473b857a019c0e091590e7642fa8d3c2bd03820cc485f83610e771cec40887788e7f014483d4089809e0222377c0190dde1cfa0a4c11302ca05228d2c033078d468e04f81cf2325468620b8518a33f00d41e3519d83f208aa8cdc15502491c3e1ee8518819b)) (q (ReplayFast.packedGroup 6 0x86c18453318d0e17a2997c4bf0b71253e31e894ea65b190436d532b8c9a198a994ced103523982993c8150ec64492450c0a301422282992c30726471dac40f9092914318e48f588a0a643027400e80a1005a08ac154531f8bba4c763f78766910f1f7c3884881933e22043078886933f185c30e899e92a3254436247658eca448298dc8150ec6448298cc0a3013a130c23852898aca1a44290882b0dda1f04944494f8146028431d894ea623135427c48bd8146027c2b9931090b722f4427813510b522f6098812f11794c5e27c9315860e4c4e3b587c2a62313742ab530f803a00b4112530d807601da985c57d0a7d4c2692882a8a60f1ffc3f785daa60b16fc346530385524c0600e802d0455253e8f5894ea5ff1af440052ed813a027c740d2ed1d013b4e3b58ed2a5fb39fc0d78ed0a5f700ac00e8142a5f30bbc83652f78afe14fa97ac0a3013e4562979c03b00f2450c40752f19eca4bbe0d48ea89da7207c3554e819da606bc74052ed834e06a473152eb8596080412152e9880e09542eb8aa8a5cf45748a952e5858a4b72971cabd15620e3c55252e1840e082434652df81320abc38852dd83f2090a96dc2571f654b6615e81c922114b5e0b7814ea5ab16842c552d3839a0d0c0ce52d18d461b6a967c2c3051e4b360fd8274906720cc40952cb87ae00da961c06d25854b2695f80eb013e0d32963c44508823992922d24507994b16736816f1ca94b0e038851aa4ab49541e952c180b6050295fc0a1059a03aa95ed0491cd14ae620292a189e614ca94fc113022a395a94ac6e90df549ee03290cea2f345e489e527780be00da13fc1f304fe44f23a4c2af05be1d2489e526b891217c41e750f981d2035c1218021011925ae24a896a935f06e487c814e8fcb15942d487e30fca1eec40b84fd09f20fb433786a8816f041405b49aba10e1e124cec5bd0bb9263e2bb86d292fb15dc28141458232067209fc145003e04fa451c2cf20f90a2614489ab0dc2228a4b5c37d07c9254639681b287931a5c3ff43bf877e008c1e448f58dc21b4a467c3770781228e1449089135522163e0882a88ab15cc26e850485130a2440a89af225a1154442899c85131f3c22a899d135e025c04d929f0d8618e44a8828924f615d494a898e85131dbc94f8455133a18ec45188f50d861f3c144809b119e25f495092b912d649dc369926b1a7d4ae694f8455133a1dbc31d88a311ea1a7436992778dca49dc4c748cf935e025c04d9265252625ac467898ea53f26bc34886b910024a7c4c787cf24f60a242b6872712d54a7e2b4929ea54b19ec2ed529f935e1a4435c8800a15715ac1c9845688ab11544c786e5215620543e78455131e49ec34d86d3051242ac40a876f0f9e11544c7929f12a24ae493d8813206a26bc34f86910d72025c04d88f51002228c26185b50afa1b642a0864112fa10dc95252b9a4f6158c2b6897d257225aa95dc4dd0a114aae1ab8336a53f15bc8558815253e1f3c22a898f24f61a6c394529f8ede26bc34886b911ea4a7c4004455a15620543e782890f4e11544b587250aca025c04a926b03654a462ba869f0b8210dc2a892ab0c5d24ee32086d888ab26bc04b809b012a4aec948929312fa15cc284838907620edc49d8951094e115295dc55b0aba159c4be89512573137495ac3b70a1142ae95a893b135e1a7c855898f0a56424a95bc15d0a394ad6855898f051226bc34f90930a4225ac959c3b1255f136c28350aba1564abc893c6e5224d4abe85586c924f61f4c41d89af0d3e132433085b1255719042be86d8a15726bc34f893b2156424a1bcc6870bd2179c02f8379078142ae144852512d624862bb872789b61412144c727051215b44b548858c3a2212144d2ab12fa1374393855b135e1a7c2b7895105121aac28190ab076e24ec30d899c85131c9c2b78951255625f426e869d0ab61b0c04a8099102a204c3a7876f206a4abc36988f511460a2421b8920a5630edc2f549218e4e4aac4be855b135e1a7c2a8857d21320da449052af8e4e15a4372898ea55b10dc91c52ab8ac61c9e0938097012a1c9c0d952a98ee2421c89248cf8d3a1ca637286d28e4f1ca44be8127012e026c39388cf0e454a660ae8320919f1f3484385430cfa233a394c729024e4a62953c26f20f14a664d786910d7220ac39592988e53138c394898f0ae2163c2a892a1133a1a6c37292a70da54a8631c92a0a54f15c40938097012a1b2c2da81b30e461db447a88a3098618f44a852a58c762674951c5c10c5d4a8621b8950a53f18f4451529b86aa0d22394c1270e5220543929298a51b15d421b85508e5326bc394896b0a424a2a394c4db2536049c04b809b012a06cc39387290e46205c3d487cd251a14ac2d1893b0a8242ac4be89510ae611541c48502a53b057428b529b8b4e26bc34f9093102a1c940939299812e02540d952978d96198294ac97d252715fc2a05291812e026c26984dd0a8625f240ec7c1103a424a947c7d10f7a13e2946c9af25171a7c8495289902e13e43379092919f0c1c46752878b8a170c01b528589ba1542941c4e30aa523d604b809906a223d23cbc2e70f2d4a061a886d2a4ff158c2a152658abe499293ec135036549ee04b809b0ab615c42bb897d24ca25aa93cc26f0c6149de0f48920a4eb2094177876d067149ce137834691eb) (q (ReplayFast.packedGroup 6 0x483c32c8f3d080e093c03b86f9035e3a7475e8eb10562116c9308eb49e7b06bc75d4d1b80e206bc68d4ead81c603441f384d100e2119c22f84691d5a36f42038dcc9d5b05c407b803d00e20184369920f0cb23ab415f8f55080e093c8038f3d00ed3d5615f817101ee01c4030901d1fb6498485e4e9581c603441f384d112ba01c43f2806f035e3a542338fb9080e3efa704ce090fca01c40378f55035e3a527aace0912ba1f947b680710496091c1278f551fb60a6c7ca4f5580e23dac7aa8f849edb05c407b803d00e201b403b86f90e2a06bc73a81130295382607180d107ce3844268895d0fca119c22f8e089d5b404420390249c23034400d8e1127b625743f2817101ee00f439886fd00ee06bc7564f6b803647527aac0e101a20baa756c07100de3a541278eba9c2316744ae87e502e203dc07080df01a201c401281ed035e3844741819d1e9a0d4419d8ead06d20bac74e4f4d8fca257470881af00e2346c2d692c29c23069c06f80d1004a006c05a846708be38447a2d239033d38460388f6b080a3dc2704c0d1003602cc0d3817101ee00f406f807100de01b4030802505320a841a8819d1eda3d147aa8f6b1e9a3c841b8915b0226382437d495d92ba1f92704c09903ea1ba24aec07100d639144ae851f00d601c40368e0902d2049c06f80250302069c42e8e112622146a4aec06b00e2049c06f802512ba069c0cf8e1092bb01c403684550a36163c358895d0a5625b29f1c33b03394f863438508a7bf15ec28553dd80e201bc30553db898602d29ecc28101511bd637a86aea7af1dac18547e58fca15f496153d58d56428c1834e3b87ee100c71d53cb80e201ac9e08e4327960fc472653d1a7a2402c207900ea7a310142039022a79f0fbc1fd83f920314f061fc93c0a79701c40358e431ca14f061fa83fb20554ef60fa822ea77718ec10d830b27734c742f14737856e1cda911c24724454eb6419912ca71f01c40358e479c8e0fac720538b9c7e0fb4728532389b625f2988c58f033d38060b681b903d937f6014801b0d3a1a6c1e24dfb8abe4c426fcd32322491f969cd93cb0fc923b61ab938f11d926a62bd9228933719c4183496992d2102c206902292d3407c20790208fcb1f940358071279e37ea3f2d3d50d6201ac70087e5133625a24c3d38b130d266e036806b030125a6035896907e20fac6fe8df9133621742988990933701ac1f380290036163c49083c108ce49049d6496980d637fa43fc799220e41c4884800d22191f964b4859d10fe01c403587e51c8925a635893d88fcb1ac49ec887f277a0f9c35880e301a201bc0358e4b1c9e387c9dd84d107da17d421f8e3f08b639249dc89a90fca266c1db8968a77721fc9dd4fbd8b7e17a24cdc6150c36266a7c9c6870a313cf693086f89d730af4864487fa7a24ef49eb93c101ee101c20783e701c60344038806f00da3cf47de900b203e05ac12784d1087e119c75c803b00ee1bec382880f004a006c0a1827700e2006c01383b7045a21fc7c953c18d624f049ecc52b03d224929ebc3f907f64e7481753d1a7a24f561fd83f91e2d4f4e3b1830aa7730dcc24080e301be17bc2cd853927720f529e8c071279f3c3c2078f0ca79b15ec39353cb804a006c0a14e83835e069c74153c98d361b4a9e3c16b1d914ad626d857b25694f1634f86d8a77f10dc31753bda77e103420593bd27814f0e15e89aea78301c481153bf8b4e4ef403580711c894ef61fa83f307e24eee0358e50a773462c21453b786ae42929dac025003604ea9d9c373085143460df90d0a483037c92053b18ec60c129d7c21722414c9e99386aea75b379c0d48df29bd706bc0d38deaa4af005c0039256a75710fc1e353a9808201e49d3c3970f1a1bea9d2c5dd0ce61bb29d1c6f90f260f32923c36f248d4e86038806d0a314e7e98e8304a73b038c06f807100da4e5c2cd539b80e201b49ccc4db0a314e5e27185189c0b38c40b68e04a72b05947024ec782d605c4763514fa29e08f29c9c36b0f0e20f29c8c11324f522e614782ea909722e4425538f85f20c9a9c6c24b048e3e029c5c07100de4e262df860aa6131b3c98453878dfe1e641fa83cd001201e29c2c62b0c5a181a929c1bb24a54e0e918904ca703431c0a746e78dce08da9bfc2f926fb0d441a4537b86de0fac1e6537983e24dde15f8236a6eb0134081808a8f4b1e3c3d25373893a0f929b8c5c70c0d4dbe231936d86ee10f22a5c54b2159459e0e482c122cd43b60df90eca6d7153482a5369856e08f291fc1c502a110be2ba842f247d4d9e081808ca6cb1e043234887910e191a9b1c3bd00b617aa9b0c6270d194d7e9af812f026a28e29afc9ef02622e3a463c4c30785212e42c8135109522e6098812f117121fe9af887f0426231a9afc21b042a219a9aec06f048600b4075535b902a1fac2ed53598d421aa29abc4db0d194c5e3378671262d4d5634f86a8914717048f588a30c5d4d4e21b8472a6a316fc2f3534f8f561fc2467c5e90bce017c467534d8b824d2e1348630a69318f405384598ffe1ea422c53478aba15fc29e534587460ed401b51a5803e46929a1c63b042a0b6c146534180b202e299fc0a3014247fa3b2c6970ec94cf62df933b87ba182a99cc8010cea13e2862d0c500f54cde348852b0ad249ba99ac37321ad4c662bc9318a667) (ReplayFast.packedGroup 6 0x516661d81e91999515e1db8502927b00a449e49038052240aa2ac19324e1514e0e68366a8a3042c046544f824e4492a26c127060d512e34c86e30da5512628a86870c0d511e1958d74a88b04d48515095a12a479aa21c6bd25f31a5c97c45b58af21b942da508b86ae44b484591e6a8831f043f850a3a24a428c896543f870a0ddc2f34209841207ec2f4526d8d3e1484936942ea823504441c543d89ce00daa1dc15d0a3550e63438514a86f0eb49a854358396047c0cf5433a12613e640a87630f7613e2a05c6b92815266e40086ed102a421c4cd86aa910b221427d5431a7a62052a17c4d5268d50b601b83012813139c346496992d219f4a044969826a13ea404c969101150ae273815f0a3950a62bf93aca84f017c115542582021c22a11c69f24d9508684387d091eb1a6447a46ad82621ab2a0fc023045550765b3941b83d22e7aa0cd271212a4482a0bc833212550561dd9413844617aaa08c8172259503e8438306a81b1a4434a8b928b6b130c2da540b900220548965409826a0c1a4d7c065135d501e1ab880ca80b1ae4400881526a922ce01488b2a807147c2908c6ea80304d418553ff83c628529feceff0b4a3c0a9fdc13527f313f4989830aa7ef04640a153f5a2721b6a6eec5a71bb913e627c93f38cfa0c1a93ac6bd24e9254634a813512a14fc635c869f24dd44be89786ae9bbb16946ee53ef8a3e14845bc53d98a42148c4f953498ade4d227e3c0fb1f8d381e3078e06a70f03ec9c353d189c64a7296cc06725b14b5623e92d4904f071c413522d838a48b28a0c2bd22813f4604e8fd08087010c9ec53cfa79e4f429a9c57526a54d5e34e9356a527157494951c18dca470212fc2b904bd20be07f882e905b03f441653ed890a10b22c6c1c90b19208e34888229ed711e47b54f4d839e3d329f5c1cf1c513c860828f20a7d3041c05a414980ca0522407c0ef101d152e0e7854a914318f44505367809a4d9a2dbc1cf0b6d477e02a91dea08b0b2c82253e78bee1b9a9f2c097013249c29f1c49f059e03aa9edc6b90ffd4f2e10d828aa783163c2d7538f89ba25f29c5c613042a18ec4ce53778062007c115470d8e1a000c0089244a4af00441e64239a4ae08e29b4c6890c154c462e085e8a48705ac75c524181f21b9a91cc68b064547568638078a233014488c517986de0f42373d2570dcd433e24f90bd83aa166a833c1f526d1404602d8142a01b15dc2824a2ba01a157c2b58a2aa01b158c51a4eb3835e3aca803c10d0b61390e2df860692d325a4721480992d239344048e509fb32dd409a8c5492d34f044b44fd78a260c8a7eac39307222a8a2a5c1230a953f46035810320cd3f1e20585a709613f0638d814e9f7f07c47ddc2bd04693ee608192429f23013c08b8179027908a60fd82289f0b13742a94145839e05127b7c68d22fa3db62e580369ed70dc422084289eab012c1ff85d7072d3d3624b854d0b353cf62e684350c5d3cee011813a9e7309bc1514f35858a090a790c2931d7b0164059479587fa113402280f508f60dbc9bd8795220e1e343d883950a4612aa705d1070799382631c85da9c0f1a842de935b0d5537a631c90428fcb16f430786ab102a1fac33f86bf0bb5038e2fb9376805301b43f280e3005237a41fc83fb1e8537a6036806b1c1a0fc41f58e0b1c0e38240d78de89d6f15ec2844eb58abe135427b4eb18db240dc8494e9d824e2482714c54d033d387e0dc8e1e90cf08942f5474da27a1d3496f485d90e604d44334857834e14fa41fc1af034e3a1a014c83f01c600a41fc87e507f64f3c70481af1d8120fe9e580e28053038c9e587e50052038c0b4812700e201b403581810a3621742c7883f1c12490442b485d90ba1ac4295886090af01ac6f5483f87ee4e3a014c7e501c6049c1f3806d00d63a740c0883f08f612047258e49273600a442c8e3f071a215c0d7845f1bdd20fe74e806b0fca049c0368181107e038a70fc0fd24f520fe41f81b900d6044c0308e1f219e03fc0788e4b1bde38249c54e1f80de01ac70f82b1057e38a4729865d27953ab634583269d3b05943f24e9582264432741c1c7221900a6014801b08b6412473ac45507813826068801b1a37119c05a495d880e36f2071c0e312ba1f940b880f701be0344038806f00da009400d81af034e346c7dd8f3b1d6e3dbc0dc80b3033a09dc1968e0921960a4c7c88fc722b607c415b91789c1301b40388f3b00de3eec7ec8e751d05346e4ae807100da103479f895d081a01c40378fbf0fca25742068e09035e01c468d8eba9c2315d42384d1b81be00940cf895d0fca034400d80b5016638448658293081a10040388e9d1d5a118c74a8f951f92026c1238d1a9d5b10342008071201d3a76038847d08f23a54231854d20193a56038901c9c2306e4206817101ee01c473a8e9d1d2a384423c901c9d3b034400d80b5080201c423188191fa93a5604d8fd71d07092c8644e7580e2009415882bd056e3f449698fc09c2306e4089817101ee01848674e09834e01c47b94d1b856e40e2071c0df00e201b40128d1b037206dc0dd8f211e6a4f8c68d81b912ba1f947a6806d00e20f9c07180d109a23cfc2038f3908ce06bc73a4d1b92ba1f941f380e301be034403880251c2213447048e951d5a346c74e8575033e3a0a74ec17101ee00f403880610da6)))) (q (q (ReplayFast.packedGroup 6 0x57467198fcf04963ecaae7d3452b8f139c17e868cab8b15f4a08554fab8e5714aa755cd82ba4a7428d84e507c9572e867859b03a60c9aae4c15903014fd61ab93f5066d49d634b9274aa9355246058c250a3e30d2aa4d5490a4a148460255c798ee32dc28f8cd4ab8b14942908c6aab870d5c1994e279f424e34713470d80d21c32ae0cc2d0afe30d2adfc11b023a1a32adad5b51f42093c71353398d2a4ce21c3c4e5070d425689083572129263643e8617131956f698d912cab7701b406f8367064956e62ca95b782c214725d7c6ab225a2ebaadac24d04ae3872a08d411278956ce2ca85b0a63f086c98f55b1ab62149429489d4ab632c3429889d8ab5f13542af9568a7734ee418255ad884251c486d5533843654caad5ca410ac228c2ad4c32b06454b2625e84cf2591569e2648420a99b086ca665569aad22092ac1d583051913162be9112896b131425a80eaa73f4e7c2ee55a58d1a3db62e48f6cab4714a44e355a1874a1422acfc67d0a7d567631d959ca537205440987cf206a4a6c29f54178d3e505aacec69304361bb4ac4c7ed210e0c2c18281270cf65624284559b80be473aaccc3dd0835565e3e695588e9b0abc3a655958c1e18745665593aad21d82a84c21b2a11564655985611589563e16d8abaab1b086c143c2db050d562e3378806ab130e242f055878e161e8c7b555858652416aac1c7530fe5560610a89b8aaff147c1c88eb4a37b01c48de557d84262aa2abdc213156955e61c88b6caaef187c58655758a2e146424d859aaae701540a0509380be089281bd093206e1b6aab8c52d18b155be07384d0aadb13941eb8386a7e31a449f8556b89ca1a32ab4c7cd0a7d426e84d8eb4aacf4d142f3556586521ad2ab1c801106e1b6299cc5650b521f8c3dd9338aac3200441b86deaabf16fc27b555d87ba1082aadc52929b91efe2df85ea89ef0f7430344538a3e0e3425384f708a61ea43df5081a102424aaacc4d5100d555e0ae8326a60b1a6c98252f789aa4bdaaa9d5530c2a185c5525551aaa2551aaaac5210a4a14a450f555398ae188455f55518a46149c634554f995614ac62d554d995614bc51f5549aa92307a5d7c6a1175d552e16d836aa7df4fbc5bc8ba30a3e2e4a9f7d54b27de14ac5b7554b96e614945c655498a563002aa3ca49144a147c51e502fa05616948175545aa7e0d1aaa1c691225d55061a4834b014254fe17f8301006d3e1e1b48f86a0db1a5c836553d868e18a4346553b8d3e4c92a26c4d30cfa51329c9d3930db554e61098304aa6f0b4c305544da89a1422a9ac355208d503ea07866b0cee4c92a99d12d2763410c40a867b27614e7e338939eaa630d54379552f824e1c9aa96c63b1c0d54ae10d821714c554a62e5868caa4f15ec28155258436085c534552399aa07a462055218ad2158c65e551f85f2536ea6d8119069954762b48563172d503e348940eaa37186c54850098812100c1fb9008aa331a241a3551785f24d5aa8ac1e91871544ea7d8c3caa0f421c3f683092a0e1782a88c57309ba140c22a837700ba0f0aa07d26f0dda19c4a07550f89ba15cc2814c998d3e1a8464c550d8b8a08842f4550b84262b2aa84c21514f1541e1c481270a114c7e98f830aaa0b15a45d155038ade15a464754ff8ad253faa80c12708a953fe2b78c8aa9fb15a42b78c90a9f707a466754f98ad215bc5c054f78ae6137402f805b0a1153d6a5d8b6aa53742940c5929aa9e7158c2b48c9c8de71bcc35554f18c820b5c33354efa1024d52a76c63b1001296e10d821714b553ae2af856b190953a62af856b16fd539e3ef879aa51304d494454e58ed6537aa71c05f0789538630b8ac4a9bf19c418254dd826650caa6dc2f9069a51bc0cf54a58ada5292a6cc13113e9535e3448606a9ab4a5c90254d384262af2a68c4c90b614c5698a84fc8ff71fec3cd47f58fea204a88fc5bd0d42447a850c3552141533e2b48ca6a99b085c53054cb851a53260d7830aa98f07a459454c58ad2307aa61d31d0615530665581e9184d45168a28668a97f0be419154bda142198aa5dc1e91749387e0898e1ea9730c2c183867d0ce213ec2eb86aaa96f0f7428a54b583d207844f654b389821982a58c4c30cc152be0f089eea69f115c9a785e0a8fb1a84a3e54ad83d232aaa55c64129530b5c33254a7858a042417553d7a7ae1b12a52d497199d528e5b494a183d22e8a1c2c03500460e12a4fd2970cc60b14a4ec10d05d5526e2648660a93307a45c04867a07e0a2a3d5c0a710561eac22b4385870a0ddc43354978a4251daa4ac56d0ad215bc63d549380ae02d2a48c56f18fd523e2b78c0ea91b085c54f548b8fe21fcc3b587c1290a0c22a44c52128654d663079358a90f0a8c1538057016a041c33454858cfa13eaa41cc1903d2323a60dcc9103d2306aa40cb8103d22d7aa3fc48d0932199a4cec217133951f630786aa8ceb1da43b587c10d8a19d427d547b8c72381aa3cc6c510561dac3e08968a7e74fcc27d5477826a50ca937c69724dd50ce98b9432a8eb1a0c28a547386821a32a38c41b00a61082902c19f240951be17c946d86ca0d1aa35d079068e07340cf5469a0de1772a33c6210c2a2b4aa32c1e903c22912a31c1e918c95186a189092a8af15eca2b545f826e466aa2ec66f213149a63b8869f24d1516e34886931751) (q (ReplayFast.packedGroup 6 0x15dcb85c05d0a055c26137834b068e1a2409093eb0c695c1e2e3963cae0b046408e8552a45f130c91757038c9a493273fc1af1cfd5c0615e823a9eb7026404b8f5aa7cf12249f353a780820dc422493a72b1703bc03d4fcf837603fc3894f819f023e2c7e782451f653e067c0825304923e827c0cf81049a3dea36cc57f206a1f34ac586d8adff1a542b688009e3b17d42fb8f1cadfb069c0d78d0eadf7008c04656f99cda06a476d4e7f834e39fab7bcad514fe086c53456f5842608545d456f39346229c10d88d4adb700fcb6d56f184ae01fab77c03f00f13816702817702d63cc2b76d0a904855baeadf813aa29b045c02e914cadd34b8413a56e7892e15349b65235839a0d0c91a56e5892e4db2b71c539033d5b861bd83c2a2af455c16f4e039c0638540b58f24adbf0acc39756dd8b7e414a75cd0a91d715b6e1288076adab5b5437f56d9aa22155ab6bd3eb039e3d12b6ac7c90a655b4e1b98481079d5b4601d80789c0705dc0b68e02ad97007cb6556cf839e0672b66c75d105939f604c80971cf95ac62f296b08e9307cc13c8748ad9700cc1e15137837244dc88656c9855e0b92b63c0510bce08aa827c1d3209d5b160278140ad87332c656852119ad5b0608696bf882e0232b5ed263079e5aee0088017045d2866b5d8c3703c62862b5dc1e903c2292a8fdc3f123f5539ea7386468bfb183c2fe56b9886e49729d8c15d030d4e7e9d8866d273d4ec69d886aaa3871a848e156b7826a15b4a1956b5a2422bd2b59c47909595ac602f822c8dc71b8c84456af8b920f8430556ad8992108ab55c49708795aa63458516ad4f5a9c4ed852113b1148e5968b3b0a46277ab53c52f0a522ca2b52c5c70c115a8ea3f864f0c5d5a862738518ad3f181420f569d8ac62002b4dc6910ade502ab4cc05f2c2d49061589240a38b471412f569786e2012c00c516980c645a274ac1c71d295a56243937aad2711ec9bd569181420b2c075568f89020dcc1e6568d823e4faab45c1c702a15a262798394ad0f041c246845f016a008c21e56858b8218c27c2c5731f095a0e07c807aa3ab03dc0a4803d23a95a062e39278acff1594a445295a52a0c9ab3ec2ef2a75425e84b9124a6ab1094317529586aa505a837c2ef0669265e297935493230ec42f3498da0de38224c3c143030124562b684fc91db4a5403d487d90fa23b4358899091db261c4c6806f00da265c961857d275a0d544768914930f59f430e8986acfb01c4037860d0c82265c411835500e201bc036860b0d120c9a939c35124e559ee93c826f2a3153ce1d893509f7f1814aea46ef83e21bbc7df538788f64e1a7e8c56d29e53ce60ea8fd081e70d4479c404381e6010aa74c57129d158fe35c963ea8b71a5ca2d53c38dc65612875c2c121d51f9634987e4a497019c9e150ff8376492a43fc06510fd038e2fb90ff01c559e6200804100f149160b5938707ea41c40a58015000a4912868c09721a159de028909ca9db1a4ca7656758ac21bb2b39c04f011559c609a9124a6ab04bc992483390664d52b37cee3035e3a3ab36c053011d3ae670a8f471ed23d3c79282471d7159ae04e80a308e559a604f80a30aad39169e78e3f1c8a3942b33c15f1f2559960af85192cc757fc28b566182be0c8ab2fd5d9281159763298606acb70b4c33156598b860ea42f356578d120c82b2ac4d509f5594e0ea83669f3b0dd4aec4f999f1a3e647ce56518bea2aaab27d56f0b3559361478666ac972e3475a8b96ac9354c4aab56478c2e3022a74c58f25054e56a748b8b0ac22df2763cec7272a37d2b22c4db1edd590e177962c9d3b3a7489255fb842657eab20c58f0b6558fe35d86bd17d558f63268630ac7719c484c563984ba479ab1bc09f01420d32b1ac3552a95405e1ab954aa003405c80056178146585ab19c1d5069158c63658662ac5f15fc594562d86ae0cd27ccc6d71f31406e06780db05d5405e80b86d7203558ae18f9557065558a6310861515b5589eaec962589c61a328d4d1a90aa9588e16182c90c6158862e08fbd0c9a4b3c318561f858609d2ab7c0d32add577e2e085e92bbe587602f85e6aaa7554c29085252c37319c30b8aa6ac3318f4644525f8062497ab0bc377006d58561bb947f0879584e21e84970a355836af88bcb0a4a2f7aaf8c5212be150163489404a78f58349e38dfe8eff19243c0877eac234434b07c00d0fcd58360b281711c19582e7809609834e3d921c1c3830879503634b940cac0f4e74961560582ba429c190960385a2090ab00c3691ebd57fe24d83e4abfb425c89055fbaa9626ac89055e58b824a8c31a81fb2bc939161f68e449fc33f84afccff90dae3ff270fc09b090a387a58ac6171629576e33495db0cc557deaec868ca71b31d430b8aae9c4f389c70b938d1ef557d616d8284abe7084c12c55f18a562f1aaf7c213224157b6612835717c557ae0ea851aabd30c4428c55e787e6103471655e58c6a578e3288274abc32c442908b0cabbf170431a91470bd1576617d95d8ab7701bc07095baa34f01648d355dd962e2cec28f8b2caba705540c04e27aba6389aaedc49309a1576617e8036abaf124426855d585a6090aab8d571143a14bc62955718a52148450f50378d3e40daaa8c6d90dbe1a8c5fd8357187d3ac634f8eb0aa8f5544aa395711951574e12882451c39) (ReplayFast.packedGroup 6 0x5e762b68b0caf3718e4585579980a6023280fc3ff203d151646783be88c311842a296e4a90b04d4a42906c91035dc4050970711015cae05180a1013e0d2c1a786d10d16155ab7cc1352e5559ae41f96f8929315b42b7856912924c644b0540f825e503a444c57b076e59aa440c88111115e5e1958320af2b0ec4914493b8d4624ea8d4c0dd01b2028c04f91a8af270ae493d579186ae42babc7c03b0c4a562c3fe8702a66b1b2c84450d789024cd20c7d1072d1d06360c6818f21ad2226bb88888ac6f0be4b1b578d8142027c17c907891131ac444449a39cb2175c73248899346028444486132e0e26b2bc5c0a3014218d2bc4d107079d5e1e3ce8fceaf0b1b2484457838142027c1a8834aabe3130436886cb075a11d42f690cb237550c630e8217286244b299cd3392be2147c8448bcea7c315ec1db93e125615e062b4856d17bd5dfe01984e924ba5b3c2a8577d86a20a4c163834d039a03aabbdc6c32e471874b914bdd8ac615b45ee57798ac615a45f357778ad232fabbac5690ac630a2aa2c3512a8209acaa25541806e066caa057738b8200cc137830124f247ac83c8499033610f2bb8c0a1014647aaa09c3bd28255dbe137835101e65db6154810501695dae2e2822125615da62b48800aec3340cbb08dd8aecf0a4c3785765865e05246ad5143a286203abaed75d17255d56203840d07f636fcbaa8dc8aec7145c24d8518aec30fd46e6575f83f23efabaec393170d5d6e1ec8518aeb318e49cf57578a261072b8fc47b07a554ae53c8b9f042a2ba2a85d52b2a162ce23f2c67b06090cbe19781270fca5b560ae818093cb5b5403c47e5865e21dc36686c70d061f942798db11b8a05f482885b913ca58f620a851893cb1a6434e813527dd1f963f2963d065e21dc4f2817d1b61279627885a710ee1a0c28c971f26ce2792b8fc4171bb15bf60d78d14adaf06bc686563d90ee360c197816310ee1a0c94d83e71b6205f46ae81490e3e1f2c29985a72342376294dc69b00a208ac0fd82270d9e4d9c82c82a6a3871e4c3e249638d0614623f2c6cd0d8e16e408585b30b3a258c3f249e5835e34924b1c32f02c621dc1f385331b621f140be8715029235723f2d367011a007cb6b96fc865f05cc19744f18d361a746528abb042e2e32197c32f0d321a74277ca3d026a27ca197c8770d361a1436786990d3a470c4f493d913de27b427984ef09e214944f289f52eb21a7c2be858f13d6258c4f8912d275a1f9440a929b0f9e2784197853ea38721dcbad81350d3a270c10b86cd2c7a0e248e18a3b12c62874295838f2e3e28a42619736a3871a0434286cf0d3a1a84a3e91c32202204c31d82ef206a27644fe927904de19041a38a3f06aa4b42b1ec69d1386085cb1e8a3b0d425d5c33e9100ac7b1a744e18681147e5cbca9989fd13b209bcb1e54e7a9ce0f4abadc69b0d3a4d7abacc6cd0d8e1a0c28a974b0b5d45c68b8968eae4318ecb9057578b7a1a8435587e5102a0c0c3f585deaeab017cb995753826a314aba8c0af05555d3e23183c6ae9b119c92d574b882637124b3c69b0d32259aba4c0fb2cf15d1e21f91a4ae8b1b3436397438b2a16caba0c13519515cfe34c869d27de1a6caee821b280732bca018cccae731494b9c573d8d361a6434e973b98ca500c62a499f8d8e19848a2899f0d0641a4075849d0a295ce62958ca4ae6f1b3436385b8ae6b014c8ca57338d361a748ca53a1994e14bc51d4cad93e6086c5274a478a4214a4523499f8d064e824b8c6cd224d21de439887712e21494439869b133e04d453d89630c1e29f24cfc13514e1262e20b936692e321dc4398699026a29fa4b6c4cd0cd121de43988770c26187430f896d12e2262c4b1c68107ba181c3418515093e14640e986c70caa5cdc4b1498b8d32294c0998bac92e321cc309861d0c3e25b434c8971026a2eb24b8c68307ba5c4a4b6c699026a2de243bc8730d361a6443b852512cd21de439869b0d3221dc4b3c135175121de439869b0d3a148430b852910ee25b47ec80710c2e1a6c36386990d3a0f74b61899f12ce5ccc2ca906892db1b3434d86c70d321a744b683dd2d86259c2d7496d8d361a747ec48778d361a747ec86830a2a14640e9868110ee133424889632a6e259e34d86990d3a1324b61496380da1a74075815d10b521de0e9806d0d9a1a6c36384210b7229144c5808720d121ce34d86810d8e1a6434e868310e621dc4b38caf12c6185c3108cad18aa5cd4b9c48778d021b1c34c869d0d06184c30e861f196625b44b8973b18b121ce34d86810d8e1a6434e868310e62af443b8ac10c36183c5528abf2e770f74b9cc5190c0e14540e9849f0caa03acb9bc4cd0cd2042421057358d361a7462a83dd19595cce36686c7099616e2b98c5c70c615cbe10b95bcaa7b0d142db953cae5b04649f5572b8ada41b28f2c2ef23c95ca692e9727828a1542b90c21b273d5c7eb8f85252e4154dea9b8606ae4b015405c570bae161c9ab91c217273d5c862818a36acbf597c01b571f8a4a136c51b5633839e58cab8ec4e307055c6e17883069c43094c1228e20ae3307e492c5157adb609448ab545f89ba0be40cd945eaa671a7c31d9532ae2f1374b5c571589b65c4e0ae8518ae2315fc9e247a58ae2067a1cbc37108561e941cb514d89b61c9c8a68502ae1f136c94e570d9242))) (q (ReplayFast.packedGroup 6 0x4c0a05dc44f04ee10fc26084672f7e0a3c6c18d110076203c38386fd12cd006634d869905d2007c0889377003202ec08b811919fa0cac0b18d051afe352c6af81bf21c203dc38f90710f6e1bfc6ac8d7d089e360cb6892e71a22346c6bb4d5981ee1a6c34e840b0b4e59e4ba384b29a0b006407b869d0d3634148d2801f00660f1426080bb0d3233f419583e7087e058c08b8019022235b4b7786f90e061c543db814d1ab2169c2594d05803200fc34c8cfd01760cac0b18119022e03dc6ae8d0504aa37126aec69919fa0cac0b180bb0232045c00c81110d9a1a6c34e8d6d080a5bbc37c87151ac6449c0a68d5d04aa175c55e8ad50a422b2a6b1c69b25d2358a6b6c69919fa0cac0b180bb0232045c00c8d6d089e356c8bb96ee9ac71014b7786f90e2a35748858d6e9aa72a942908aa69a0b359c8bd8d5699fb02ec34e8cfd02c604fa67ec0190176045c34d93771aea04646b180f71aa604448e48d0481771a6405d832b19fa36b26c5cfbf0cc1341622796ee8177058c67e801900e61a6c9bb81111afe00fc0aa81851ab602ec88690710dfe113c03e82551bbd02ee06380bb038a488c6db83131b1933f600c8073004a00ac341832f19f657240ab97630f2d33ee34c832b1a6924d64dc8135138521de07d921a841f0cbc69a4153842e2b3a00cc2e9003e00640468dd9004a00ac34086c705ce24d4330820f0ca603ac99d86c70cc2054c34186050a31083e17382e9003e376400c80310d0a090c107815506464864be0420f85ce00c412186c705d2007c6ec8019126a198434d9377004a00ac3428683041e21dc6b885f51af21274075815b0a2e0754aab487785ce00c4121820f05d2007c6ec8019126a21dc3428cfb0646486467e85f51b1a34061978d2e99fb372c1978d3c90ef00c412186c70cc2058c012802b0d061274075815b0a2e075443b81cf23ae354c6c48da31ac607c41249140841f0b9c01882430d8e0ba400f8dd9003224d4330808d0d364ddc012802b0d0633f424e841501d625c40ad851710ee475c6ba8da50bae083a67ec2e9003e376400c896319f702240be811f1ac6069c69a4935803e0234012802b0d06105c25d80eb02a614621c5c38b0be617d46e7438b9b2217c46c5420f8d361a6434e8ad32d8609246c6401985d2007c6ec81630d364ddc088803105ce33ac0aa8ce71a0233f432e8d031a0a06e4886871d21820064107824319da17cc1249378841f1a0427b401982220ba400f8dd902aa339c0b18d0119fa113c0dc910d20e2340c032869b26ee33ac019869d078a33dc02585d716ea31545548935041e0064b4b838b19f6312422f97c719c536f667f832f19c93406bb082e9003e37640b181111a02045c08c8ce719d206fc886871f0f6e36f407f84b30b4e33fa6dec033003e1a6c34e8dbc9a03128c17488771a0136f621f83c719ee113405a8ce29a03339400f8dd902c6340441787b10e3236f26ecd0db27f136f608881a71b7a358c08f8e831aa536f634c832b02aa5d924b3c69900f201ec0b18255288d21de012802b0d0a1b1c341906903a6073c092444f85d20f9cbb0844f10ee259c6ec8dbf1b920fecbcc8cfc92cf113c43b89671b8a36f41fb8dc092cf21dc1f3869b0d321a741748dfd077e414425b846712ce0cacbdf918902b2258abdfc69b0d9e1a74154912f29c55d5697592e50551259e6d38db107f633ca43bc9672f9221dc227976107ce1b3434d86cf0d8e1a743308cfd1b7e5d541df97bd2f7d259e17397c91102208443b844f07ce259c67b93f92e660174ae4496785ce5f2444088212f92103c0da844f02c233846ad8967029d5f26227976107ce1a6c340869d1b8a37641df865d08b618ba227c44f080a4c262038dde889f113c43b8d02889f100c1f68dcb11025d84173887719fa1974410930927f2056422753f98d320cac67953098d020a4c318512f806a008c9844ce18d32058c1958dac92cf0f9c13b840f12ce3484bde8dc092cf103c83886ff0e2e1c1434d86990d3a03bc01d880f00ee15bc30f862104aa2ea4657896727f1113e0b181b510ee33840a7844f1a4a101c6714ce199ce101c6ae444f808a21dc1f3869b0d321a7434782770e2e1c14be397c508a2113c1c6838f195e4b8c3108ce11a06101489757c78e2e1c1413b843f2f8b03c4054487787ce0ba4046804f00a65f04be28d3910ee3702be2c3e705d2023402797c10806023402793672f8734840d78d42af83351cbddc32f1bbd5d86bb083ff07fa377abb0c3e72f764d9cbb097bd1b8a103467b57bd80b25ccabb0c4a32ec20fcc2068cf8af771b1c251866107ce1b3434d86cf0d3a5ef41df97bb2f7f11c431582a8af7b37142048dc0af771b3434d869d077e017c238837707895ee60b1813f065605c469a567981f65bbcb3c8d768c930aec32457b78c9a5a92bdad27b10fe00541e64e1798ae3e2c7d982471c65315e62b824f0492385a62bcf7b04aa38725bbcc57026a2dda83cd079039a0d1aae8d5b52ba1151e0e785470341536609a94d8af63041c23495d6af5f5ec4bd757b38d1a0d0431a528f89aa4a3c29e57b183c6078454c57af938e07a44de57ad8b3646a407557ab8d325bb2bd4c121033959ce0859672af4f175c62a4deb82ea37aabd2ca6f14b62a6abd1c63d05155e86b1186510cc55e7e35c86bd17a1) (q (ReplayFast.packedGroup 6 0x1a0c02696c10a310a4e90c82470d320c5c4c58d2703720c4c69b832b02c601bc00c868305d2145c28c814f09361c5c4b390f1039e34a40d48d09052601341c58d3103de47124c5d219048e0c4c18b8277065e356cbe18db702920a4c14e87171b2a35fc87881f305720982256c69b2339091e05d824719da36346c492191a01091e12384ad12c702ec42ec15d27f112b612382e9011213c40be8d35048e0ba404484f102fa12b2278c699065613c2123c24712c51cd623d85a707e212c2123c24701761a1434c869d05d201c439a832b064e262c67181af19ca4bec67486c70d0621743304ce980e21a0c901929c93171a1434c82470e6a0c9c195868105d248644c5865d091e105c304808d19c3008c1f2498baf860cbc36380710d060ba43308d4711022176900929c8e6b1a1419142478d0a258c19186850d020a74149820b013a02ec363869905ce0cac0b18327048e21743308821039a262c39a485d81760a7412386990656058c03882930032197424e8967039a0e2c39acce719de340c674824923650e2e038809d0d9a01349b38415006e0df42368fb8848f33ac90c821f9afe0cbc69540bb81ee087c34c8735062a0c4c195816307160a4c05d8019089e5bbc37c871521ba217491180c7048e463c0a78d4e90bb1a746a681491a3634ba39ac699043e0cac1c58293017601cc00c869d0e6a217468d818090bb058c0bd83171a6234dc69780f70572488a39ac699043e0cac03981272da91a3e04c9792843f0e2c00c869d043e55cc278ccfb095b0cbc6d6421f8176087c12a8db0843f058c07b80bb07160a4c6c981f3007e0ba413b80770df61c0c39a87b7043e1a3c21f84f11b4a343c2338da91b5611e425683e707ea5ef46d3468fa4b63694278c5d71b610e2e05d803f089e0e2c07d8ce100f21be438a84f11a2a1a3c684832f1a411a3e68e817b16ee3432278c38b01f6113c05d8ce109461b3c10682a904ee4bcc222885d19c2113c13b84f1071603ec05d803f00f21bec38292370df21c5400c869d035e1a3c0a1817b00ba355c5bbc1b9029d1a3e670844f04ee0e2c07d92f3088a02ec25186cf041a0aa4363868f1a7d21763638da90d1f18ac33044f18d3a04fc0d78cfa87171a6434e97b90d321a741c5832b2dfa04fc67d438b889e1b3c05d820d0552006434e82e905ce09dc1c581270286006c02e885d01de4bccb68856f0df21a3c9698b770352359c2788d6e96ef06a46b4468f81de0254031868f1b6a348c0dd81a91ad218ac9f58ddb1bae0b0424587e68d1f15bc077809500c61974347844909e2374c6f28dbb091a06a416081bb231235bc3f381cf0916378a278c69b0d321a7412a85d725d22b5455e8a7b09925224278468f812a36cc6e381bb058206a43f38d670916468c6e144f18d361a3c2788ad114f22b2c35c85d70baa51e242ec69b0d321a7468f8d171a4a09542eb92e9157a2b5453d84c90ada525c565438b889e1b3c05d820d0552018c00c838b1a82342432e80ef2da2352437c8095035234a49698d3703760b043f39261091634fc9f58d44871701cc6b695c90cba113c36780bb041a0aa405086810d3a0ba417388210c0e5d541c584bb2312217412a82471b1d0e2e34086070d3a0e2c5bb8de51b9a17dc6c74d6d835e347a6aec0ef25e5348e6df84491ba1347634c832b1a29344634c94469a1f016434d869d1ab934162208d6315a71ebc3d1842a817703dc2278d050176006434d869d05ce09dc6878d7d1b7e44cc147805f15a6347c89793ab25e5343e68280190d3a34746888d0f1a2e06bc8088d389a1f1a6c02f822b004e1a74147912f078e10fc00c827715a640449798d09007a01e438187b71a46069c6874d23905e12b46918477039e259a688c69d1aee34440d78d2b1abf01740a14d1d9a0a1a6c34e829d1aee016468e8d5d86ee5d3a68ecd05053a35dc02c8d5d00321a746bd8d1d00f200f40a18d2a9a3b11e438187b71f8e35fa682c0bb0082341414e8d7d0802357403c86fd0e061ec468e8d631af5347614e8d7d0526006434e82e70f3a1edc4178d81092e34746b680b102864fac69581a71abd35b66b68d829a3b153468e8d5e9adb10f482a803506da35e4b83824308f60f3c2fa8d709abb1a646ae4d1d8d3a069c6958d1b80aa050a682c0bb00820e2400c86cd0d3a11d468d8d1f1a2210041478ad3225e01e438187b7105e348c682849f1ac6347421e854d1a1e069c8088d089ac71104b594d1b803209dc22780410d32346c6be92370e0e1bf403c8d5d82c6511a68dc0410d3a2b4c03c86fb035e1c1480892371a812b4e34e816302e24b0467d40bb8176113c32e868105ce2b4c304860700de123c68d89669ab31b5c6274d1b836a346c89981f924a2058401c805b19c201e437c87151aba053c6ac8d569abb34940d78d4699c305dc6704d59a2a61be438a814f2dae349a68dc1b51b0635dc0b08d4b02d6053c86391529a0b1a043184ad38cba1a0456992eb0c610e2e34d8699071631cc555861d18d92b4e32e8681089e02ec569828f0c612b4e34d869d1b0636146b88d770be6093c5698aab157e13041c98ab68177113c32e869b0d021a7417380bb077e104c3038d050486509c6c18d851af235c415f824f27cd341634d869d0042467a67ec2bf049e461a4b3c69b0d9e0ba43cb9189013a) (ReplayFast.packedGroup 6 0xc5c9bd8e54a2db11ec6f385ef22d94dee07d82c507e62204037816308f60c4c18782431cc617bc0e292471cca4dec72c96ef0df21e4c38a881126fb0054886537b838a3424788805f044a0444147868f1cb94d960e290c489e33954162824309e2042404683e721b6058c16282431ce239b49b290512d8219747328e671ce60dbc5bb907324d54d96735933b07ba399a99dc0ff16ee468e39a87b70e3d13c672a8109058a39c4440806f00a2014c4d187bf1cca3984189830f1cc6468c73583ff09e202141758e6d180e169c6388c6506ae16c43728bcd20d20d44b1944f182120b140488e6b1ce222040378e6d0836169c0b6860507b6291473980eb0b6211fc0e784f11cad468e0298e650bde04247388e6d080605b48d18091082e399c5bb907322f1468e73880531cca39b42018e6300a21efc4d18109010a0bac603865d1ce631c436b83571cde2f348d1937ca67311e4994c37108554c0e23d87b1220e4dea3fdce6506de1fea96fc4172df641328f4d1e9029d46fe1f3840707ca0dd47324d6f910217d42f98e67237e39ca401ce7308fe04042f782ad01d20f744018e5500ca071497d8e5b059639746b792dea5f70714032914f221243d488880130479453e006800f229d200e1f08802a5e708f438d90eca52f06e40dd92779caa0c74731526d84f20b82911d0c72295486e16b84a3021e471472a91c9862a39828b0c47d22c1353e0388d4ea38b042472f91b71ce209348ddcdc71cb546de0858e6b0212021c736816d0b4e271c8d9c6e50cd1353e6a783430a96342405092d3003e00cc2e395f69a9f57fc01992d281c7042c0718fc11a9e467e2f98e709a9f4de48cc8e5881c70f9c20b84191cce39941b784891a9e038c3cc8013236d463672a81b920a239948cf84171cce353c8c68798a33f042c8cc8e59049239c28c6d071029d461e3d887ad0e3258428a0c06b021203aa899c1bb05661f9a897ce57065a0672862c0990572442283cc2b1056e397c8c68e5c9e2345f493b4f039cc20c5c72a4eff8bea39c2763ce6b08f601a410081f9054a00b40848e6b004202341f382c51cba026403782a90d960d448348e6f06ce20bc73187b705723f3a73fc47f1ce537f610081f9054a0084b608203252e0aa2102c02d03f239645318201004202347388205082a17ac4d18de5230a105c7358e6d0b4e56cc5654de59cba396472f82a504f23792531c201041a042c0848e5f054a298a6f2c25314c9298e1008e5d04f239b473585a71a12349c2d88e7104a6298a6edd37b20a239926ecc0fb00f5375e08084b09ba70fc47364dd1862e39826e7c48907a51fee2f88e6513460fb493587fb0c45371e1898e609b7f0dcc1b88e671cca1054bcc4db581324ef26d5c11f25a536a61268e709b2b35c47384d6d9ada1ec26bdc0fd1af5364e035810b1b2348046c5c8811ce136160dc8d769af706f4443c5f3049a0ac4443800f046e4d943a048878562019c4434cfd8be635ec67e4d819caa144c7374d7b8006003c8624d79813611e48c34d778a2639526bace55258a43226b8c2b50be20fcc23d94e69adf1f7c3234d6da20e0f4a6b4ce6d07ee39c26b3c3f91cd9200e160847f07ca144c2f78e6f1cda1b5c0e4864b25aa1f744014d4f8bee0dbc24483d49a9b4aa48374d49aa9626aca9c4d25aa8e55c4aaa85310a5628da101c2030c0a12744b583e5070218d2101c203039a07540e880d301b201bc1eb83131a7e352434384e309ce18d482a84c11a4a00dc0fc8d4d093a359c6a790db02823b1c76f8df51dfe3c0c9fe803f1a1d359e093818321b639fc9b784229a9b0c4cb0483131a9a353e0a181829a9b04f47804d49840607546744d4593ba28be31e8a2e9a8318ec31c8b2493af18e44eb4d3f89b6145a69ac5290a5e329268fcc3b1a1b30c42908c208bfb51f43fa85fc90e739fc994420390e6343436386cb02c2189c101946f061e1a34b1294090a1a347a698d509159534be10a96f504262e645d58b9f24da2e3a694cc2106ae2f82693c50d2151080e19082031f7d34960108fbe8bfb16f42fe4d23984e30dc2908c40965f2d2459e8521165d347e0d181d69a3b1a0c28b4d1789c6145a686c8730c0a05847df8203006212744b58d0d19d2138cb8e91bb22c6075c0d18d1586a241e2687c47d10ed3436439860505a625ac2cc850d20aa5bb48dd8d018032458a67acc25026a2da2291d6a70a4533bea6c8a3e99db57641904ce982c2145a4c5c98b025e04c4572498b93b204d44e8496792ce3c442248e6a92cf11342208e6892c70cc413248739f7e081431a44f181fe05b42d3840909621ec438c90e08717166482a424786de49aa05dc7190291006600c824701760e2c34e96c509e10e2e12380bb05d20e2c044820f841e36b2227c3db2cb90e2e12380bb00321a740c18293809e050a05dc0bb27f2258c0c34247848e02ec00c869b0d9e1b1c34c869d0d060cac18b83130526060467a92fb2e32113cbaa823f0716362c28c444f8d3a346a1c5c0bb1a06113c32e84a319d606040938cff0d021b3c17397550c0e208434286cf0d8e1a6434e86832e8a145c43983dd2a925cf4aa7857d2c6617541ab933917950a4e12386810d9e0b9c90c898b1a860a4c32e9051089e351c69c888107165d54303823f082e2084b6397451a56175cb9e438b862e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc6f38e6122f239c41028e5b01a60744909817d1cc6396486d82bd03e2008c8668236a2f339b43a086238f3a37f473887771bce081472d80d320a2023431180232199188e3bb8de712c6397c3ce8dfd20b21ff47388e651346100c3114dfd9ce21ddc6f382051cb60f9c20b84191cce39942fa917892c739c43bb8de7040a396c0da824d056203f46fe83e7082e10647338e650bea0dbcb5e91db12c543362f785f5209a399a6fec2051cb639c412687771bce034c82891991cca268c2f68aa9080639b23bbce7101ee1ddc1028e5b049e06d46fe8e670bea0fecb5e82bd1bb7398c8668ddb218e01fa6fed0bf1bf943360e892c49bfb37f4734809b0eee39b481cc2051cb6093c81c8e6f081e01fc37c86fd0e2a4b646ed8e629bfb081472d824f0eee06d46fe83e70826399402090cd1ce643ac158917aa1d742fc1028e5b00ce06d487480971cae072c6ba50cd849e0afc67e4dfd840a396c127896b0bde37f47328041080e01ec37c90dd0e6e39742e3862b0c1137f64b5845b2ade24842e385448eef081472d824f017e37f473990391cde121c2418e671cd21ddc1f3864d12d51dde6fe8e73017e1ddc37c90bf00fd40e61028e5b036a074c0ea8e552486398a6fec0bf0196081472d81b5091639bc0e98d7492c7032c1028e5b0bea08ea3bbc7150e8e02fc1028e5b036a1ddc73189631cde074c9218e5492c702fc06582051cb606d42418e691aea072c72b862b1cba07d44b14ddb836a07440e690eb1ca90b9615a82e4935f03e4b6d477783a207348668e5486bf197473542059ba24af41028e6723da26ba102d0391bb6039c0728205048613c43018e5f1cc239cc15a8ddb036a3424189830f1cc61a341b4882d0eaa1ddc1af86d70a1a39ba4d7d0391ce639546fe84f11cbe03f44d7937a9bfb034c0108dfca57b39546ed81b51bce42fc07b8e6d25ae41c437f807f21fb103c73850399bb643f481c91ed9caa474e0b68e6ca1fb034c01090fd1bfb37f486d50fd9bce39540b590fca1d74a7c8864dfd82c639546ed81b501ce060c1898e631bfa081481c8e7309e20b0472f80fd06d20b9490a87589bfb060c0b18e5516ee1c743be851b061e0c4c6ed8dfd04024bac81c93709bfb073c72b8e631cba0d3c19891b103d216545444ddb9e06376c6f390bf21d5376e6ed80d3047e051c73884f11cbe094c72c80512332436c11581630b7e39b4b63841520a2399c99d8e6a9bb7034c07292dd0486396401090db02c639c41298e5f05d639b46fe8e6716ee4cec38f8e6b0f3a376c32e84891ce543ae7388e61062e0c4c8f6503981ca090c7388fbf1cce17bc0da8e6d07ee40e40ac8e55029e1c7c838879d0dfe0f448bc83d30012399423d807d1cd641446f350399f7e399c07282431ce239b41fb85ef01a645cc8758e6f03a6395481c8b7721b61c7c029879d22f23992875cfbf1cce121c87581611ca945ce0e895eaa1fb379c0da81f91cb200fc87e91d31cc607440e68e55253e03dc8b951d38402397415c83551bce07e487e80991cb200fc03181b501ee43a48e98e6f1ce2074c8f6d0391ca9474e24382031ccd43f672c82551ce143ae0da80e504863efc2f78e671ce2053c1fb822f8e3e1e741e941df9cda05b472a8e6103be0c5c72d41df9cda42fc6f3816d1caa072c72b809702c6034c86d80511cb206d415e81f11ce2092487581df045d43ae85f8de702c6034c736816d1caa072c72b82bd1ce2019c04b809107ce06d42fa8e67082e39ac07f9160a17f05dc73649af836a0b04244887f135e02640088e5d07aa17bc97550399bce03dc73181b501be036468490391ce642fc87582551cb239840fc92e5288e0c3c2f786011cce1a341fd93fd1cde073c72b929f22164b9c38f90711cca1e7437f8f1100f213ac0048811079e39ac24092bca1d7379c07b81b521d6396401f922300ed43ae81c8e731bce03dc73194471cce0fec9fe807f1cde1be40e78715219b442c72b50bf9bce03dc73181b51cbe0acc1b4825723a643f281ccde701ee398c0da91ed219a395c0e78e6f0dae40e485f8e5ea073379c07b90cd1cae073c737848b23da398c0da80df01b2018c684903904aa396473081f927fa4b941878e670c061a340918f111cca454c973960f0df140e67318e6f0dae122c07b81b521fa1f7c87585ef25ca222c81c8e58a17f03dc1b48257217e0d7aa23c0e50c0a4b729fec0f7036a0fec243870d248a0b041598e6b1ce645ee32e8e5ea19b47b46f3917b1cce1224866517b828e062c0eb8d091a4e04548f68de7219a11fc2428e6b1cd245ec1be81b501be22046f38d0925ce399402f90532c2e57643019408a19b045404b81b5219947b66f380bd05760b0415a8e5d1cc6397c0e881cd1caa395c0b591ed22f7396401f825522f547b61b292ce9adf01c444080eb257e0ab416882c71cba396c72f81f51ade08dc3a0878123d9160e15f824f08ee126c24784950c9639bc7358e69081a03ec6bc858309614ef625d9184a75722049b2937b9b8e398a9b2c2b30582397c739810d092646128b6c07300d211ec07d937b0df21bf43c990dd22da4eac72a82391cb60c4c9758e6326ca397211cc3fb049e17d411c53ab80e64dec37c879322da128c1fd83cb062e396c210824f2ca14dee1fa80fb02c65bc403f96ef1cbe093c72c8e5b03f2) (ReplayFast.packedGroup 6 0x7c05f80071cd60534a288de6829b054472f80fd02be39b4962814d20e21bfc738840f2de105460038e6b006602fc1f28025018604348c49706800f00cc05f83e50bde057c72a91d301fe05447378e6d01c6379c6bb814d258a102c72f871d20e21c6c86086ff1cb601e4003823c81c705b40714d779cda057c0a69071258a102c37f8e7e82a303fc01980bf07ca17bc273815f1caa474c0888d09038e11f487a8097229e395c72d8121242502fe0af83e702a241c437f8d771bce02fc72d871b1cbe4b1473f4f1da5b2399273fc0fd2de239c238dc03101861c6c1629370817f35dc6f3815120e21bfc38e90c107ce474c8bc91051cbe02fc38d4d7782a21c7c3db83e70056105c20a8e6b1cca39b42d38d771e3a397c38d8d931cfd44161f391d306fe441403d517984964344882c007046905460af8e55037205420a6c15f1caa0444962814c82a3057c72a811102a11c6e0af8e5500ca474c088803322f20b2416282c7058639cc72d8e631cba071404c9105221203fc735871b1ce217cc83390c1082e1c746f392c524751c6e1f285ef247e1c6c833517982be39548e98111004a00ac06180eb104245040768e6b1bce05ac0dc910d24f641c400186ff22f14dc62788e730c0a090a99dce7102d6486c86452e789361254737853b1cd14b669278e70a57b03dc6f3529f84ae39c2925c40f1cd9490e72d92239ce2486e061824d049e397c8a08de6a427180c34651d3a3a64dec17e8d0905820ae47398e5d0c5250228f6c15120e65a3a413c8271ca947a6300868ca3a7396c15b8e5d057e39cc68486292b8d41e615f8e730186124c83c51b38392468e18a8e629a1f16846874ad388fe128c73489671aee0dc45694811837a45822c1c5f3057e093c11b87410f6e1e042c144f188fe12242428e6b1cce39a40518820802b071437e806501fe431472e86f90f26051c00680150fce0af41598e5b1cbe13c46f392eb0bde18144088e6689e30804278518d838a05ac88e922301fe45e60ef8078a23b071403280ff00060024002803f221a396438f871925ca1e742f788111cce181473990eb88fe0b0488450d184965a0a81cc3cf1f83441c7aac7b1105d3c763f0879d1cca3c74b498e669e3b0f9c2d380ff0eb639bc23e81bd1bb712ac21f8d4f20a91d6e1be83e70b4e03fc25184231bae12cc23f843f1ce6189c82a875b1cb201440388d092c4d35de07f84a31cd2259c23c84aa8eb739c4129888100e21d6c731921b24011d6e2d380ff06d220b43ad87331c0235da6c9c49d01860b246c591409a9f14e42c4487f859244723fdc0f702ee01e2311c5ef07a50e2e736810b0922038c733806b018639c444083f701d60e2c72f80fd0c46364c16982cf1cc6396c72e8369046617d439b91110eb25b22311ce5f1ce2042c7338e7320a2466472c82530ff50e2e03584910216030c738888101d6399c8c282c91cb63c7430682331555092643f83cc81c739c4071837d1cd20dd4732836d049239ac237896708f239ac1ff80ff1cda169c62384ab0f621e3c7aa8e5920b246ca124c0e302165bea071c49b2bfe144c7368e5501c6396c3028e731ce222042ac8249071639aa124c47f0491156606182ad056a15621c5ce71110201ac061810b20a24664b4891850f7e268c6f242498372019407f85a70812461c25840e39ce20e2c0718e6b0936030c440823304920ab41588559a282397a124d5ff0bde144c72a81b90492398c07f8db521a239746a78e568717144c72a81b92bfe17bc0658e71046647a2124cfc12e0108ce124824d1cb2416472f40e38936144c72a81b92bfe17bc03580c30216038c7398e71110203ac0a782cf0e3a3974860906681c739540dc918d01c5030e1198de701860f9c3118e6b01a639b4bcc83fd1cc908ce06186231cd6077e2068e70818739b43118e6b018611f473781d51cc6074c72a81cf253e077c73384791cd203fc2d3816d24761c7c3db84b3087e0e2a061c6231cd606d40618e6303a207340ea8e55253e39bc8e9910d0e3e08163db882e8187188c73580ff0466030c1028e5b00ce06d415e85591caa074c8b08e6e8ab3081472d86231cd603fc15e92fa8187188c73580ff040a396c04b80c31cae072c0e68e5525f6398a1bfc24f1ce108ce2f781df1cce188c73582051cb608cc6f3837f082a39c47328e6d0be6169c739917903be399c3118e6b040a396c03381b50ab2376c8cb87e70fba1eb4255843f20aa14e42cc85891cdd376e1028e5b056e18ac72e45598c4639ac734896706e22b4c255437f83be399c3118e6b040a396c07380d307ca25ac011837506fe39a4237808b01364b1c0b1815b1caa492c73181cd03aa395c2ac8e6f0a763112119d039040a396c15e82331bb540e61028e5b1cda42fc738824f2072000c87551798132026c72e8dfd8c5639a20efcdfd03bd1dde1f491f883bf188c73587771caa074c73785a51cda16c40ef83f102b6287a6fec6231cd61ddc72a81cb1cae025c0da82051cb6019c07f81d11cc60af40e98e6f07ce45820efc7771caa074c73781d11cc6188c735847b03bd258e3d884b08eef39b43118e6b01fe468c5bb4623840a396c06987771bce39c44b18e5f0c4609247308e592332484c7368dfd1caa43363cc907116ed188e73686230e3e433472a8b7782da2dda866c9631cbe)) (q (ReplayFast.packedGroup 6 0x8472c823b01d6023424983e71d8e038c73984931cd6127c73780ff01320314733806922c20abc8bf8e5e847702640628e6700d239c407681090216397c73582af04f2094c23d86f6818b038c739823b018a0d8472c82651cb6298caea42659ce2038c7398d931cbe0d8472c825304ca1ec488882b103e208d21b0c0c51ce2038c7398d931cbe08ec0858e6b01aa03f402892dd1cb6019c158824d04ca1ed43ae882d0eb6398c72a81b9238a25ac0478e6902c611e48c34265818a39c40718e731b26397c11d810b1cd603f424e826507ca0f9c8db882f1b01031673880e31ce6364c72f823b021639ac07e888100d6001c2f786051cb60ac412680c50eb21d7c88887b7046e07bc0f88e5900a200dc132c37506fa399473483ff1ac503160718e731b26397c73886051cb6093411d810b1cd61d6c72a8e6d0b4e031211dc0e31ce61274738888100d6030c11d80ea847b44443ac882c8477038c73982d51cc60b3c72e8d931cbe39c41698e5b049a20b43ac9111231d038e738888100d6001c07185ef0be617c472d8e67046639ac07f847f047a396402881f925ba00dc06a836d06ea0df411d8e651cd20f9c682423d9ce2038c2f88e670be6396c2f7823d01aa298c121423d9ce2038c2f785f11cce08cc735847f01fe17cc72d92eb1cba0aec44080c304760f9c20a8e651cda169c2588ad30f6a12543ae91851cbe094c936423b811a43e4670423382164b7a071c2331cd6038c73384891ce2414473283ed06de0f3c3cd90c1047a099472d82bf021639c403580c30476419c1268e5d1cbe12ec8c4426584ca0a2411e80e31cce122473882331cd6414473283ed06de0f3c3ce810b00d2220406192eb1cba0aec94b871301fa4ef472f426581c639c4320888100d6001c306826500a207e401b85c90c0d099632080e30c1a08f41198e6b20a2042c03580c30f7e099425d969084cb39c41198e6b20a2268c11e810b1102030c9de8de4847b08cc7358e7101c6399c8288e6507da39b4244836f079e1e643ee810b0122058c1c58e6f037a168c2c586d71cc6398418a851a846739b40718e671ce20fcc07f84891ada1cd2071ce7101c6035c24784951cd639a41198e5f047a0f6c82c97991cca11bc96387bf13460ffc624423d8c82038c2478e6b0466126c73785a5092a39a46838d0b047a190433086c908e230cc6698c8d0dae15bc2219046847b1b94330423381c6123ca5540e39ce22204035800701c608cc72f824d04a6396c72c805103f200dc1ba83812d8d08ce0718e711102156403580c3021246248a091851cba0b1c72d809903ea398c03382330376105c735823d01fe444487540e39ce2220406180e31cb6099472f8109230909960718e5b04ca39bca55810b082e02440b1838a84cb39c4440855926f6122c36b882d0c961e843aa40e39ce222042ac80e31cde06f41328e63085a397c07e8361105910b60718e6f04ca398c36b848b1ce222042ac806b018604248c48e5d0e6e1d043c0864a84cb122c7388881018635ec72f82c72281038e6c28e71110215641328e5f01fa0d843ad8e55110e11fc7358e6d082e038a1b0c0671ce2220403580070eb21d548889261046e4de473481ef1cb20df4028803684cb39c4440855900d6030c0849189228239741638e630e6e1cf43bd87390f46042400380c30e76099441a842d06c1099639b873921e207d41ab82648e77001c061873b06ba10b672b832d215a14e42a68e69090a36fc2165057a3a606723adc82d2392398a124c2b108f60fcc2fa8dd70f62441c88891ee818b03140dc82b100ce39c407e888100d610248b08e6f01c646dc20a824908fe11e47398e6924021d6c73196cd0f690926158806720ad03160dc82b100ce03f473880c51cda10240b691871bad004623d81b902da0fc412480112f6909260b683f104914b6624c82c92281471e2d38e6c849306e412450d988f60fa48e34dd388f6127c7378dd30b4a375a6cace671cb60ac403480ff08ee36547398499093e39a4737809b06e6374c0de90d8a4ef397c07e824303f2080472c8e5d04a6460a931c1c7039249da73fcd271cde11f407f92e51cb200fc738840d04aa01ec38187b7096216847364d278186126c69382c523624d72693ce6d0816342472f85131a4e39549628e7f0df21c5412182d1029e07147315253818646c48c251d3865a494a781c16b1e0546c6086918d9cd645ee7308317062639548c68e62a2f300fc3fd514f85621bf488891789aeb39540e28d74a20b0b149ae464980e64af22c6c0070186144c73786d722ce163441a832d0a7219226d4c7932d1d19268568e5685cb030c03796911cba1c043ae86f90f42018c44080eb230a0b4c1688e5f1ce6398c07e8257090a498417283590c9121fe086887e9aef379c6d48d7722f536a66c580c31b520b248c94d7780de35da6d4cde71cbe36a406188191cb6453c731926706d2379c6d480c908ee030c684859b220a395c8a5871d0efa46c472e86292c4a0c3c73051059a1244128a7cde7103246ea882cf4d1cd2120473386051a4e090a6d4c2d31aef206472d43d58bee36a41ea471b9dfe0f5693196bb07a9001e0af80072d4105462478e6a829b04840919212817f4afcb83400782be39548e98111000e11dc24d8495091e39bc7348e6b038e026c07f90f4800f) (q (ReplayFast.packedGroup 6 0x399c071823b1cb60ac40628de7049603f41618e6306be25ac1f38e711aea33f428981c91cdd0d7e2f7823b047a399c0718e730586398c05f8e5b056203146f3824b01fa4bec72a85131cda39bc0e48e71081e33f2172c3111cc10b0e11e8e67091e02fc0628de701c608ec72d824b018609266b78e70817f08f4733807101c608ec72d82b1018a379c12580fd018611dc1248d75258a398c95f8e5d058639ac17280bf1ce6414c732804100ee1be473890dd0be61cda161c2c31cde038c11d8e5b056203f40628de7049609246ba8e63047a399c038847f08f239cc73480a3240102fe061823d1cce01c423b80e30476396c15880fd018a379c12582491aea02fc73142e5858639bc071823b1cb60ac407e80c51bce092c1248d751cc608f473380711b210b0e071823b1cb60ac407e80c51bce092c1248d751cc608f47338071018611f424584831cd639cc73482d521f5092611e8e6700e203146f380e30476396c12580070186342428885131cda39bc23e848b090639ac7398e691ce2362c1be90fb081e0b3c72e918f21ba1be4868924f00723994aec8f6f20a508f611e80c9049108f60628de701c603f411d8e5b0562092c77f823d1ce10926161806d05ca12041248e6885cb038c11d8e5b056203146f3824b01fa1c6a124c2491cd603146f380c321f6359c071823b1cb60ac40628de7049603f49f38e731ce20b3c2fa8e5d0e6e1d0486e879d0df20f4400490d085870f2c071823b1cb60ac40628de7049603f472a82c30bde0b947398e7111020fec11e84871cde0d7c73192011f264f721afc24b2e021cf486e90710df248fc00290d085cb038c11d8e5b056203f417242c381c608ec72d82b101fa0b0c73982e589120f52161ce55049239ac071823b1cb603146f3824b1ce217d41fd8289248240ec13ccd771cdd0926071823b1cb60ac40628de7049603f41fa847b1dfe1b9a11dc23b0596397407180fd018a379c73882570492460c72c424981c608ec73880c51bce095c1688e6300de001c0fc82492d323994132d24f049b5b34380424983f2038c0628de704760b2c16982ad01d2036c03780071cd20b949278e6500be00dc1bd8636847701bc061823b1cd643ec734824d0492399a126c23b1cd601bc061848f0499092611d8e6b00de030c1248e6f092209366c580ea849308ec735806f1ce2038c0628de70186220407584931ce617c415a9075047308e4730423b80de038c16b80c31ce2220407592771ce2038c25182d70476399c3028664847717bc0628de7081a038c6b88e73093e12647378e691f8245d2071ce5f01c639c211cd1b3038e39520f8c2c31171070e1fa8dd882a345c403d402f80e203ac01783e481c703146f3888101c617bc11c81c31cb6494c972823b1cb200fc0a88e670be20fec739807b09321be46d48e6882a303146f38e7f02a1070e0718881018617cc2fa8e731cce0b248de40e3818a379c071806f1cb6093c44180c51bce038c0378e5b049e070c0368e55018a379c0b58844838701c4037936900da0c8c3068e67018a379c8b6835e81c722040628de7000e030c68480e30386093c12a82391cb63964730918503f20c4c23b830f0c923c44732840703e2399c781924683e339947318e730936125424783db1cde11bc4b38d588387038c7398881018a379c0618249049a396c30681c3231203ac72e92bd058e1cdc731873d21ba1dec3ee86f903e203149258de6849b092407188810186461423b83e31cce535c1268e6b091a12449d58e691cde03146f3809b07f6498c07b86ea849b03146f383fb1102001c68480ff049a39640fc8f111cca4364020879d0e063762124c881018a379c06182491cb6494c16292e51cb208ec1268e67104239fc735424d818a379c1fd803f08ee4952124c0e31ce622040628de701860afc0e1918901d6397495e82c70e6e398c39e90dd0ef61f7437c82491cce122411e4249818a379c8df80c51bce07c603f858d2589070e15f8881018a379c06180e908ee08ec11e8e671042126c24a8e6b1cde39a42068d790b06070c0e481f51cae398c72e8343259e07c472c423d87f61b9a11dc0c52579038e44080c30592038c0754239818a379c12782551cb64b9472c40e38186220443f8e6b018a379c24c8e69093a399c8ba879d0e061e6c860849f1cde11dc20680ff01c6396c11c8dd1258a01e211cc0c51bce001c6848005008200fc7328e5903f23c4418d882681c7031411c8de6818b030c0358e711102038c739823b0492031472f82c90ca603aa062c249047617bc0628e6701c639cc738888100d6030c11e8e6b092641440758e6505a60b3c1f6836f1cb6397412691db0e6d08f6124823b0bde031473380e31ce639c4440806b018611ec1f9823d05a603ac24c8dd31cd21ec41b99788849308ec73881091cbe042c73580c51cce0fcc23d85ef238e35b46eb423b818a399c73888810476396c13280d501ae0424085921b1cbe39ac8e3824884cb03147338e710476396c2fa80e31ce6220403580c3047a397c43f82c925b239ac0758e6908f60fcc24f8373207239ba11ece5b018a038c7398e71110201ac061823d01d6124c6ca8e6a847b39c412680c51cce17d40718e73059e0b5472e8e63047a1cda11dc0c51cce038c7398e71110201ac06182d325d6575496e92971cba) (ReplayFast.packedGroup 6 0x1b2c368974289e317241f0860688ef163434f858b0d42331c2df8ac90d3626144c0860707ba318c31084771ff613c49a844778d3e1a8466383dd18c60f844c289810a4a11dc651805f09b65764909458d8d3e1a847de8cc68b171a7c3508cc70b7e182223bc52508ee160e26d8ca288ef149423b45598d3e1a843268cc689e30c3c11f94091e21124e1c4839108ef25f4651444380ea38ca216c0331e750f56098812f17150f4652393a0879f12fc82f438babaa18c21bfce4f1ca61b5c71b43618b9a55aa1afd2a32dc218ba172c06f04690b0e26d9456857f18f43d542798c7a029c2b7886684931d44182423d87564f7a11cc6412d0908de0938df8840352a41b541df84de18d20e4c0370b9e09cc071c4370c6903460598107210503262b685691951031635d86952b5d030e344831e802f04640cf401581fe4882007c1f925ca089c8499350800f001c0648e5e800f034472d937b001e043473580d11cb6030c00b8e55018a379c0b580070196031c07682c1223a39cc03b86f9002a4552068ce61002e39540628de702d6003c07680e31cb2456c38187b7000e0adc72e82bd1cc60afc73980d120f239ac0658d091ce218a4206882f096239bc2ce90cf061a5892071c007057a398c1588e5f056e397400780d120f239ac06180171caa03146f3816b01da4b3c1a18e571ce2103403f90c72215030e00780d701aa033c9218007001e033c0628de70186371c73182b326ca463472f40c9800e0acc73182b12375001e00380c9002e395400780ed01ae035406780c51bce038c99d8e5a81c7032400b8e55001e03b40628de701c639640e48e6b021a397c0b593812db507260e48e67018a379c23e847f1cde39cc3028d2681c7003c06a81c91cce39c407181f9002e03146f382430c0a39cc23f8e6b1cda4b140c0840f099a26fa0e4c0171caa031423d8489090e39ac13c8e7281c707e400780d5018a379c12180e3253e397a071c00f01aa030c08684f11cd639cc23d86051ccd001e0718e5b1b8e001a071c017018a379c96280e3002e395400780ed018a379c0dc90c881c7003c06b80d5019e488a003c0171caa398c0e2800f01da03440628de7000e038c72d82370132026c0068e5d1cd2080411c8e652d3239640e48e6b021a397c0b5823a8393001c04c8e5d0402026c734800f01a25a6472c800d0006005c72a81c91cbe077c37c8715247d077e0628de704a2003c07681df00f508ee88690c72db508e611b800d0006005c72a81c5001e03b40628de70472397c0868e6b080205ac8ae8078847308dc04b8e57001a005c72a81c5018a379c00380c302d6443438e877d20ad08de00b8e55038a003c07680c51bce018c3f391090df21c6411c81c9046e3c7472f4239802e395400780ed018a379c0318007018639ac0868e5f221644bc87f4237802e39540e280c51bce003c07680d1019e001c68481c91cbe398418782351cb200fc12881df22d108d60fc8f10839303148bd8de681c7003c00b8e550462398c0768007018620a41938e57017f0be40ce4017818a379c85f8dd11cb603146f3837f1ba2396c0ae80e321ba003c00b810d1cd603b40628de700c602fc423918f0dfa39748e48e6303760af487587e71ce611e46fe41958b4a162a071c00f018a379c00b80e32362396a071c6f9018a379c1bf80bf801e005c0868e6b01da03146f38e6d081605dc03f40179cda03146f390fd018a379c72f8dd11cb6453c39880171cce144c7378e6d1cbe03146f3800f01da05dc0de85a303da39841b491a2802f397c6e88e5b056203146f3824b017e1be43c990dd1ad23bfc11b801707a102fe0628de71cbe374472d824b001e03b406880cf000e342405f8e6f0a1e39b41fc917900f6396402082e520d63c4473240bf856203146f3824b090e06f400780ed0e35003e11e8e67001e02fc24d82391cdd02fe0ca8e63001e02fc11e8e6700e203146f380e30476396c12580c3039239540df81c71cae39bc04f9201049239ca0e4c2c31cd602fc11e8e670476396c07180c51bce144c7368e6f081616848a787b11bad0656007823d0392399a007c2c31cd602fc071823b1cb60ac40628de7049603f40ca8e65008210041af91690df2003c86e8234832b0e2c72e80a1058639ac05f823d1cce01c4071823b1cb60ac40628de701fa018c0618375032a442404d8e69092a4afc0758e63059e39cc401823b1cb6467c14441958716397405082c31cd608f4733807101c6030c1b0819507ca4afc0758e63059e200a0cad111018a379c03180e301fa02fc11d8e5b056208f473384951cd2026c385872104960e2c72e80c3079e398c872832d068608d472b801325ce06521e7c0e30476396c15880fd018a379c03180bf047a399c24a8e6901361c4c3f0849b1cde0b0c735849d1ce61b5c96a8e6c871702fc071823b1cb603146f3824b01fa47621b0c0c51bce038c11d8e5b07ce453a1afc04108023762161c0bf047a399c03880e30476396c15880c51bce092c07e80630186123c1618e71110203ac1678e5d01320d7c8848db50dfa17bc92790531cc90d7e161823d1cce01c424780c31ce2220407582d506bd0b0e73882c31cd2026c739823d1cce123c05f80e30476396c15880c51bce092c07e80c30be635bc859835f9cc607260e281c91b010b0e73980bf047a)))) (q (q (ReplayFast.packedGroup 6 0x37945fe509d826a04bc4fe509783d22f7a849c1e916a9421623c90f4a0cf1b6c895836a9467484c191499789c61c9c82b97150eaa379c4b5480390061b441a8843709c65ca49e6480386a21b4483386cb2c8248a41d983a12112200c4cb8a3320ad41e65da81e917a9371e0f48c8a9467009c27186d12cd21b3c506c5cf2c4d265e22a81270a72371cb8281190afa520c4cb908516bd265e50c869f146641e489282ef0ec240d49db8c13132e283283cc9fb0a5e2f52519ca190d3e28cc6fc81e317a9419e83383510da2544483c5085970207ac4f3507989c61d547b796cb0a1141d622a84e32e2a146408b8dc6a0cf1b44a8783a920ce543482b42bd857a0ae47cf50678d9e11546e38cc78b82571a519ca0d1466331c6bc8a30a0731b3ca0996ea92370cac68548038da2200c48d950d2cb2415c81c950ea0af138cb34872720774e6c78e50399006246c1de96590da2138cb3486cf08aa4ed42e096269ff7425c9db496da6260c2248dc351100610fc48d86cb0da2170481f858f0b2e16642f4829b2f4225b47ead39d2f5935e61ab9416999b2d545b293b71749246e2e085e9119e228a401d03f1006163c1a88639123615f43588fc102ba3f549af8ccd224a1d8481a8d791e9b4ffc6184d79a76e347ea528cb0999b33345cf4803948e40fc2cb84e30da259a42cc858f273a1e5c40191590d9610ec28c83e50c9a5c1c3338295053235e2523d03f0b2e138c36896690b32163c9ce879709c61b44b3486cb0cc61b2c81c4803a07e16642cb858f0afa246c31c843f09c61b44b3483510d96062c7a68145247a200cbd480250f2e4cd47e08a4720764d7c36595db0cd2042c0c04a478c723feca0e8d1f18625c0c1ab964319961dd43518a469a3f0bbc0f4970325520cd4938835504ba0c9c31982d32f56190461d8d1f1d6140fe27186d106a24a0c91e851692371b2c36884552c8240fc2be85970b32246a81fc6d12e0a4f446e34ccd96ce07ac4f7491b8c7210fc27186d106a2115409387552a223fec48d8bed18622e7c3588357199a425c852491b89c61b44b3486cb03d2246c3cb903b8cc640e633484cd0c513fee31c95129fab30ec66681eb149d35e63268d79021a58c41554d79ae0e09a421f83e32e06415499f83dd00e203ac8f085990dca35e27e0cb5717c22fb46f28bf69edf200c2ab4f3b8242068a78ec137027200da781c5770b65004607f80109dff06e48a5473581fe1cd2763c55f251d10ce219977e9d2b0d44b844e7f8c3a5cba710c2511c4139f607c96f09ce715b493e4e7184964b6a737c481276539b622093389b5310346d4477788f61dda735c59d08ed16ae2d597b09cd315ecad041ff83fe5ac2733c0ef2da1399601d958a82d305a474a4e6380de5a42730c5732509397e04a8e7c9cbb136cb8641a58396069272dc1072e99396634e96449caf01acb3b4e55a78a5542729c49f2b9519d634a86749c9f18e49a749518ada254271bc63b2795114e2b284529c1315e49974dfd8abe4bda6f3c2fb2a5137962b694969bb3186ca334dd3882647826e8c05b2139371e09d813f00ba543a6dfc243055a49ea6dac17f2ce50d8603680a103f6045c02d8037210a0d041b04da9807e09546ec424787da091a6cac37521cd364e97583469b2308fc1054d8b8ac6064cab44d8587ba136c28a4d818d22502a6bdc6a10d551b9e34e86e69af315c42d94d77876e4d426bad4f7239d245609a89149ae304d4613428d814e15bc81f828c9adf1a4c34a8c549adb18f4bb44d69875a179a6b3c099222d358e139820a9ab30bbc1844d2788fe5092685c32106460b44b764d099e5605ac70e45c98b7a1722683c691226133f610b8c8899c3138c9464c898d2e1ffc36287ef0ed63222663c9ff2e2e27ea646c63b04361fac3b18c898fca17725c8c5bb0cda4cb43184b3381c61a1cb5c4ad3a6364a2a531cc252b0a283a523c83d213128ee061860893471374ac4498fa35618d24c2cee5035e3a424c0c029127a208c4a0496782d605b46f7488788f6491232dc65b0da5220e34482fd05f6559a433c2ef2771160626e84372e521422252c52b094a1604a7740d18b82038c2f6935300ae0a5c0684845875a17b241ac5170a2a057c9654829a14a20dc3b787cf2b3e0cd2413cef31d9237fc40c8ee8900706740d181cf0aa11f7624293288f431e843ee8ab48fc32db41c98b6e8fbb4b8c3d0838d15511eae02e91f08f433f54971479b8f3604c409a89f08f3728ec0978b908f0315b49fd477d8b8217a42f3805f228d1d2624385a3079a470c299441da0aa1d7c20e433181fa0da419887488ebf123421e45898906168c2c4415187de05423adc09b21ad1d2e0fa874b04bd176e37686730bb5123e2c985b1091e146a3acc35104de5dcca354755ae4e45623a8c05527d102d602a80b48e7b2abc30e8c708e7718f431c8b328e7318d4154849926dd160e10b858306151cde2e780e2811f01440474721ab06177238dc26f06a20aa2389c21705de4402375c6e520791b9e372898e8c971a5c8234649ae065c1c82a93848c6f1934b4046298ca247da2e4c3931c1116361dc8eb68ab319cc82144938d9211d223bc5590d3e19c43368cbf08ee330c5ce8ac90c3a085c18287670fde177c2ee84930c721b9463194b31911160e98e85de89270e442c184928b17) (q (ReplayFast.packedGroup 6 0x3dc01d814b036206e438b87190e0a1cc4be281ed08961b7436289e113fe1dac213971b0dd104a60a6804712424ed44908e5d0276046c08b811100564c8c26d86d10d9e1b2c2d985b90b2a41248258e5b0252414cadf92330b7e365425a82ad012e06a40db8e771d7e3b0c6f78967090a03dc93d41299242397409d81172731011e0a683510da21b2c13b813f0b2e16542c981a1048a01b428980471db63c3404b80690b7259acb43829905420a7c72d81b71e263bbc7718ef31e1612041b982af03e6012c07e818d0e99011e1a881a1101e0f540c98f7100d20d4440783d50326216c0d0813f0da21b2c2dc966b2d0e0a64150829f020e03ac1568f751ebe3d647a380fd008e07cc09581d902521d6a095c0690256278c4f481db025a1d6a095c069026a04ac50781db0eb50f561ea8a35026a27aa122c351029a165c2ca81a1027e1b44365824506ce0b1c15682d50b7259acb438a191db63b247798f191e26025c0db811501fa121487a42458b2e16542c986d10d9609142dc4827825e42ca407c80f213a2782122c351029a068409f966b013a5a1c14c82a1053e041c41380eb048a0b4c3194a19834e0cc67928f751ebe3de40b28e1e848b0cc40d38f251ed23d647a38f5f1e9e0594122922c86633b6c7838ee31dde3bcc77482450661209e09f806b00de212c413480f825e04c45a841f583ea4bca27ec6d10d9616cc50c814d06a21b4436582770b2a06842dc8ccd05de380c5218193101e4c8c09f84fd1db5203e52185632c7e41248258e5b1eea385441f966b1d0e017409d8111022e3c940a587170e0a203c225906c9c0707840978c2f03263b6c09f84db12fa3974825813b022e380a666c351178607845044a19941a2daa17ac3570ede58b419b82f504c128360f089f48b2f1b4436585b289df13bc098812f172505361a8814d046f53a491e81e78b1e345a0a6c6b106a2053411b81e7223a165ca7a499783d22daa2cbc59717e63d246554597a15a1af494494c089fb04bc67741e7846e286436881e722b2138c2a9939d132d08de36884e303ce154c8ac86b1029a09dc11b84fd0b2e07a49ce899703c229224cbc45509c61b44281805d06ee59a436789968b2f30d482e8b690d2e1ae42b486ed210e513c22a44fd8d721ac40a68277281a0324376908709fa44bc82e44fd86a2053435881e9281a1ae406486ed210e32a45d1967117e110ce843912e846f1b4427181e70aa615f40a686910d7210cc11b8f1f100220dc9e286410b32165cb34939d21cd08de11b84330da2138c0f385530b32165c2be814d2cd213f434886b906a215a44008837278a190446c90e689fb540411b84330da2138c0f3855322b21b3c27e852f273a1154281837700ba283417785690d7205348364a0d89c659a44f18997941a415a27ec23708661a4435c86d109c6079c2a985990b2e15f40a696692cfa22b42b49138846f10cc34f86d106a205345dd8b65132e13f411b872689fb1a4435c8f1f183e1bb4a028135210e1ef427e8d590712175c10685ed1861265e2198b6506a22eec17786b90da2079c0a686cf0d96265cb7c8c1e932f21f427191592cd21154281837700ba41d4b1389970826189c3304997980a265c2988a1288671a4435c86d109c6079c2a9857d22b20d440a6843303d2333441b8801086e53e23f1d0a92aad10ce3f185690da2138c0f385530afa10cc9db82ef0b5220dc3b181a7060d10ce1a886d109c6079c2a9857d0fc615bc5ea978123fa2f2c219887d0b32165cb3486cf132e280429890851d611f8e34886b90da2138c0f385530b32165c2be814d2cd2200441b93c5273a42120f3c351029a138c3689669031644ac2be85970b3205140ce802521fe1a440f386b90fc644e64008837278a421632090e68fc70d442b4856d210a1f8c22a8c1ea10b11545c647e38b521154bc045a9a76e44e4b2141e786a244ac0a281e70ad215b422a8caa83cf0d4489581450d62079c5ad8bf308aa42b20f3d0ff0d220d448958599033a04442a681450afa48f40c586b1029a1af4412876d22962dac93a906f057224ac61b869110021f8c22a8d231ae23b242d48f130376079c842514ba9761af40a6835105de44ac0a284552df252b287fc6b12a460d4489581450afa062c358814d04ee43fa36ec3570d72209436e913f8eda19c4b1650ff88aa1ae4a0680c910021bb44128837210e1db487f912f22630d5cb1d962ca25f33d48928b68a1ff43fc5f8512b86a248f468b511d97622ff465b8f498d7a3d222fec6a10bf9445e2b48bd4a22315a45f84a338d9e28ca87fc1e920b943f62b48caaa1cf1b2c87350f9a95a069cb2150eb83d2278a85bc12f141e07a451b503f9e3e0d5cbc04f518d12342a7a4c56d026a4be278fc56d2989383e5e9852117a9291e2e09624829b291c0a648039ea23d2478f88191c1d0536271814d02ba14643688351207e200c8ac896b0b1e4e742cc85972cd21b2c3cb932aa0b742dc1b348038b32138c36786cb2f5248c4aff90c7246644fc331414da07e166427183510d9e1b2c401923d2f52067428c92312bfe053419190890655200e401903f0b1e1b2c913813f20b63494b0550e78f2e198a86ccd1f1755435e5d296b7195543466488de5190143269349642a18f1b3c9098326a17f35c49458cf4a16704d450750ad97ca) (ReplayFast.packedGroup 6 0x4ec39895d9022e599c5198d0a80971b2c368874b008e0d440a681a1048a04fc4078ed10e9a37d42dc8063012e0d44407813f03ca07840d489fd140e27fc003852503225a1c14c82a1053e396c77e8eeb1dbe3bc477c837103e6012c12888ec8e9b04fc1a8814d0342203c768874d009a20160d480068e9b1b4436585b90216436a3a5c3510d9e162c3a5874d05fa0a4a0e2c01b004a01ac0e2429382ba060c14993b08e9b4a6487190a68e97057426d8e5d12424c8c9cd81370e623db47a8424586a209143a5874d14321b2c36786d1029a1b8c4908127264639742ce8277100a216c183876b103e28d45a8892912492d46183876b103e1d843e6912d185e064c2d9857d0a7e19bc9ea4a35978644b482e4a1985da4d5a42dc881048a248436786e30e9a4c8c72e885b124b2494398485b8da2216c8938a11925a231a4d7cc03180e064ca3e92711812259e12e9706925b18743108c06918f546c54d485b8e9a1b2c368814d048a4c8c16185e9052a16ccb7286348e9b1d2c1a882450dc6248442d874c900b231c49688050ac615bc60891fd0586300c30d8c2a925b158c5dc480585de158c40248c78ac630b242dc1271102237449490a312591d362e3824527361d32402cc2d08ee4f523add5ff1f251d2e3678245116222b499189211cba1d2c3a696eb116222b472e97151f3a4d5a3a6d3231242397436886cb06f61d3408b85b9224e4a1c463474da646136c36585171f2616542c990530f2e19a23a5c6cf048a22c445693231242397426d874b1eda045c28b8f930b2a164c2ff90e68e9722c445689211cba1cc626d95bf027657dc1ba97148e3b1b3c7de85bf075213f6adf8dd0848b09142cb43cfa50e088c2f6430daa1a559a122c047029a0d4413b857d048a0c345088c1d0a521b8c616430dac7e1b2c1868bb716c2283c0c982ef0ac604bc3718c250a620c1c8368c010ec21da470487cd0e56303c2a0844b03650c3618689f70a521b8c82e430d89aa157c0c9853f0fa2421c371912f0a5259c44f142b983260c32122c0470d960ac4ac28245184e310429284c91819091602386cb2b0a0ac40a68245185a307429284c9180509162b182b90d9656140ae857d09fa134c33e84d50a3230940c9882906aa0f3c1228540870319043194245884a243c3659585184a0ae41a88595031a0ac42be824506721dd441e93c50c8218cc317924d04d20e0425c922a848b1094487859504ba091493343cf96c21b2cac28c2505720574158814d0b2615f43ea87d30eea20ec93893c504ba1904b98863320a65a1c0ec83cf12d513f615c86cb2b0a50340a683512c7e15f427e8c2516c21a7c17781930a7e1f443ea87d3100a1dd441d85bb24e24f1412e86410c6113f615c86cb2b0a50341a8804705620534b1f857d0992130c0c98d8b0a7e1f443ea87bd0e5a13f42928cf518320e3427d44fd96ba2ffc09a8e7308a213ea15cc6cb2b0a0d4402382b104ee0ae2213c56303261354186d59322490ae682e8bb70a4a13245d942b18da21b2c2dc426180e21084481425f8326158c41442458c6a18cc34482d32aad011e36886cb008e16e20ecd055070614620c6c15d00de01c4070851906ce1a2caab412b81b65764095412996b604d45f24047831a0a441a8814d008e162c0d081291eb20a6c13b815d1e4a3d1c0f9816321aa06e47b4814f05721c5c8788260838b050c0c2418d86a20534023858b034204a40ae8f251ebe058c2ce82771eca07640c682451c2a03e48ab825f038a053c879871c84bf3d947b483131e9e092c541880d14dd09160b1817f1db603f4089913683b30acc1588f6906263d3a0c6c351029a011c2c581a10252057436886cb031a38540bf85b32c023b6c0d78f691d0e5a1c79c8330831b0d440a680470b160684094815d1e4a3d7c0c68f69062620647a7418d86a205342c581a12c0204a636886cb0b6606a40c68ea9008e04a40c686cb03b2061c0c481571a3506362ce80470b2a06a40c6816306a209dc0db80f702ba091473b90e10e2e1c7438c907121e2430439886ff03da0c3474f829105363a6c74781f322b6097c74b8eaf058a0d9a186c9af06d23a3c757829506263a6c74b824b231d0916023818d00e605740c084c30ea1063602381a9034e06320eccfb91c124d9a0c6c163029a052c8709071031a07640bf8def05320a8471281f31c310766003829905423bbc0f98ee2831b052c08a8065012e07640bf818c83b337bcb4382a11cb6392470c96971c7d063604b818b2cd65a1c1508e5b1e263b8cb4b8f0a8297052c0bd817f1c19052e764817d1bfd04ae86f8cec8253011c1a886d10d9609dc4908f032646051472d8129229a4bc2094d3230d963c0c49081451cba04a40bf8f652646397449086cb1e0604a40bf8e5b25dd04a672d86cf025204acb8a412d81de4c32095c13709b601c482983750256569444081a91d8104ae0c38163061a04b478e90a925c204aa096c0a1061e04ae0d48e771d5e3a6c3a58e968253061c72d8145026e136c7928e87037203c4b8a905306ea01c4094830d025622047bb412b826e058c3678f1d1ba23ae2094c4db0d9e3ddc44095a4808f16740a683510da21b2c13b84fd0d72011c72e8921264604ec0938111022e04640948d6b1e4a01942dc8d3f2092412c72d857d1eea3854743809b02d6))) (q (ReplayFast.packedGroup 6 0xbbc3528135183e3074485890f03260adcaa48245152a308c30b86a10d5620543b787cf05630ce42c582b10a810ade0c88135029a04bc507890f12160a841a886cf056e134c2e084270bce1a341bb95d9282a5aac82a92b6884f228c98842b7832204d40a8814d183a064c0178c1f2eea0adc40a84268b17109425fc25d23d5109e35290be856f1f3c29f82b18afe309a150c13501c206440a88c21152a39fc6134191805e049c0a886d10e4e04d40c881e9194a2aec73f8caa832300bc36881270e4e05440c8820d22421d843b682a0854b1a8430b86aa854304d487c4191832204d436881270e4e00bc0a690b702ba17a42f686871f2655d420a95c8848b1b3ca8693510b7e573a0f9c57f1af106460f486d1024e1c9c0a8802f029a064409a81931939064609a8151005e1b4409387270322432465541918da2049c39381510d4a00bc0a681e92ea6149464e8193032241bc3b8881715761884896954e83231b440938727005e054435283572a9d054609386d10e4e05420c6c12f14010546368835102a200bc849813506a21b440a8802f212d05460938b4b026a1c9c5db40e18da254ba06fcb8d0afe2e2a025c4990879011e2128632805f0d44358802f01be56ec0c6832a805f00bc0a8804b048a011c1ab82b1099e12f40f981f50322038407541f58b2a33a20f9c151009609140238357005e0ac426784bd0da21b2c0c897430d0e16cc075850d2a6d06461a880d9097d05d612086550c1105460258245008e0d5c01782b10992133c26185ef06a2136c72e892126464e6c9f48127054a4e6469f8d950b2a051498285bf1f7a1c74046903905360a5406d8881056e0d9c0fa8e391e6e20647db4047805e0ac40a6804726464124b814047805e0ac426480470d620d440ba8191083a162c0c681510b2d064636886cb0b66011c01786b1056213240ba804b048a05341a88595084e06340a84175928a25d429289b482a312f493380e18caa439a017c6cb005e133c36885b8805f00bc0ae815f0322248436586d1008e16cc289857d06a248f40258245029a16e489384c301c21b7435b968705420a7c9ba93e900721b8c0a884ef03e60d5c2d48173145620a44f5415182ea238c76a8ed71be63b3c76c8ecd03ca09440a846dd8da21b2c0ae815f032224842d9804b048a0534213815d02be0644490841c8d6f00bc0ae815f0322248436586d10b6615f40258245029a0d5c152879b0d46426441b876f0f9e07cc1ea85632b3e58b2152c04b048a057436880e1008e1b2c2dc84c3224e16cc2be8351247a053413b809102ba057c0c8800706ae248415286b7062a3a02152d40d02ea28ac4718ed50dba37cc20284511ab905d61ab81771bee0c546fa40e1808e1b4436585b90986449c0ae815f032224842d9850f0afa0d4491e804b048a05348258e5b0d6203841888319054a0d5c7b18ef71c5605d447142a590a2109a070c3bf0d9e1704346402f805e4c8c9cc9053056100be1a886d10d9616cc2dc848f0b2a133c070802f06ce146434583271cc6441415240e1829a123c36886cb0b72133c2d985950ea21d2c02580db01c21d3440285190d160c9c90090e6900b1b4436585b90986449c915802327d22012471c1f3032627ac7fd8a40900b04fc0f9880490ff05b46f8474d81c2036c24786d10d9616cc2ca874c8ea3162c3a882b1097a133c2648e63220a573415280db0ea20ac425e84c92b9a162c2678e63220a01bc3a682a48ea3162c1a886d10d9616e4893887f0a321a2c3a89191064d21fe9158233101e06023a8c3510b161b2c345905b064d1d2e1a8874b0a3614642ca85930d161d44193836701b6038416a90e68ea31d2c28d85950b260ac426791051cc601bc3a882a580de499c96e809d05491d2e36886cb0b720d440a6874b0b2a068426184c92456008c9f4905326461324915880f0466060497e86e3065521466f58cee8ea3036c3a6c2d321cd00be26784c9005d1d2e36886cb0b5e145c26484e524550ade1879051276107d67d18f611e5e3f0c15b81f4897f007401580db02860d9c97643cf879e179a213c57d03c2290c51f842713e91076a6c8cef025e2e520f9c19307a9012e371804a832304fc72e813a809705341a8804b11f623ac2b181f32ee223cc31c819083e722046c088fe83234c64471404b83e605741a880470b16165c0c886d10d9616e42c9804b0302042c07586d10d9616e4085815d029a09a420e96230c6a5a1c0ec82a51c12466220ec15d0d9e1a247c985c72705012e0f98351008e162c0c886d10d9616e4367804b1cba4c8cb8a87310b8e414a025c6cf008e1b4436585b906a2162c2cb819103e6164c025874b02fe05740a6880f10a200c427395c705fa4ddc28c85c707ca414c25f84b9083a1d44134874d0c6521463688351008e165c02581f30d9616e42c581910b26203c0bf815d029a050c68d8d5f2022008442886891f26171c3a683e5097e12e420e885b84d218ca428c593029a214443f82a504d2499a428c62f269612d40ec474d86a221fcaea82a521ca555a3a5c15d0b821d2cae3874d202217b2407c0330046050a3a6cd5f09ce571cb6e85188e9739749918137250e1cc20f9c32b009506469cd88e511ee06342948850825304a4185404b8da21b2cba1874b06a21b3cadd804b09b639744909323085a) (q (ReplayFast.packedGroup 6 0x334a15bc14d01be055c0c8824503d244943b0876d27ca1d8c3c1903504ee00bc31082b70d4e2b447fd964306ae44ec36d81bd03ca064c8f382af091625dc37b42b7848a18540a680df02ae06440f491250ed6207c3b0876d005e37e4945847703261b7466942b1a736136cb8a929d05ea104c8678660848b0ac40f48244856309140ab819101be00bc0a6977505624494a4487610ed61db440f8331056e3074610819328fa49c44b38c22866344943b5881f0ec21db44d742b782ae037c0c891250ed6207c3b0876d005e0534bba82ef0d7a41b436886cf24520ecc39391fd27360adc615891f03c6064c50a833106690ade31c947d12120adc60b429382ba060c149803109ce046c3879604856300bc0a69775048a055c0c880df0da21b3c15884db2f2a240c48281e314161c9c09b8139250e1cc428142b1a91244943b0876d0f9a0bbc60e8193056109160178427089630140178191123221f40ab80df048a30cc35082ef27aa185c54c444b884e00bc43e81570322037c0a691250ed6207c225819318ba25e41228cbb054a2b12225c44b02ae037c0c882ef084e00bc43e814d18ba25e423b93d5048a538465d444b82ae037c0c891250ec21db417796430ed21cac3e684270d7a00bc368856320da06cc63597950b52112c9328caa8b53055c06f8191224a1d843b69643005e1b44bca845121a1109e0ab819101be00bc0a68427186232e40c991250ec21db4b218cce884f055c06f86a5005e109c36186390b52301460991fd183e2a64a1994311a4516a621386390d86055c0c882ef01be00bc0a68277224a1d9c3b087690ed61d143b6872b103e51f42d48cbb0326565456681e1066a06cc10b83691aba096a2d4c15701be064489287610eda109c31c802f029a1b2c36e819318ba16a464146dd92ce49c22d4c64d2965109e0ab819105de1af406f802f029a109ca2193d50ac611da213c61d20da3f44213856318b9109e8fe95908323055c06f8691005e05341a886d12ef206444778be710fa1aec21384db0b5241b437686b705da421c393850326ae0c2c1c4805d041a1b745e591fd2f2a2f545f6947b17de0f74b338e588dbb185430d8bef1f7a2fb22d4c191005e0d4436e84270322055c06f802f06a21b44bca85a917d91b7636e8bed0c722f5421384db005e064443e835111de1b4436787270a060ee41d287310542171cb3381172cc51b7621384db06a200bc0c8887d11de1b4436787270a060ef42e087308d6f1a444cd4451875a485a213c02f06a2037c0ab8191029a5de45ef94332c1a2f9c35d86cb08a216a45f695f11c1e109c9889217053658522d4c3510b2f2a24a188bf288a31a4440086ed102a421c3de830b290a52e410683890bda2fb2213c639084e2fb20c8c1e9032205341a8802f2ef2055c06f9489176d0f561ba95fe83230d4406f81570d9e1b440f4819111ba23641ea8bbf0d424c9450c81e313ee173c12f43d58d9e1b441a881e911b2237426d87270a06017415bc5c70e61097e26d87272e2a3c741ba85028323237446c84db0a5e14ac393850313ee2ecc1c491fd2f2a0e845da8bbd1e3a51ec6f38bbe82af00bc1a8815716aa07a45a54157832200bc0a6951d0d4a037c34883510da209dc35e825f172e064c15b8b8d09aa055c1ea87230f7220940d98dfb09f602949f784511702130423a43d584ee1b441a8814d005e037c0c8825f056e055c5cb8b8d09aa064ca8e86910f9a499429f84250afa0f5440a872525fe06cc052844b08e62e021eac59707aa50ea2cbc6a527de4a2c5d243d587ba2e841528a7882af2e5c5c684d503261af40b1951d0d4a1a441c484fb0f721f0c3e087cd0e5a20ac932853f03661094225857d014a2e0423883d502ae068c76d93ef0a4a357420c8df282af139c0ab851687ab357c27381170a2d0ade017814d04be2e5c0c988c510fa0644a8e86d10d9e136c39381370a0604e415b83d5102a1cc4462887d250e3db45cf947d17410f563b787cf066a19f4985929c856f231443e833084bf05342d480df032607a415b825f16c214846fd908d2ab1097e0c882b703d222c445686d10d9e136c393850304be0cc61aa82f58272136cb8a873106ea1a243f18f1c84bf097c5b542b783d215fc5b54191805e06440f9d0eb13d90646017815183c607845b241318a4237ea070c35704bd037e070802f0322037c17a812383c643aa06fc351029a037c091802f0d4a03840c893ef024e05740c09367107d048e0d1812300660ada06fc0e1029a037c0a8813107a90546017819101c2037c17a8b6103d627a2098c02f0322038406f82f502a21a949ec813113c607cc50642f5971a04c44f640df81c200bc0a6819102a209dc19880df172e14845c540df85ea14845b08b9506ae037c12f42f596ca230c53c88c1174a064c1ab825f0afa161c2c2943b07ba2e8430b8823225a191440a81e5222a0bd2198c15d01c200bc0c88151029a0d442cb8b8d16ca2e5c0c990d706ae35e494590370afa205440f8641253a1dbc3e7878709ce4aac932913b03460aec21282d70661165e0c8814d0b2e16a60f48b628b2f05340a8819101c2165c0f48b6b0326508c6fe459797162d840f98b94856f3cec0d0943501ce073cadb81cd218e0f92150d5d9006e173c9ab4191824e1b4439382a1005e05340c8977502a2) (ReplayFast.packedGroup 6 0x8d2168c70f09ca50f211ac4e9006d08be028822b0b7e5b1a08ac05121b6035496e800f03f2045430096c6822b045402890db0197035406592dc822b014486d80d525ba003c0fc86032d8d003e82881f9001e3cd4aea8664801f01440fc806b001e220420a80cb11da4d1430084ad2b8d032e0fc8e430455003e02881f90456032c0078115013e02741178ecb1e4e06b473c422f80a2033c0ae90da822b04540fc8051095a01ac9a295d50c02571a08ac051095a07e403588eb0486036c11585e52b9d004623f84b0801f032c20a83e7046a003c97585ef0022052438f879d022a06bc75d82970de104562f7971e80233c5c787847b045e2dda007c147019607e4028801125ba045439f800f0456060c18988e52c41045688c83e720a2105411a801125ba17bc07f81b9028e032c028806b05a2436c0b18183062623cc08981490e3e1e7408a971f1f92400c80e84790d1d0b460818087054e1b2c844832b05973aac0d78f048023414420a823501fe06e4065805100d6035415682d305a20b1486d890511e6058c08a8011022640a48118fcb200a1204347401181fe06e403285a700223f24801902501320da423f90d31c0108d682883e7082a40840658f1502921c7c3ce968f204e0144035811583f2585c17e84ad04560eb440388292d09032e82880cb005600cc08e8235022a0b2c0bf8ff68597047417e81f900a2436c06a82cb25b908d602884ad03f201ac0b190db01aa496427e92dc822b032c08c8235082a0f9c0fc8051022a3dcc0d48ebb020602d41d6822a822b04440dc910d0e3e1e7407f811903f211ec31192eb1eb636fa065c06b03f25a6411a841520a20f9c02887d121b6058c47f809f01b64b742f780cb2042409c240890a8197032c049809f00a2436c0b191d7046a105407f81151fd9032e06d92dd0bde027404f805121b6058c11a841507ce032c484890b87a61e648388b7721c23dda484cebb03523dca08ac1b908f6004493d81151eed24164828fda8fa301440fc806b121108d602881f900d608d43e88089022e242606788fe8fa33cbc90c8f3285974c141154235859608d479b83131e6508d602884ad00d608d2165c051095a01ac16582358112045c18d80cf04690b2e1b482b3037603f420a905100a212b40fc806b1e823cfc23d80691e660b2c92c91d725ba0c3c2df80cf2b7e08d2165c05101aa0b2c86d80891e5a058c3e880990e5d24167ee80111fbd23fe9a2822a91d723ac47648f780a208aa479cf091e2e3c547878ef505660042476c051233923ae721841526a123961a882f9068d13f67de85bf09f9238e08e901091bb40446af85ea88d711ac92d48d983be126493c48c780ae08aa458c4cf0ccd22b635c86bd17f9228e31c927490fb173c136863090a305bc8e8483f86a209bc15348398d2e15b409a93d690531264aea936d09d647a240cc6cb293d201e9c292ea900b02849f147f794ca29841c88a5c841716f410b820a8fc71a7490347d19e86169c7a0475b8eb6418a3a8c5250a422c423a6cb2f168629ac57782171f351d2e2d1902e8e63085410b8aee8e57014c1e346ef8ada524236ed07321c11a9e01e80f702e201da33fc099055e44222d4ce6f23165a3a2a5c6e50af2130c3348471020a0f521e7c3cf2a1a4d1226cc26f2d09135e31d82db042a1c82225c54b028a151c28244278d1218221eac4711d7a11b2158c2b1192618f45a042b18c7618e459142458da2449a10ec4372499082e30985de8323515c34392b0829b0bf48cd40df84da173c105402f805e037c0a686b1043a109c0c8835107aa2fc436886cf0d960914654899503c20ac45244245997a064cb3887610eda09121eac1e904390cc6351857f21310ac626d82f50e4e0ac4281421d81be00bc365821d211230d210ec21d029a1b2c06f90891859087606f933506623094368821d2f2a06440f182f5142d087699a80df0662309426d86d10a06037c99a8c3b032230fc1988c25089618e460c91fd181618441a8827720ba064c0a684270712087436586630cc20a448248632843b30fc2de8641043a310410b86d90fd2177a10ecc3f0b7a0bbc49189270d761a5c3208c410d4615fc72a86d9106e20e43f4867f07aa1fdc2ef84d909ae17ec10e86ee8897037c99a8331184a1aec0c880df187e16f426d842704ee4174177802f029a5dd434b86d10dda5234a8343318d9642241984433832659c42d195970ec10cc627680df005e053413b905d03260cc4aac84330fa1109e35880df084d064606f93350322109e5b4802f29410f563b787cf066a19f44034331ab82310215bc7710ee61ef43e98dfb0b4655620c8c0df266a09dc0c8905d029a30b40c9802f186a31043269731249a09742129271211e4a4a0c8c191005e037c0a6933506a20adc0f48bf0856f44943b0876d048a064c0f48cbc848b590c0f48cd4832300bc06f93350da2049c09a81e90e4e32a20abc4252e05037e0a682b7048a055c0c880df066214ac1ea932685eb136c17a43d587ce0bbc30a8621153a2a5c0c986cb118e3ef4106829b15420c2433187610c821b62198c2b7048a06440ab80df005e0cc43108a988663428c61b42f58a065c541ea970e856f055c0c882ef01be00bc0a691250ec21f343b681e9056e428c9ea866f0d4211dc2b1819324e2150c12e842523fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2c256833f07760e9caa043018d721aec63184e30d721aec631833b0172170434d979f060215248f581df04e21d32180c0b90b82233c35c833b0da2313c62d80b90b821a6cbcf81df1632029c42f97b306922dec180813511ba001a19dc6b90d76318c27180b90b820cec46786b92f3e02e434d8c0d23d60cfc394888486771ae405c85c10d76318c467855681731ae435d8c63128a5e7c05c84dd067612b40e4c3a50772072219dc6b90d76318c05c951100361b0419d86b92f3e1aec631819b189e02e42b984dd18e225147308e951632029c398833f16f6263c10d94f710c2344a398c6b901721cc4606433b8d725e7c05c8c0d06761cc637388848d831ae435d8c63017215cc26e96d881731ae435d8c6309c61ae435d8c630172316c63889452f3e4a34b5c819b06963a542568aaf044e2dec6af8731026a34b2256c01b2d72066494684370aea48bc84184c7095a18a413886328697006cb5c819b251a10dc1a1898f0c66480426380ad1c2102e635c8c5b18e21aec63183bf108202e4271885881731ae462783930d76318cbcf86d10696152405c867584de54640ef434b8d721b44bcf86c10cee1afc1a58b7b04de04d458c86752665216635c8c5b189e0e4cbcf886f1d2a02e658c80a71a3202e402a88591a7521be35c8cdf181a1aec6318551084a21bc442c1e918d521be35c979f0d8219cc372928116322dec053821b1c9d210635c86bb18c6138c35c86bb18c621bc2b886b1108121be35c8c5b18e2313c1c986bb18c65e7c360867310de0d4419d8b1916f6155c053821b084a393a437c3bf0d72316c6388c4f0726337c39488f510830efc35c8c5b18e2313c1c98cdf2f3e31dcaa7884118ea171ca39970690cb0ef49b1850890c34d0402a850890bf02e49a080570bd9216609a8b7a909715d421b80e3246a15520e4c01b07865ae40cd81c890831afc33993590c1e4d6a40cc5f90d191ba60f48a1e8bf3006c8d545f78772140a1b7c5750da50bce1d29526847703e411d42f186860682130c6e5293501c6086918480df1a2c28c406d826637e2035c5710e5100962b992ba8037009400d922680c311ec1e640298a7210f2013c09b012e3c8a00dc01b00e201acad39606803700941948029127a21bc459801b0052085c499820d04c201bc036806b1c4217a47de868912720c9c30b86a12a61006e01288b3065224f4014886f0036009c40c89390c2e0a94350881510361fac3b187f9060a448433d82ed05e20bcc46f894100c24c4411285f70bf20dbc2fd45f78c8213621b7c029127201bc2fb898106aa555a030c02910de185c459884100e201bc036806b00c2006c01389330456082c7ca8e1b1efa3ca4020836f110a1ba438b968a903301c403785c70c15071635d9674830b18e42de898c804b20640128185273621620c2c06b00da061a012c06d00d60094093818509da212a012c6b5103213b40368025038a2182012d2c30afa01c40368f9309da0714038806f004a006c0a088651df63b9c9ee885f110b17dc2fa9410903301b40358e04900f4efc343928c84c3581c481806b099209823fbc577224d1d3634683452dd1153e2a7874d19ae187c639474d8c32184c637454f955a2b543088ad8859f18bc31a82cf2dd112b625b84c72f590bae33a83070cee19f4442415b8cc2198ca4e80d501d213448a2414f8b8a07e42f440818102053c085815b03af013c046415b8102053c08583e303ae056c731970683af02040c1414f8c0a1994084808d009e052e0ae8182822b542ca9540cb8d8e1982040d7070c0a020401788188103090447684ad0626020400f801d26ce05f4302800f01961b2408a82ab0cc22084271850d03ae09bc0d141158c0a1b24175866281970ca4120868b06264d9c0bf8605001e032c3df850b11e6242c82282eb069249342db8425092a153c73181b5022a1b940a7814b1a5e1d3416d9549125a33d4771474d9dba06bc745414b82961d34aa487f71d1a06bc77047f786d21fdc7c18403154d1fde2d183691f111d367cc8f8d1f0e2a820a7c9851a5e052e0a581e91a61052ebd28213042a2d9a08ac6e506524d9c0bf8115105224243a689152c5e2c9a08ac32926ce05fc0b180730fee2454b3781150296001c7798f19100e053c1299102922b1d44aee47f794c255dc5954115acde3acc3fb82530229242e9b380cb0c06181400782ab0cbe11d447f862e92133b140d78f1a920b169c81648ff892a5c72479c6830da523b6476830f242523b630186050c624d9c3678685095a0c4c00f817d0c0a23b48228349249a4fac28b48ed8d9e003c00c82aa895b1814046810b02121992117cfbd0789032e0298415011a0dd420a80532e6601ac06780d72bb20f9411f860302a9003e035805103f212b4007808d019e035496e80cb0c0608bc1ba965e91d70fb480f43e9a032408c1f4902a91cb245409a896c81970144007808d01aa4b7432680ca90533b040d78f168197014400780cb0119201e15a82c11fa51f4604a809b1d091cfe1a883468d1f14647c9868b02a9188e2bb850a89fb40c42844155aad6597a08ace9f035e3bca007c00f03f2045427e822f03f20144035824302aa08ac06d92872d8d13f600781f909fa105c7c996c689fb003c0fc841b1f7e199411792e489d73c74283439989e601241cc423589d6) (ReplayFast.packedGroup 6 0xc7e18f832306c648721bfc07107ba0dfca1c844e86ff01c41ee842706fe1a2c18d851c86ff109c11f80710a0a1804120837e8c1347a42b2c6c70cd10dfe1ee8881296e146c341816102aa0dfc075450580e20f74a24442780e20f74a1c860a86ff1334a38420180e2132444083dd0842106c4b8947110821cac8d280352d5e1394347831b12f1056e2bd815b0a0a140c1d2903a82b715ec26f886f20760ee428540cb8546231c1534081897a03aa038c071010219040ad82011d6215f4352970f065634ec1bf408180e21a94278808101961824b8740cb80e213c41bf80819cba4c8c67683c280e302042be815b00e21904758820080e3080421380810afa23b40ad8a110d4a1a7c94594171af220543b1807105da0be41878c5d207e3f040658be680e302042ea856502ba01c421345d58d0e143430340718a320f8c30180710d191596476837e884f02040ad860d084e3334100437f94225ebc30e862110b23192100c2010e79020632680808403188410040cb8baa0c12038c0cb11021b1c3318d0100e1080630d8ad681035edc040831b2d510206bdb820102ba146c040837f06264ec21bfc201253a1a0cbdb815d0a360204476815b03021eac093971906fe310c622967f186d0806bdb823f11da056c50886a511020cac3d08ffd1b5a3fe4245856525163f84afc881f063a1e1c8318f3102aa071c01c94bd1866080432f845f012a3aa2619c6c900723fcc04d865f22d611c232fcf3100ca197c2638fcd01220ad4718825701f238148744565988631146198565186d33b637294b086ff40041bf92e91f3123b6420815b0f42210468c47a1877e1a941958fe90f4218743108a21189231546768b7482b71a9444088ed1a5a1a7426d815b0c12195430296af18ae5c542ff8d2f2236394c17d891509d640ec02995c89a5f1a7422a81391245315e34e84db0c0a0cac62b46058c0a180428c81610636589488d4c5789b635ac0ea90cf06ce15cc22a94bf2e16057c09d4609910213c462b815d2e2a182411f808120760602304c15d09b62204697860903aa172c12f85732ae9315e27884db11020cac2fb8a3b0a320f8c3018c570d9215ec2b9964f0cc1315e34e970b127128ee11f84f109b622040af80372e161b242b9904f0cc117de30684271fad056e4768d2d09b61a7435288812e1e33a428b85150656057c1f183e10bee056c32a85ff01d624e4b8586c9147619a41748109044e315cbd74a3b821a042cada97ae8bef0c6c909415b87c6136c4408609130217dc075970b0d9233bc174857b02b517de06a8a3b0cca33bc2fb91e09a5b1a94696973b0c3a354a68cc15d1a3123b632688ec9aeb1b941b582d70cd135ae18f83250a264da269dc6550ca6220469d80eb02c207d428d8605247134ee37290071a63133c3344d2f884e555a696c6210c36149455e48ed8dca2204bdb82411a5a165447686609a5b5edc12086e5110216d433084cf097a03ac0b08d1983ce1922689c69f0aba15fc8404cef8d92198a676c56b2ab5337e72e83c3264533362be85132529320e34385110c1514264c6850898db16542cc8e5298bb2d3430d8b5698a7194c1ed860c988b2dec30d8baa9887333c30d8c6a986f316c30d8cb09867294430d8a26980b13746024c17874200da2c9c15f0d1d12e60ae88810e1e0f74343943b0c1616542c9824101d612e4043955c851b18f414642b98ac60ae251dc2c7059228ea4d5d121135644ea606c23f0c1515962b294dc980b1a746ba4be79b5e49ba5e1c6b9215d2efe08b832296ef0f74b8a4b5186a259ea585c56916e52bbe2728978827b046409e4ad18ade2c2a562c56d0ade310a555c1e918d12a862bb9640953315f47814a6b8ada15a46294a439bfa069c6fd4a3589161bda420c6e5108128ce13e81e51acd28ae2da8bc480db14a40364a198ada158c6284a0d842a447a4ffc38913d3049c95749b58c2e31b24d7c86f0a09266e2b1856f188926562b78569188d263e4c78995088a110475049959fca1134752498f9d4e3fc42248fe689fb48cc9b9401b803613f2402c01b10091a3e00d868e846b006c11a415580360552275c01b09d50b4600d82d084bf006c12f42a180360a824c6c01b1ba11c7600d871c879f006c1e7412b803604aa186c01b0619261600d898e9107006c441498180363db24bcc01b2b4920d600d88348c53006c3144977803643ea4bac01b1e2125b600d9698928b006c676494180365df249ec01b2a8924e600d95f69267006caa0492d80364a1a494c01b2859249600d96169247006cb1344b5803612d248cc01b2591245600d95d89217006ca9f490980364d12481c01b231123ce00d92be8f2f006c3cb48ed8036499a46fc01b2401237600d92029167006c8c94885803641a2075c01b01d512e600d84b8806f006c01b486f803640c2430c63b043620e242fc63b2f3521660f58a20908315e426185b88e63561451046c1902a51f21a4c61d0c1e2aaa180c193014e39ea05cc01b0d721aecbcf894518c602e434d85c106760c0426e857310ca1b04398843b06911cc600d819b0ae6170426e886523d609ccb2c80368d83006c35c86bb18c65e7c4a280b906760c042b984dd0aae10ec34d85c110ca0d26a9f868c8677006c2e084370c6a09cc19d82350776485a19dc01b086e170431a82732d72)) (q (ReplayFast.packedGroup 6 0x8262f2815483e300cc01185c482eb090c16282a2829f16fc1de85f681871e6c1e7407180e2030c44088830b824c446b482088187053c37280710d4a22040f885772cb20f8c48a84bb2a1a21bc2d781750cd2198419585090dce4c14aea80c282eb01c40a781f102ea0f02061c8810f2e0a6c06185e88b5f40ec80645098aee127c2d744bb829e1b9425d81f109e315dc2dc43e3803e0ef41f18a448977053c2618071094607c42bb81750eaa1ae425d83890bda497c1f144bb8d221eac25d9349162a297225dcaa30c2e312a1f1d6590d3622042f386870a110f06b2c857709b6248472e82f503eb599409d4175897a133c44085bf02ea03ac26d81f483e301c40a786e50782543441a83e30cd20ba4278822303e212ec83f892523d513c6988807087c7053c1e08071106a0f8c37283791102133c2788663242e472cadc862889e3053c26780710cba13c40f8968489e3053c25e888107821e5c038883507c60de42f690532b71030e06181d10c090f8e03883790dca16fc278865307c619a2329c07126a20dd47218653110256e43cb48358dca1a6c8c0857926220a6c39447ab8d22188430a8a6726922ada1e0c071029e485c988805f216221041e043e38b7e05d41f188810986133c1bc84f101d60f84adc468fa45215cc34785168f371a6c663460996aa0d5c5b2438ba5d60e2a2e2c88107a3242449685e68637193c9b642098d3622042e092172b8e0c3434683b52bbe451cb8e84990c61053e18d814f00e21a9410483d113221a1c2e287ab2565171644088830d36246a1e8c31b04120f44352879a87a30f4430b86090b8a14bc4e146098a42568a104c31b029e01c40ae86092eb608249984609863601c40a784511102220c34d815d262212ec1da83a30bca248c30483cf2a1a238c27388352aae1a3e0ea95748977485c03842098976039c074888111061a6c0ae83d92eb64b74a38943b0d1e139c2719557093e594c10494d491c74b7497595d525ca0354b188a9c8c130e8c1da88810d364c442f2892326da577a2e2cca70c2e2aea0acc15906ca0c9218dc31b00e2053c9a88fbd1102220c35286088637053c03894f3063513c62f391f50bd1053e27886a500e2053cb2c85c50656136c94e95ff2e251716038814f09e217144718a111c0a25c43d58a3a92e314bc298961a8f57045c09d805b14891716038814f2cb213c444085c5077a24544b8414f89e2554c0a794950f562a3453e861703d2319a53eca712d6e2a923d5c6210c2a1eac53e9497157d2a76a4982a6951b591c5484a4d922a4d5a2e2d6591102179c34385c509d518163448604948b22042f685e9077a24b251dce3102e23c02508c08f2cda17b2471c8e30c2e188451148e3937e18544e5414f829e13c447149b5874e179a471c6a500e20b0c692879b865604fc780879b0c2e5eba302c3230c0a0c820a7c071058601c4278815d1302179c1d383bb11022454038815d130217a434d95530eaa238c2be95ff282e1a3c1aa814f064d238e0ae95cd253a035c4719199030126062e1875a92e358140a790a691db0b14b764859898e12dc07547ab8c4218545664755ac524e32302c14f2c0513c603893511f7a017c2df869b11021814278965909b624e2304c5bf0d36220498295c705ca320cad4460591024d447de805f074e245434d85bf2b8e0b94bdb44f18d360f041bc96af09e20f8430285148c0f003c20f4245948a148451c407180e21824122875503c22162122c0710c0e1eac1a488411102091426486e505f21fdc2d89633110a021c0ae96ad030246946af473f84de0d5439f47a18ae21b4a304c0710c121e84307861d153a07844e547a18c1e01c430e8a9d0d720d2430384c90f560be4348824510821e8455b856f10021e0c6ba83551b26555a3d5c60700e20d2442084c90f561904304869f11da260430b8c3912e22fd24c0c0710c0e0d2442087ab0c821824476869f09922a2c54d897186ae1b6c41e87871ae923b634f86b90d22183c30e87a1151a2a7455b856f2f211eae038834904c2181e03887ab0c0e231c30b9514918f07a454d47ab8f56565242ccc390c2e2a6a3d5c60f0c3a07a454e47a18c1e187431c8ab68cbf15bc63e46098c12197a303c60715951d564e4861714991cf65758b2b1bca2ce2395c61519b1197e56b861719b11826307861d15b5181e30b8cca869337641a48dd9136a2aa2301c4dd0ae61d521f1c65307c6181a300c6870aa1113e326866084031a7426e868c80e3080403886a5089d14761d9851d084517de34e886f127114760278506889f2ddc26d832b296e113c32a87f718ad113e26d94b707ba14645bb85f70c0e28ec264844e8a0b12ec26680ea840301c418d820089730ebc058846e87b743445c4437fac62032a18dc88107ba057425c943b0e1e3e4c27384e30baa182c88d823f05a20214ae48d5f083d080603882010976194c1ed8c53089e181a100c50500e20f74100868b06361462100c07107ba14141bf82010a3a180430386030d4a0cac1909397219d180e120888102c2143c075860902125572300c5050a3a113c038451d80e21414120837f0d4a220426680eb02c20754bcb450586fe01c4352888107ba183430593690caa31b407584cd2b520f74440815f28e22602227c6030c021084a38907b0cc9109e1b1836501d5) (q (ReplayFast.packedGroup 6 0x1a3a38ec71d26a1312e19f8c4a8bef034c2fb481181fe2042622c37118890ade09a82b68e9715f43a54941820a250275dc98b0c764d7a476c8ed064d3ae62928e869cd7085471c4e3d8c722ae45ed8c81042e0bbc09a941927aa062c0c994e91cd5011e12e8046859b09bcbb78e791c7a007c011802514521a2416692a69453077c46c843c80db1a7c5148eb90a5204cc0369461042e2a1a75ccbd31cfe2ac2514c9fb2ce228a275ac65f26be428c501955b17c13ace1c98b949d5f0d0448c4e398ab238e46834b25ae422c92754c6392d353a3e4758135286129166588a51148a3a3a6a2c3930bc52996bc383cc94bf15bc571410f8996021c0874a2f94be29924ebc8eb0a52351451789d69d4f13242b893c09d4b18e4475863d167237945754ea18d3622f426e950f1bce053a74fc15f09ce55d274dc15f1a153a5e32093549d2b136c2754e8d8aee0bd4746431b8b8218d418d96849ae335c45b543a9877a0ea45264e8f826613e26c8c2fb1b2107d626d87272e1607d2746c9211cba136c0fac42d03e93a2e2e089229d0f04d427cd31709f21aa2742cb7d1d6a2dfa141c2831d1d35b66b68a728e730d4413787389d03450c0964e79aede016438d4e77839e03aa734ca610c7a2ac2731c6e51541292e2908a4a947f28fc62d8529144d2ad62928eb494bf18e431d8a5e84c319341304a6594ca18f455a4e618ade445a72cc56f1be511a64b593730c650b9e8a08180859b34540cf40b780ae02da153c0d505ce0b342e282a708d2199a728c56f0ac6321a727c2151be506161c981849c9b32a41c98c8e9c9721643324e49896a4192723c26f29b539162b78c969c831a4c8da4e3f977a07a45f64e3daede015438d41c3807e070a70fc6290c6135066a08e1e8aa7514cb2985529c7700dc21d89849c2b22f470a4e398cda37ca718c5bd0bf538be2b690fc9a7715b469d4b278ada158c5934e2b87121602712c6390d8913de32685c709ed2c7e31c863b163d3886a8886029c3f325431e8b429c371ae435d8cc8990b1cec6424e198c7218ec57f4e158bf20802707c83d25a138362be8641100d380e4b591cb0c5d3806b9d97392805253e63a8c770c1e31c21f9c6b92ac50fa61f490091c0240541f8900e87d30fcc1f448eb929e18e431d8b1a90bf217c624863d16250fce475901307e6402a700c3fd07d640826ffd76d0545253e595863d18f922862b685631941225e4a788a1112d37e631a95e30c5d28be31d8a2e9bef078c0f08c349beb29240f48a168dd31ba45054df38d2651a26f8c0330ae610ec7b74defaf1605526f5c4350c69376624b8632949714a45254dd1a46214626d7c511064520268e5880899bf4c8c8be8cde880336bc200840f0806102471e47559c8a4f3c71d875495df171ca048aef006d36fe2e393569b5f10046d7840507fa39326d7ce4108164052293d5b1165a149c4ef4d9380660f12296c52d139a14ac4e3452d8a6214b4567440d83064dd2200c40d1b260ffc2008e509b27392c203902a9b1715bca7644738af611ca6bccfaf02de3caa2f8c5f10be617d47f745f19f5217c47da4d758c6218cc05185f8881b4064809840d1c7d35ae02e83c48e5f03c439741ed81ee07b23aad3cf1c8d0fd63aa8e331fee0fd47f64d53ac060c8a0f3c15d03cd29364968a4c8feb1fd43554d3b8ac6328a69ac56f16352c562b78b149a5f15bc2b18b1c982315bc2b18c10971715b42b18b8a9a5b15b42b18c9e941f283c2978529183d349eb2181a722493466a87812707124a949ea4d05826e04e449645db8d56205440b87eb0bb533369b382aa8cf319e427d4ccba7c20edcbb582230035331e050809d055132d69b38e1c994f15f4a684c838afa16d2509c5690ada28da507ca0f0a42284a636c05b04512c160f18b0498cf296cbd2821515bd26061c4952c8c1318245d248b1a8ca3d322a7c5bf13010d2637288b082030d242a74011820200422acc66b0ab1065623e819497eb03fc5fa488781ee221a178c1cd05e13176261905e8ceb0d4433a49b58b8626d23e8c0970fa1315e26f8e6898a715b4a424c4b868654f239cc7390c61176e34985da988b11e468247218c761c82389c61d0e250afe2b782be98870ad46934941813a25022acc6bf0ab116260de85888b0315d42c04c3781fa44ca00ac1bd002906560de819492675cac4994c338aea5ca25fac47b23f51d9635e87648ea31d44aee4be78c76563249ed78312792dce3729280962b158c5bf4751abc21d442958b2895b745f4566c05d078d28fe2928531147d181697a8604957f158cbbb429d834e37f205bc29d016d194e2b7865294eb29e42908a74956f15b4a674ab38ada15bc5be4aa98312045c0c34aa3876217b254ec08508452a360cc8a7d0aaa1a2cb194a7d8332155a533d4eb18fa158464f465f8ada197a522ccb10a52294251dccb50a42334a122cd35048928462b6856f190125c62b6948e8cab15bc2b48ab28c1b195430649258ade305248dc5690ada3292471c56d0ad22aea41ac56d026a4c52301c60308a91eae26d959c8eab579c71783fb1fd5194e2b18c848c0f2d740f48b728c0b138c4bc45f786a2171654e82a28b731b948c0450981d60664a744175a5d605d225dc60727110f8e0578470878315b42b48b8c8537139cb32414f8752053a0f8c03503e1) (ReplayFast.packedGroup 6 0x2bc14f82990cce2ccc4c281970c51197ea638b008c0315f4403433dae0e0cf46df41c989ba072484143e38aea46a414e436f8aea10dc1b786830d02154492e93bf039e1944314885907c517163c491b88b5f0eac991450981620ebc9a944f9ae223a5c9a3429d886e077c33a8687069504c614e8130889713749df928d088f1904ae2443987222ad21edc26f0b8902ae036820d2eb101b6988806d015630546e380ab262201b45c18c95262201b40558c15262201c4896814d17ae0be440f8787102a1d8c1ed830b2af63a1459043db824e04d44908c7c85ff0bfc6b142cd884a097431a414d902a1d8c3b78d2681c3204c40f90350f0e419a055c0e100da4c441ed94ff087202ac03886b71b02049c26d89a7025e29440ae97152e1e1154957957506ea073cae4814d00a60a82055c0ab01c210e4988806d07b6111ca7d82cd00e201b4988912d102a1d8c3b78d271c7d111e31e909e887301b4988941d07b70384988869d0dce00bc1a982f90fee337a15cc02f0dcd0386988806d0cbe0384038843881c34c4403680ab01c23a94a0d8d1f00e244b440a881f0ec61dbc3c38d2703b22f846f28bec83b30be474240e18c7a02ac1ed80e103ce01c431e806d2622197c05581d919622d0c6618eb9026a180426a8c7117f2329c15c41d980e201b4988865f0d3e44b440a87630ede1eec3e78d2703b223ac3008be083b301c403693111d7204d49ea93f30cfa111c225860117d207645e6444b8e76217c0eccca70a7903860f3815d00e24c440368aeb173218045d58b5701c20d5c2be8823091e534432081d9249a573221ccd81196234d45d540f381e610e400c806a87b701c41ed443988725dbc344802314510f6e988806d116202ac988806d0cbe4d7c1ed8d810d6e2eaa1edd31100da197c31e83db0c0252bc75a8a4487b74c44036865f09f22baa055c071262201b405585af059a2ef41ed8c310a122d9c48f97152e1e112c38d8127026e04e499382a10a560f5c603471bae1e5c5426d92af08aa05341ba96e505425c0c1d995fe8b5f4c440368b070c7a01c4b4d8c3c87b74c440368b6701561a744908577024e0f6a284d31100da2d9c0558925142a04bc2848c310a5e503c31e8071160e4c9c1668bbc8a134c440368b67142a04bc055869d0aee0f6e1ed87a4815716bc988806d18422d9c09a8925123e50cc68687a52ede1c6c0798439004602ac3448a2911b2588c28447a5a62201b44928b070c7a01c435b45afa62201b449285af1779195601783528b5f2d9c6108135286659c4292876b180e207c27b8c39054a2a6a2c8c39309f501b603685910b5e1e94b91865516d51e962d789e90b2201c4a7c8d81171116be03685af0b220b3470c81e9163d16be2d7859113d2306a2d7c59113d201c489688150ec61dbca4090791a4e39fc549459193d201b42c88b890aee1a7403883db16491646038869f00da27a42c885af059a1e944eb8071129e137445e82f90aee1a7475e945f2e1625e44c047a596be5c8457f45af80e216446c089e900da44b440a876f0ec61a743d2894112d2259c45b8b4f162a0d5c26e8df1104616bc320887c92d301c44f4806d0b2236043d2912d102a1dbc3b18ebd12cf5dec6938a8692830d4c035894e8f4b30445af8bb52a02428a2c8c06d0b220be43fb8dbf1d1916464f4806d00e244b440a876f0ec615dc34e8af507b700bc394406d80da27a41ed806d292a27a40389311225a360440f863b0f0e25a489688150ede1d8c75994991a4e2f4c6f28bd480db27a4038806d156625c4b908d2f0c021644508460185f210e22c8d12d102a1dbc3b1856d1a4e2f4a036c9e900e24c44036896705f210e46a085912e421adc09a8b1a8b23346453944398e365dbc953927301e6250400f81cd033e1e9446c8591087218024b3c07112ce2e2435b81351901259e0388b891c7a259c55c8bdb19321c4a036c9e900e24c446c0912d0c76207c3c3806d12d30be44b48e85145e3a3c5714e85a4e6428407945d9826a0c2c2ec93f292d3303c5af813528622a4a036c071225a204c81a88150f761dbc3b18d8113d23acc0368ebb12d2349c9db8b7d1d0a15f4a68852516d925a63dd8763169e25a45e94ebba25a204c81a88150ede1d8c2ec8ebb1a4e4edc5be857d29a255e2036c07113d23acc0f3912d102a1d8c0368ebd83c2279a75dcb4f28022f4a759cc0f16be51145da4af58c76386457a8ae29cd7029c9a14b6b80e239aa4f4c9e90ade2daa49cc5c712712dae31c972300e2176c35b8389024e4abc31c80710bb60e4c6c08ac293d327a4038863916d615bc6c085db07124c8ca5d4e6b8bb627fc35b4b6b8c722acc6c08eb30bb527a64f4863900e25c8cb4d8b6a93d339ac038856f0c72176c1c48a6f13d21ada735c9710c7201c42ed83931529346630e8ae31d4e39aa645c25d2b852e1612e908a8bb71a442ed866d0cd64c1a57acd2715e92ce6645863d1671297e24d90bc93af44b440a87eb129e346422a4981929e3604a878a5f130215bc5c244f993ae3aec27c88ea9d4f18ec31c8ae29a6b04d435b4d2f8ada34d235bc6b70cd619dc9ea494fa25a360440a8d2f191a2c52395c6a5129e186c395433baee20cea6b1c5cf1ac537c626e8df0853700cc14d4deb8dca3a9a6c8c5cb1b21137e2e68dea85e7137c179468f89b6)))) (q (q (ReplayFast.packedGroup 6 0x38bc2ad861911ea0324038912d0d3e204c81a83bb0afa426481f855b0c3223d4064807101c6294419d891b2e420f0219dcfd1067652521ddcfd1292a156c30c88f5019210dc94688070d061a1c27486410da618d44258c3d0cb240fc238846d04e6016449940e381c6246c2ad861911ea032436f83c081c73f44a4a855b0c3223d40648071129238bc8968813206a03442e080e304da4a441dd82348dbf5dec471461987821e5c78f86df156e238c16d82130c32246c2de861327161c843f9876b2991186636f8ab71e3e238c10982db292a57c4535861910721d0c40a825b054a01d406486b50652284a41cc8e31e3e084c16d86c30e9e1d8ca6546df9e3e1b7c3cbc02f14a11b7e47186cb0dbe09dc1a982f90d9e3f442df96248dbf0f04361891b2e460324ac281e11425162e0b38e8089bb03644a244a3ace21d843e6876d24ca162c938438d83164dfa146cc3f051a07a4668428d871a0a3472285690ac633449568cc4851b30fc0f48cd1168a0a346598bad1572128c4308cd709ba18f44208c9689bb0bac60a883889471ae466e428d95b2337461f8b4505b607845298bad04261a5c35c828d129e325a22cc4dd17f10e361c6835513d20e3461f8bfb06ae33721c6c2b919660e3422c8e9c871b0ae46598ebf1c7619044d68cdd071a15f424f81d50dbe1e5c17c8837107e4a9c39280a5031639cc5d6438d99ba3afc1a886e5071a335c34d903d0b62133c32e9311292620fa1c6cebf057216c432e84a30992130c1c68639192d0bae34a82ea9d7f0ae46598e9d975a3afc5fd4e3b8dca38ec7608cb30d3a15dc9408bad17f6190476187611d393b0e81a876d20de062c0c98cc51f0a15f436f8cdc9d832eb475f89e917f53afeb3887610eda41bc0c5819329d2331271dc6e50cc611645fd8019187e337416b913b0f0631cc662876f0326590c5d64c738dca00bc3d0445986a21b9c65986950dca30fc22c82d700321bac36987a1192e156c6628e3b0d7654d45a8445986a21b9c3728667094613242618c971c7633741c6c6b9196631cc64b838d0ad61a5422c80a5107d38ee31c84d919ad066e0cd8e3a86130c24a4587690bc219e63e0867898a34bac101480998a204d45b844019012100275ec03d10ed3aee2a696aa824b1a1c34481249d6b0264905477f94e62bb236bc2c10916459c36b877e9d675bdc73c96f52a4a2bb273ccad52dea2d02724ce111c9241da0aac5c102a928d636294e51a0d1ce62e0826f0bda1ce40718e788efb1eec3b196ff0bb315b42ec47138efa5a12379c3570e26183c845972110464eb437980fd037a0aec51a4ea580e254ca693c76b0eea349a74dcb7b22422f4274bc5ad2c9d3a3e63b8c0b06ae2f3a70cc35104de481245cce3d287e386421e9217262203a406b8499063622e43324e8b8446088401b48ed8d1223b2727c4150a3538fe2b8854d222538f6246921726da386690b931100be1a6c05183771d15356607b807e931b045c8be898c83d731940f58c0692e325c4bd28b6704262c1a645cb2b29a62e3a59cc0711c712c7e58f8b388eab4dcc9158660897f10049158754856f0bbc0c98d59056e109425f8338972319ec6458b9098a70e4c6294d59826a064c6ac942124c9383610d920c9c0b1a5c9eb4dfd805e483c1554de79bce14bc2948aba9bcf270c29089c69b8f143c8354d938a1a41aa6b1c5c70c620a3c1134d2f902a204c3e7903509f134660c38e05137d343623c84411061117622e86d290ff4f1c0b9817710fd341613482a899bf007c6c94cb18ada270a656c0d52411329e4378506992b018c0348e2c977f10b409d8915177d3206769830a98fb32b44ef44879f52121c7d84c3d80e2208a1dac2db05190e8e1da83a3187a24221a3d2eb2c060d1a2e1c69b0d0e170c633c9151d3600da61ec15f145e04ac1214c39886e577a618c3b112f930561c4820d0bd9304655192b324be44d24c8c9911a0a4aca5fcc575086e3dba5edd2cd1c3d202e09a880b211a37ea5ebc25f05e92ef62e09516948f1a6c4568e1b05f2291a5dac5c1277d0e2e0fc838a970713742b985c1040237c4432891496d7179c2f4805f02a92c96638857f18bd2c865908baa874f0e9c1dd8914964304d46584b1b871239024c2c42513092bfe314866095eb2b743098cdc957304d46594a938ad22b3a543c135158129ce09a8b2c94a315a42b68b2884bf136c6f3825e930326044db821713a1292e0c98b9a948b064c8374a2f85fa598250ac42d18ad284659d81e313bd25160b08944885f0e445be43c3a3c60f0c283436f805e10bc1b749e985f249ca3adc5cd0eb5275e1a88e46934f158c4e2498184365602040c10d010125e6218842692e31744633496982ba4ec40eb818292cf042c23a494fa3fa15ec17a4941a6ee404232bd7310c6a195c1c149258d16055221ac435006d0e7e21a839f0b9a55b248fca4b2a9923ae42d898c916f3cf43188273006d216e01a941e8c0710dc30148578c76393a419c57f10ad202e0c98dfc8f4b202c70688328e370e242ef46758d2618ec10d90408b7310c4319442f886e15d48d484e3085e456494681cf0b7211c40578fd50c52216a2dcc65910b6216214fc02f0fc50a4626186e50c9a5c1c333801905221baa14cc02f0dd600642dc4197a632130c3728579086e0dbc841847100b2) (q (ReplayFast.packedGroup 6 0x20c70e817701523eb42d3887700863e9c0418e1d002a02a47d680cf1b12001401e803f1dce3dec0638fa9110e3cac287898c818f031c7498105010638747d7801504c603b42898f2b2ba206e4428410d80c630dc27440439f5e020c70e80c71d2605dc00a8fd70085042e23c8faa818f020c70e803b1f5e005413180a91f5a169c3fd87030f6e06a47a5810d1f4e042c21f8445018d042e13180a91f5a03b406981af09563b9c23c810a821b020c70e8faf0076098c3fd87030f6e02a47d685a7002a034c68681af02190b7e3cb8ee681073ebc00a826301523eb407680d302063a4c2d380831f4e11340d781a91dce3d2c3cb801704ff3eac29c84790b8a3daa0cac5131e55020e0418fa9021200540548d8906ea1054aff850d24661992041c1031d263ebc00a80a91f5a06547d38083087e11147d583771d761862041c0a91f5a3ebc00a8bf50f5e1e8c0818e93035e3b9c0698083035214e40e1c0171e9506560818e9301523eb4226930317e9041e05481090cca01a40548fad08f611340e18fa504c603b40ca90cf0b3a041c25541c382123e8404a826301523eb407682b303761c220cac0a91f5a1134131853903523d2c2a685a91f55041e3d891070eed031eb738faa8107034c0d78e6f0219010e0818e1d1f52098c076804100f21be40548fad0f261dda00ac01501523eb47d885a11f5d00567d880431f520054749809500d202a47d682631022020c0548fad08fa098c0638e1d02123e841578f9f020e1ec4883862b2d1e3eaa063c1bd01523eb423e826301da035c06387b10fb612ac21f8445089a3eac7d38d4f26d9031e01d82630dfa0b7a041cfb500d2098c0548fad010620bc3d887ad018e1f5c3228194818f098c8838dce810702540548fad04c6204200ac0431f523ec400a8fab020638740548fad1f62031c0418fa6818f34343d787a31cd9020e7d58373037a04147d0806901523eb423e826301da020c7cf8e0b0cfd020e02c8fab020a040c0548fad0106031c14b95df0451031e70e8e2703863dea041c37301523eb423e8263274500560548fad08fa098c07684b100d202a47d6847d04c61ec43d6910704fe495c00a40439f62020c0218fab018e3a4c13fc10504fd031e7d8808300863eac0638e1d021209fe7d082b5055e132c7da40c780863eac06380a91f5a11f413180ed04fe1be438187d70f6e376a13fc03b04c60b7a021c0a91f5a11f4131827f0f621ebc37e87a30e0a010c7d0810502123a4c70e803b05bf1fec7d7404384c602a47d68d8905660ad41578fa51f6a3e7c16f8e93088a010c7bd81fb05e23e9c02f83611c3a0f9432c42f19ed614e429d82f11e950f9606b80cf06ea105401b83e50bfe56fa1b0ce711cc90b7e7cf82d704c602a47d68d89020638747d995d11cfa36a43538d091ef63b9c14b836084ff098c0548fad01da12ac2228e93020a375c7d0408381523eb47d8847d01063a4c08181071c3a02a47d6826301da12d40e3c0630f621eb437e8015000601e2083c26301523eb407684b0810702a47d68fb108fa098c076809501063cac03281c7020d020e7d881bd012a02a47d6847d04c603b404181078fce03343d68539095610fc22281068107098c05480cf1b12018c70e810904fe105404185b110f63e04acc83d70a2241ac633427f8b6224c2131c0a91f5a3ebc096c4091f650436773810b8f2e3eaa083d0551f5502a6086810702163e847498e1d0e4202a4738812c8153042c70e80a91f5e04762078fb281531bec38286f90e8e042c70e81071d2600ec0868fa101da362408e80c7037a06ec0db81b91f623e947a58f2b247a36ac08f968d065a3e7c0548fab04fe11247bd86df1f4d04760838e930cb20b7c7da810b020e3a4c0868fa101da04741318743099d1e5e0d48f4b023238a23a1c6fd1c3a018c20f90490c563e7c33f8487035215347a544cf821a042cae8810d1f42041c749810b1c3a1c8408e82630dfa018c07689bf1552133c7cf867f090e13f60d493eb1e95133e16f862b1f69132e3158f9e84c7042c08682632ba2133c3a142638df21d1c16f8fb50216041c749810d1f42034c26595d10c563e7c157827b0352098cbd78f4b065a2aa40ce411d8df61c140858e1d020e3a4c0868fa11f5645c47d4811d082657447d3844924924e9c021827704f617447bd8c6d1f3d04767d591711f520b7c7da8d890f2e00cc08d811d09f91e5e0858e1d020e3a4c0868fa101a639c43cb81a91e8a3d2a3cbc10b0e873ebc68c8aa70a26168c7d847218216387425ac1771f5d0b7e7d782df1f4e04347d082b50216387403181071d2600ec04a80ed080a1fec37c84b51f62122c0de87e6896b042c0838e9305be3e9c70e803b080a1fec25a861983523d2a25ac6fb0e0a1be416f8fa7021a3e8415a810b1c3a018c0838e930076025407684b5186e1f9c7d281b91e56047c05484492d1a3eaa054c0a904f64b4c7cf44b581a603540678489090a3ea47d5936b0a9a12d483b42df821a3e8415a810b1c3a018c0838e93007602540768d890c323ea42448faf07f21fec37c8701186e1f9c3ae8fa5037a06dc0dc8fb11e963cac36f8f7b0502076c71382de8dbf047c06783191b8e25d232cc1af1dcd186682986412d4913a63d68fc68783351c36943bb80e25c8219dc0712759038e10693108193) (ReplayFast.packedGroup 6 0x3ee4749412d9e5602fc7d3816507ce01140418e1d008205c437c871521c204b20b8ce1d010601f47338170817f00140b283e7008a020c02e8419082638747d480bf02e63eaa05fce1d1f523ebc05f83771c7a0f1a0b9ce5b018e3a4a002cfad1f5e169c002413d91023eca002c2071f4e3ebc7d6816507ce020c0018005082a02247d48f2b08f606e400487ad0e6900263c9871526fa0f32002cfad01fe04f47d882071f4e01747d7816507ce020c70e80091d26098c73381870e06074c3db87971f5611e4002400981fe000c05a843f08c63eac23c84ab0f621ebc37e87a30ff60024215413d9f5a15f41038fa700ba05941f38045010603fc0e38f2b04ea04f428d8f4b082a05cc87042758afa393c0c34263808a04f430c41c79f5a3ebc2d0816507ce000c0448e1d105e06f407f80830f621ecc0e386fd0e66399c03f96ef03da3a4c16c8f7b21963e82103cfaf1f5a05941f380830006081c7d885a108fa098c79580891c3a5d2438187b7038620c2131c1bd01fe11f42d08083038612ac90a87b0840f0e240b28003040e3cac0449756840f3eb47d785a701fe05941f381c3040e3d2c08c81cf27d609fc0cf42079f5a070c0b28faf0b4e03fc1f382058106438438f87b70965075e36e87768387000c21f844d016a3a4a0b9ce1d010641c437f8e6700fe05c674995d102db432c70b4165808a1ad47d78d25000625a20a2c1d71c3904b69fb8f4a81eb399c68d8e92817f020c233845b1d26033c7d54045810601147d68faf017e03d4086812d028a061c50f4145808a3eb42d38fae825b02fc00181d6821b000c1fe840b1f4e387402e808c81eb3ebc0228fad025a3ebc0228fad01ea3ea427680830a263ec42d085330f8e3d5207acfaf008a3eb407a84db0796146207ac5a71f5e01147d683f1017e13b40418a1f0a6605e43e493871c39034e8708f2a817f0f9c7d780451f5a13b404180031f66220405f91fd0d6a02d474980f507ae40ec08687c90dfe399c70e84152a1e169c069410d8106362429985350b4201b46c98fb081eb3eb400191fd016a3a4c07a83e71f5e13b40418fa908f6169c29987c712c5034e7dc9055131e01c464740bf808a47f405f8faf1f5a13b400195ad0006496c74983e70106105470e8e670dfe1f242d38532817f3ebc7d680831f4e543c20d90551f5611042d38a2c808b000c05f80d31f4e04347d58371008a4784aeb8fb11f5213b40418faf07d61d22022c0d3021a3eac1f38fa706e213b4041922923be3a4c0228449072a1e2c3c887930e065a3c7338fa9082e3872086cfaf017e000c24684d101a613b4a87843d07064154019836d0a06477c7498fa907ce020c3a484fd1f61034e05f800309fe374c06983e71f660434824848d021e16647c281cb0a2d043e4408fa9000603ac31482ad1f6a17c424494e6821b034c20c8e1d017e000c6e98fa91f5e01747d58083019e4fa474940d3817e000c6e98fa91f5e0174041956f195a25dc7d593e91d26033c0468e1c817f034c7d489a908b602fa069c9a91f5e020c233845b1d263eac06980ed02f2412a069c45b1f563ebc21f84ed1e56034c1b980830e925a3c2d48fb10f3214e4248859b20e2073c083d0e11e9503b60678e1c81a70fdc7d940cf87f2031e1b984812746399a05fd70320a502a698088ea8107058c00184b51c3a020c795816522a23b9a041c4b51c3a000c7d7817301123b9a01fc13b00aa020a002c4450955000e067803f1d26040c70e800302c605c47738055177d000e01f8e93020638740828fa100063ec40548fad04c602fc7cf8005052e389c6ac82050e0502fe0318099055e2042002c03f1d26040c70e8063020a3e840018fb1037a02a47d685a508fa0014344868b01da03546c4820704ea1d341a08f4b1f4a025c1b496de807f06bc773803f01a6010e0d481c2807f00fc7a58043010706a474940438006001401f8f851e96069c773811b1a3500fe00280d3024202fa00ac1af05bd000e00280a91f5a00547d38003007e3874ba486f90e061e4c38a87b70eee3ea42898faf1e5643847a581210b4e34349f58faa807f000c00a8fa704c602a47d68109020600fc7d08e931f52025422685131f5e3cac2d38065037206bc6218ee71f6a013c02187070e321f1c87085331e9613b49fb404381523eb46c49237035209ec7a58f9f18960512001c003007e3ea42898faf02da3caa01fc0151f4e040c0838e92800700547d3800501523eb470e803f1f5211ec6848faf06321e547d280031d2500fe2898d78802b02a47d6801508f63ea4289832501523eb400a847b1f52144c7958faf1f66098c0218e1d1af23bfc38f85a70f9601c429b40159f5e005401f8043800a1a2c0678053008614641ba891480870c64002403f802a001470e803f06323caa01fc0a91f5a3bfc38f87b71f8d00567d280151c3a014c7d780151c3a04247d08369056606ec0018e93012a001413180a91f5a033c2d3803f02da3cac2898fa9122a01a41b68a64807f025439789131202043c42a40158376000c7498095000a098c076806300763ebc3fd86f90e2a1f9c15e81a925ae3d2c79583452479000e13180a91f5a03b408181051c3a3e841b481bb1f5e0054001810c802b169c0bb910f0ff500160548fad002a00146c4847f08f611e47da8fa91f5614349b040059f5e))) (q (ReplayFast.packedGroup 6 0x4475e8e1c80233ebc7d680031f62013c749809d11be3ed407680ff0b4e00447d480151f560dcc7d9926b220e1ec439a40118006027446f8fb503aa00547d5849b01d60ab41638fa100221ed462287df1f4e191c1ba841523e503b67d7800507ce0fc49ba808b1f51034e0278e92819f454c7d940779d061c7c3ce91f8802b00147738015009e3a4c051800300ee3ec424b854d039e03ac9f581a10062007c09080b324e6099c1a888df058e4d340654077809e3a4c21280cf1f5a01dc0268faf0b4211f405180051dce000c7dc843f08c63e9c02484f307fa034c25587b1220e1c643c7969502d20e547d48f2b06da125491e8915063d034e06780ff1f5901de70e80fb00ed033e0278e93084a117c0678fb11f72387407b8076819f1534b4340779f5e3eac0028ee71c3a00f404180771a1e3eb203bc57d1f5e00147738e1d007a020c001848d00ee033c26883e700f21be43c9871502d23cac0698dd31f52121c7d9810f07a606d40e885f10e1a3e9431582bc81a73ebc0028ee701063e9c27996951f52415422a81890b4628da067c0051dce117c063c1af1d2501de261859d1f5e00147738e1d007a020c06380770dfe1f2406792b91f4d033e002904908aa13242a285c1077d031e70e8005019e412422a80c6819f16747d780051dce00f40418fa7080a13cc4f240c7899215141df85e51c2d02fe1bb8e7520a9022e289818281130524795404f800a1962021c0051dce005e0e78015834e3d2a004d74922be3432002c009000a005499180171e56045c0048fa71f5e3e4470e84050085005600b8f2b00123e9c7d780050b3a020c37f87c926463e4470e84050a6e002400b8f2b000a00547d493230a26045c80885b500d9005e0048fa70106005c08c8f4b009e022470e804122ee05c2044c017011200140048fad01fe3e9c0e1804f02323d2c2ce82048113005c08d8033003e00ac01880151f523624577904c809f00247d38faf007f100c7d9401780123e9c7d78003002e0f9c2028144802f051c0048005002e3d2c01f8e1d009e4c8c0a1403f80e6061c01f4043810603d200bc0171f5e051c00a8fa900123e9c002859d0106000c2d880431c3a061c01d86ff0f9214cc276813e8087013cb5f4017813e051c03280151f5200247d380050006126c0e793eb0b6e005c0758fab12fa14e4156809b027e061c0dc804f011a105c7d6847901fe561a01dc0410ff50056002801500124c8a00ac0151d2600ec0e58f2a8077051c00180151d2643bc1e580091f4e00140418d890a36163c2ca802f002e16b47a581d71f59005600a80050012029462e40159f5e020c00180b51d2600547d5803b1e563e44076403b802a3eac2408003016a3a4c0048fa708923ebc1f5808323f2031c2d487991c3a14e4838915121c23d2c08c801702b2068a00ac003016a3a4c1e580151e5600ec24381a92e5a3d2a00acfaf00123e9c1f580831f22387473386f90f265a547d881d3002900ee7d780091f4e0fac002859d010647e43cc90710f92438429b8f4b00da04648084009800a00242b880431f52022401d8fab209211842d8408980863ea47d783f107f202fc7d64043801214040698d5e8077000c7d7848106e600ec70e80891e5643341e6403b800600242358e931f5e020c067400980123eb401d8fa91f5e414470e83f900123eb48288e1d1cb63a4c02e80831cce1be437f87150f92010c2768143022e04640838f2a80873ebc002859d010614ca004c03b1f523ebc041800308f60fc404587b10f5a1bf40218fab021a3a4c7338e1d01123cac0dc8008821b118c05a408b80763ea439a8fae80873ebc1f8818e807701747d780050b3a020c00180d30076387420a808b1abe05e42768f2b00863eb42d8810d0a661f14ad9858f0e2a005c08340438076387420a805d0006022c0bc80d31abe00140888e93025a34fc9568595008500ee002803b1f5a130c096c0d31abe13fc829805d000a365437293c9027a1c7201dc1111d2600ec0698faf000a1674041812d087e11147d5905510ee11f42c78fb0825b020c7d7840b1cce1c0c3db80ef000a1674255847d08f23ec427e8faa82233ebc0418e5b1f5a044470e80fb081604b43d886fd2dde01fc7bd90cb2ba1044602e8003082a0232069c0050b3a020c0018111022e04647958f4b037e034c74980b51cb63eb4085910d0e3e1edc09697991c3904b672d8fad000602d47d780050b3a03ec20580448217020c1f384151c3a3ecc07d80450f621bf403f816d2b69034e08c8618817f414470e4045887e118c08584aa800b04b40028003008a117c05a404582ca00140228e1d082e000c044851b008a38740028165082e3ecc749812d091a0f9c08781cf0c310116749804502323d2c0b283e70106399c37c8715022e034a022c073008a02fc8088e16817f001405f8fa702ca01148088fb307ce3a4c7bd85d7098201b4bc7412d825a071c74941cb822e346a096cfb31102000c0968089017e059420f8e1d1f4e3eac1b8800507ce020c73380ef08921be46ae93a90f1209dc2e885d71ef6016c1148f9f035209ec3ee8f4b1f423ed40e582c91041071e02a804522ca04b67d580bf1f4e05941f38fb31f5e04b402a804f00b63a4c70e8f7b1c2e175c9d3412d9e563eac096816507ce001420b8fa9219a5a3a0b9c43f0892) (q (ReplayFast.packedGroup 6 0xa342fa804500ae29fc0278e991bda3a8c8c7804321ba00dc37c803900b601f4959800702662b0202bc03f007a000c358933d00e20a342fa85f32ee20024988869b2ba2093c7168e3500860e8c32e8422809f00f4004803f00e2000c2e883e7009e388c8c787410ffa1892027c03f00e217441f3978e808707f46d7906a807f013401e800300120f9c7198043008a3aac01f8fc4809b002401e93112ee228bc34d8057125a0c348588225122a41ac19185110842469c20f4045807a4cf4988977103f60e8c90b40438086057401e80092ba24c44bb88a2f079e304496090cb0595010e01e977111060c8a01fd1cd1cc900f600483e7007a17bc1ee8c95007e027c050809d014622047558e331f8a3fd47f68f6701de5b4c2408799220e41c48768f33063a3f8c0e090c4807f1a6c01e85bf262207e4ae3890926a100f698892dd01b607e41d185e726224b7406d81f9216a4b9434496570b86057c02b805b01ca5754b188347033a21ca00bc13505d500269889771001100563a58905205d00260048051125a179c1e881fb006a35a434d89230635004601580310b25002634d92170bca571a002c0d9039e049401b40038006013c74980091f4e001421f925a800b013c749803d000a018c65a40058022005c7d680ff002a3eac24181bd01360014773803f22121c2c87881a71e96013400b80091f4e3eb407f80151f56004424181bd01360014773808306ea010c9c88f2a8087000c0278e9300123e9c02c80b304ee027408f9435247a00dc49e832d068607bc89e8f9e807f013c74980091f4e0274008857d00060ab401f8f2b008601340228fb5056a0aec7d08f211f3d013600b8fad1f5201341f88fae809b00547d58373220e005c0308fac808b1274075851119d1010e00b80111f5a169407f80151f561ec4830403f800a3b9c00880171f5a169407f80151f56120c25780bb0f61002601e8017009e3a4c0088fad0b4a00547d58083001232d201ec011002e3eb42d280ff002a3eac24180051dce0f9c01e8fa700920dc422084ab0f621e3cb448fae807b00f47d48017009e3a4c0088fad0b4a000c085925a807b0f9c00b804f1d2600447d685a501fe00547d5800306e600fc7d38061220e00f201fc0151f560dcc00880171f5a169407f8483088212ac3d8910700c100f63d88044802f00f400a8fab002e3e9c0088483037a026c0028ee71f5e03ec70e81a71e96010c29c804d286a00fa026c0151f56026c00b8fa70022120c0de803d01f638740028ee709e60dc404183e7082e1d247d440439f5e00547d58011002e3e9c04d8483037a00f407d8e1d06e216243ec87a302e610a201ec0bd002e00f470e80431c3a3e9c00880051dce020c7d781890b4613cc2028a1f0c462872021c0051dce005c7d380490022020c1f380790dfe1f247d785a3254100f601e8f2b00863e840268f9f057619747da404d807a3cac0218fa1000a3b9c0d797671d25010e00182b3055e0ad47d28f9f1f6a02848d6403d802e3e9c0028ee70022052401e8e1d009e3a4c9b380051dce044c00a8fab0906020c1f3841700ee3ea201ed0710dfe02f400b8fa70106033a00bc00501ea3b9a008c0151f5600147738fb11f5e004424084791f523eb400b80431c3a00f43fd86f90e2a144c04440439f6200547d5801109023ea423c8fad082e144c01fc0051dce060c9ba80c6802f3ebc002811d1c3a005c01f8fa6802f022c82540119f5e004408e8e1d01e2034a008c0b71f6a00447d281bb1f5e3ec400a8fab013600147738003002e387401e80f701da0af40218804802f02dc7da80111f4a3ec40028ee70006041c032804d057a005c40240659f6201a47d480650329041e07f80fd020d01367d880b71f6a127c0088fa5037600547d5809b000a3b9c00187110eba013c749809d009a069c0598f4b04ee073c07582c91f420da417141079f4219747d640ed80c6043205bc0d3016e3e9c7d78fb1020e044470e80ed021d0446205810e820f00447d282c103763ebc00a8fab0136001477381071c3a018c01e80f7021b42ec3fd4107816e3e9c0088fa505823ebc7d88005020e3ea4034810d021f396c7d6410d802a3eac04d800301fe169c7e787b7008b011492d4107882a144c20640b780223e9416081bb1f5e00547d5809b000a3b9c27980fb1c3a02dc0328f2b035e3a4c078810d002a3eac1b880051dce01241ca878b0f1210a429c81a7286a3d2a05bc0151f56026c7d780111f4a06ec16080fb1c3a001477380b7018e03c61f39366816f00547d5809b1f5e00447d281bb058203ec70e80051dce13cc1c48fb1020e03fc07880fd1f5a3a4c7d08fb3016e1e2c3c982471f52105c82c85ab1ef617b428597a6816f00547d58371000a3b9c279804907320e542eb843f016e3dea083c0151f56026c0dd82c101f638741b880051dce13cc02491090f1e05cc1ca40fb80c6101407b90bb007500467d78fb1002a3eac0028ee700060754008849111e63e7c07d8fa7009213cc1b881071c3a018c20280f700761be437d86fd0f121e341ca84491d26027446f8fb51d6a4fb40db81b90a723d2c79584270349041e0028ee71f62041c7da8f39018d041e7d881d50006004424888f3020d043621f8fb8820f00541c040fb800a3b9c00880f59cb6031a008cfaf000a3b9c0418fad0b4e) (ReplayFast.packedGroup 6 0x49408a8a7900e22ba45cf863b174a44b440a874f2e0e09741438b64824b4d44074c38915d22e9435c86910b8203a45c09311041a039a074c389174a1a7c35283ad076e4fbc61c881d2c95039e13c82cd057d035e2e095e5070a10f407480d701ce2f6a090c08b0e71047eb11949c81234dd4048966d12cd046e090811b09ee01d208dc07117de1a8435588150fd604940228b5500ea04b4106811b108a047c5f6411b97aa4c4408d412d80e21aac40a8763024a0114a008b54824b2d543588bf1024a04b42cb8bec825b01d43588bf100e22d54a798aa317de08343508c80824b2d5403a88ef024a2fb44c8818c824b1ac45f88071024e2d5403a823d01562f5203ac6b117e201d4b068bcb024a2fbc30a80c9025a0112092c0750d622fc4b06813d008a04949a883890f022d5209ec20d26220492096ce8716a901d609280e3024a4c4403a8b550d622fc45e58a890c4204b409e8bef0d421aa440a8763060a0bb4092822104461a6c477815480eb2d543588bf117962a24096813d17de2bdc03a82db177501d631086a10d522bdc40d874504b2096c11880751776280431086a10d5220543b1953905da592209ec6b117e22f2c5448621025a1abc40a876316aa04942df9311041a0c1417682010279050e2bd8cca827b35dc324412d82422f2c2988a01024a4c4410684db0d3623bc038815d2e2a153c9ab906b2b8e2d5417683a9060a3a543b583e1103e35ec5f7412591de04943588bf1025a280409e960d02b61a742bd802100620bec17a815d2e2a5c3c302823f14be0c9a09ecbed0d622fc45e5861b0d5e20540a18bed027a2d520a1cb55024a049c09a93cd008904f608f93d2825b07845dd412597962fb45aa8a8917aa18e41c78bf30c3e085c2f187ef0d721a4c73087fe82431ac45f8411f842e2a2208dc5c917d904466e683ef1b8903d61958d5281db085c4e640778762485a032c6b113e601944f7808103e501963528065023627d2032c9f50d4a278c07a807713c201949d6811113d615fc07689ec82231a944f1807702224eb4320857d100e3aa44f3411d8af24a0208dc9f302360196307806513e1046e4f9912d102640d434f89d10c76278c35c8d07023627849db80ed0b3e27b207ac9f313c601dc08e89e70c7218dc4f880f5223d04761a8884f053a30f419d89eb0c8215fc93c89ed0d021baa08dc071225a205435c89d129da046c4f380ad0ac627aa08dcd8b13a104464f989e300ee208a087cd270d890436b0e85e88217527433041078d464e4a040c841010103ee2b780f18c7a1bb205dc193094502062e080bb01e2170407d962301765dc408394e90332020471f4107aee21b9408680d701ce12f457f40fb8176170437296a301f6041c085810da87e10f2085c5c12ee21a6c03594e903320cfc70f41078dca34c207dc0bb0b8203c60ef95de81cb45fcb5140bb8b82179c2e085e901e21b942e080e50b1e2a8427180ba81cb1b942e097a101ca03c4701869b06364b3c83e86690dce16b41bc851481e3170498891c10bce37ac967831a81db03b407840f5841a01b2078c6e506ae198c16b836b0f0a205c077c071225903b61ab864118790396b10932a815b02b405e86e50aea46a427184ac815b039402c8575017a1b948d486cb086e02b4546847104e22162072c0bd0dca15d48d486cb0d8e02b4139823506965ae4499834506f6589201cc039153d02f605e80ac807f260401f40db822a07a44b840ad8aea10dc97a8b330e6e18d4319819b03321a1c328862910b215440568e48819f15b474340bd886e15d405e86d3067e456205ec5750d0629f42a880bd019e3842069c32f1afd02f634185750aa229f405e80cf896e131c48188050cc502f605e857522de0f5205ec57506a202f49e493210539031e0ad8a14817b1b941f140bb8ae2154494688ce816f039c06b80dd1109022e2e081df0442088cbb9843b006d02261068b3881071a749918e5d09b647f41d289391d1901de1aa835713d22782032c64d2e065c1c03281fb00ee4d4402f822500f30a3c332845b117101deb8380650d4a0cac4dc864d13c627bc1138d630c3a0a546778db10e5252d2032c6a5065626e44fa869f2e0e097432689e3109a3ef44f7861d0d563ffc7c588151026207c4c0876f206a1e1c31b826913c20d5c95593b72276570c17b8fe3036e122c16e82b506ce49ec0e88f3280c31a843fa85fa80af15e4a25404580861b8484480439952307c0228bdf00861904655804f86ae30f2026c6a10de5010e6548c1f195601145ef807100863294b428b851719010e038804517be0d5c19d81bd187a44b440f878706d6256c021848b12be0ad407e86f7102a1d8c9d78b8c808b010c594807112c2032413789e919560d548968d81187a207c320878709b218cc1b58ca505ae18e441f8c7b015e25e2021cc1f0d6232a40388cab225a010c5ef8045171a206c3a28ca900e20be461e835515760b6caf981e10462555c51b4045808a18ec652863d18f632a40388043019219049518bb5084a3274655869f225a205440f87cf0f0e563c5c6836b0dae150429e81a70cfa4f52022cca900e203246c08caa80872aec16d8b8d042626ac655403f93ba27bc10989c8807b15e4036403983d22b3a001c03d267a4c4400486b10d360f9c51780032ee2013401f807103e2))))) (q (q (q (ReplayFast.packedGroup 6 0x7d4103815f0062139c38782fd044a1ac407a422582be0bf49138320843337dc6fa41f5840e00cc3cd8d6b2d96057c34e96a10af607d4913820989ce0bf49098a2e840f00cc01580312076082483f8cdf040e007c0158031040908263cd8031003e08ac0af96a12aca104c2738517005600c400f82d1006640ec08c9311234a082417e962b02be5a8424d84e710825ae485e420984863efc1628664840f00cc00f822f0535081634d83a70411071e0e380cc831b4c3c98840038d360f740c6933d0b7e557c008819d00062424187831701b2589488d851a840316f4309885683fb0f1402c82aa83e715ac10b863907260c220f8c4e311fe584a063c0c72d9507be361939e83d7449408d41d783ae274c0f489da83af078458241d18d8a39040e5c76b0fc9071e890811a818f00c4015815b19bd02d604e8d1b018e02d20d8c6b1015702ac5018081036102ae5048a07038e44b440a86b910a601943be89fd0156020c0d8c1b1023502ae05589fa838f183c30d8a0509ee015a0dfc671036f01c435541b183d227da0a7c2170616160c33c876880af06dc02b8a0a823f10cc4054057837e053c51280b900ca015c4ea811f0c76288c2de80890c2632240d884d680af06fc0a78a250dc21a6451380b9038e27e431b92811446156c2de8057143618e46f986130111015e1a880570dd1071e03283571356448484a82d70ec2097481a9707144644a4968414f838e053c0dfc1bf00c9071e30e8088829f289c03295332b7a27544fc835113d2053c37441c38d2e192c3b286c505ae08343ba9639054507062ae857f2ac106fe10b8088836f04cc04086e881131ac4026c9cd009a1b0c0db89c90112272c7038389037e32c402641bf809a543c4d34089939e273403889cd009a1b0c03281b713924e7c106806d009a273404489c30b8e112c4d34089809a13b42b5855f0192270495689c4809b1ac44e681b7139201344e08639011201b20ddc7270d921aca026c6b1139a01c4032804d0d9206ec0df89bb0e4e049c85189ce837f06ec02686c92a5e06dc4e486b1139a0be402686cb00ca01c4b9089b70656212414e8e471e0906ee02686cb0d8e1ac44e6807100ca270c06786eb1bcd013635889cd036e272403280712e4226dc02689bb06a21f8c4e18935027e033c67d811d1bcd013635889cd137a06dc4e4806500e25c844db804d138e379414f89c2809b06dc4e4806500e25c844db884710860a444e5804d139d06de04086b1036e06ec2968077030506ee4e79311139a4a2c40a8065041a2b4c4dd8763036e271c424856927e20c2c09392b5138218f404589b6836f27344e189c71bca01920d6d4c3035906d609c81371be2245470a411f8c9a047a090d7710241059e0b391d48023007c00841ad8c7638320d4c5c70eb506962b58590833f5e2c70f403b880a00ea0cec5cb1819066e2af9654828722240a141858d2606120ccc4e51ba10656991868e831f0f9c293418d89761efa0c3c6c917ad060e358815882e75e14393417186ae2e42045c2f901161d620b6c691146905665568159154e2abc0b68aad00e229c45568aaf225a20545488159154e02e40a68a8506a20204099877d0dce2a920b6ca5d010204cc7528a7082b307a4548410798ee302c083828c82ab31dc6358de518b505166f28bc68267301c0b8816d18aa05145898155179a31c4099843f015a05cc62f815918de01c40779411102a1d8c3dd87cf244a2dd47ec848506164fcc10c839682670514638817102da35bc05c885f100220540778c6f02661b840f58730826731c40b8816d1ade051405c885f100220540778c6f0dda421c9e18a2116ea0514589816d18aa04ccabe830a82e715f40aa8bcd015a2c942da8c6482e305b42b68c5482db301c0b6815918dd05b6603946300e205b449b808282db31c489688170d22051458980b901f631220b4c651054d0516603816902aa2f3417c8c6f0e7e05120b4c155179a0be41a886990dc207a463280570f4203cc13792a728de05969bb819e82ab2dd40aa8c0702b30784ab28a2082ab31c463780712b7a428c106812700da4f347ec414f85f201c434f86ab103e1e1c1aa836306ca208c1b5864105ae1b9448c8666828b01c4638833b0afa301c0f48c6506a231c441186410d3e1aac40f878706d60b5c2da834907b504f60648eb90089049621389e8819b1ac45d18071019a2e8409286b11746171c32693bf172e5c1c12e812d0c6e046c5d28609225a20540c9876f066d049609680cd1742193443e88c5024a04f45cf814f26a104f60668ba10c9203345d08b810c721a4c0968125174a18dc08d86bd2e0e09742e38b6504020bb4ae1877529f21b12092cb81019a2e84064804501fa2e7c1c986390d2a04b40668ba10c6e046c35e9703084a5c1c12e8b65174a18243ff86c510561ea43ba87c108ae0cdcae1867d035a13ea07ec8b92e05033606681250c2e29e2066c5ef0d622e8c5d7881f0f0e204c81a88150ede2e945b2812d027a30f4852836b0c82190c32282d701fa051413780cc828b04b443e968506fd033608d81bd1182230c12e83370326033209ec12d06aa27a4304411f8b8e1b84227811f0cc504b607481258d622e8a074cba50d7204945d086a115d203a45cf860f0c76381c6838389019253e4a8e80ad0b0103a60749216824b) (q (ReplayFast.packedGroup 6 0xa24320806084b3061c0f5881b0ff21f3c3b7876301260c1c09393e104fe1a1c270886f116e09cc17f8641046201c46c882890d4238c412c427f83d61d8c183812723c509c60f48988848f1a2c1768307024e315c2c6890a844b015c0f5c76f0352061c049827104fe07ac4a3824711ce0a7411289650b8235a445d808100e224bc0f4813c844b061c0f5827100e209fc40f878712b222ec3e78763030e025c04d8225041a0c149cf867d04131b0c2a141eb84e209fc3e78725012e02540f581951ce608220f5c0970e4a02540f5422583520764112419581260a740ca82878ede06a404b8099050d09fe13d9311041a0a6c13f82858136025c3e79265041a1dbc3a781a9012a026414282db10d221c443c93e5015a08a214dc74f0352025404c8899050a0b6c43a427b8e9e06a404a827b053622649a18874853709ec3a781a9012a026413f8e37268621a213fc195111909ee3e7876f0352025c04d809912ca2534932897b015a269495588f084e3061c348827104f615ac13f829b26220a7e44f863d10021ae44d2429b812e1d3c3928095041a09d4739888c84ff10fc13f829780da061a13fc43f04fe1dbc0d48093012e0264464808b050f22ac95588d684ff065413dc43f0ede1d3c04989652622083413a889911764f9404588e684eb025404c97a284e31e9c11f8973030e01c475442678ac2150a131c187286e0b0c4a1852512e509660d48097013602644d295c311e202b44bd92652a2e2592123d3e5117508fe04d80950c7242aa0cac725012e0652117c8c927ca23c2112c7cf0ede025c04d8209045e4f94112422f8f9e1dbc47393e5041108a644787cf0ec61d3c04b809b012a0264106828b060a1b0c31e867d11c2150caf2843711d1089693288e88413025c04d8208828723840a188e6841322ec93288be8353061c04b8099041222bc03882252832236c0568911035224342bd8229112224aca9980ef123a205404083b70b821d8c48b944d1a5d08a610488af0132025c112941911b602b448881a900ae2432112c20d115e4c4448e821710d908260c38209122e020448e8071120e18e42b78d8112550826483856f030e08244488057121a1484a3b88ae8413061c036820d120e1a4404c82790d7224aa0d4c097013606a2101c563117d07ae73988b4836b1a4c71241b384de4a9c939854906aa4cb43194187830e1b848448187924e061c0f48992830f061c4b7869d036625fc4d986b901022684349809900d6234c0da88a506a6086c056827912a506d6469818712de1a740d9897f0ae202044d0809701322dcc0cb88f912a615bc4514187836625fc4d986b90102268404b809511a625440c3863b114906ce3728097012a14e42b181eb0faa1cb40d98127040606d44b742038aee13c4311900d1cb641242d985b70fa107ae2b18097013649942a08a9912dd041604980eb012e026472f8f530206041418a8313100506ee0ea8fd4836b39cc46941a9a4ca1f543968195812a39ca0c3c097012a39cc4a887230eda4f9447c80ad12a618e409089a082e701b4106866d193218e472c415f8ba2089a0adc0710c765c840af821502b6176c1c48071041a056c03689a914ea550c35d86bd14ee02b4536415f80e25c8431d8e3902b715a40664139a08a080a095c69d1a4a36b2083c1eb019902d6025822a81532aac60540a394962d62050c20d1c8102368a482aa809700d42e7826d0095017e02e805983ea04ea02bc02b05f60bf402b805900be028c01b837d2e2a04ea02fc02b0d120bec17e805700b2136c31a80a1006e017c1ba97130275017e01582fd0d12015c26d869d00be179c054405f825600ac34486350142016417d82fd006e55b434e81872b0a015c17c81b52e1e0e1c1ef83e1264618bc320805f005e01b483b8e97016a0aac16b808d08023a3c083412b80560bf402b80590275017e02d8635014200dc0ad842c80b7028c21a405980ae1a7402e805b00aa01642bd8dfd08e9016602b805d0412015c02d806d0272397410c405788aa015c015812b0d12136c2c69055255e0eccb818e0280af04ac02b805f255d015e095805700b24aba025c631009618d202bc4db02561634015806d02e624840178d0505564abcb8a801d09b60ecc02980570a2a14640b0831111660fd2095c02b05f60bf4017812b198e00dc0af837502e65c5462b8921045d05ce26d95e90375057e01582fb005e04ac6638ca6825700ac344978b00560bec17e812b075208aa095c02b05f6329a015c02b26ae17342e085cf1b7e00bc95784550256057c0b09435254e509c663803700b20aac0ba90d502e658aa095c02b09b64abc9ab85c1005e1a740d4820707664c8440c402ba6ae173c2e6802b0b8200bc26d869d0152331c81d881900ba5c2c72e95270d924224117405780ae078c634402b82be4d5c26d81f50b8236fc34e802b032a23b2015c15f006600ac01884db0256081c275870f0d6203d2095c22502560826bc292288257007c018802b0066089474a932326ee057c17e84db0d3a03d41958209025628bc190942b23d208a4117c06d043108a60ea802b1c950896019801f09b607d41e1420782be081c27381f50e1e089434c818101e908960af81f5040e574c015801f09ce00cc0af870f0062489c6334207882a5a8207ac15f05fa00c407a979683eb) (ReplayFast.packedGroup 6 0x305cacc41b180e21abc0db86a1225a1a94aa7891f1476057400183dd0e1e0674a1d806f0d06138c2ea911b01b20b4404294712b92107c2608ada8323064457941a98d3a0656835959b2122141a0c8cbcf02662f447528b4c804b421c40b802482db05b43358677220100360069210830f00348cb416b95c23a6cade8af282872bf40f48b108233075c0ad88b0820b090430640ef819a479408d40ed8726085c31c81f30cf619f42f09441034903a63f0838f085d030631d8c888167089c03640ab8b82485c6b4936c814f029c3588cc8814f2e740538b3701560eec66140ab814e2cdc0598c63242e01dc1c483ad1946586405540a7814e330c02b8ca31bca030206ac1351bca0c2c23b8ed2814f029c02b8ca2816702cc56486b1199218843578815103e1d8c3c380d519862e7410b9121191a2fac59b82f904de4a9c6178d1502ca3a1206acc2f010207a465f40b395921ac466485250c4214ac6518cbf12424c8c5ce8127071202cc9dd8057166d03060408cbe8167020466140ab89da34ec00b40a78d6213b46518b9d026a34ec664967f00e211dc35b86ab0d7e1df440a409b80e213ba04bc08d11ed024e5438a7e80c3124473b404d8712066a015ca17012e02ac01580932b5628c452086bb00ca1a5c02697072e06193431b825d20aa277c31e86c50ea6390c5278be71399013604b80ab012628c4431828d009a18e431e8a4f13be022c39c404d8056024c5188a4100ca1a5c0e287ed00ca01340308a4f0133184c4ce40978056024cad58a3100ca025c527863901da1d9204bc02b1482064c0718065280e295a049c06114ae024c0d8802b148201941ab8193280e353463e8219057213ba049c093147a15ec34e802b1482158c35d8065012e277c03087ab149d025e5b98218812700ac52086bb00ca024c52788610efa277c3c18351012b09bc17c946f1d0a4ddc70c4093812613b42e08d6901023492049c065026a00ac5208dfb0f860be43c3876b06160834742809313bd00ae0158a568127084c4e6402b80c200ac05580ad14621ae40328697149e18e404989df0ade1bb43de8c5300ae28f2049ca4f005602ac0568a310d72019410d80930616019410d86390d2e13bc07d85731345024e0568a3100ca1a5c84380fa80572734032835705de35244ef802b1462065c10c402b805618e4527806181020862015c06506ae0bbc6a489df00c215ac015869d1479018635c80650d2e043a015c56718e62922013c6b90769006e5c380a715d90036013801b030e003440a81b70d420a2433880710d5e03bc131931112ae083413a824911ad009e00d8187001a20540d481b70cda03bc0388095134a135c445401b830e003440a80ef1152061c0068815036e1a8414480710d5e03bc02b89730a4214944cc82611285003600d800d030e01841068027012603bc17c802b12e5024e030820d004e006c006876f030e03bc04993e511f9024e02b88ba80c300343b1818701de06dca6f88d6804f026c04b87cf24ca006c0068187052e0654077898280371d3c00d8061004e09d413d829b050a4c42030c20d00361e9c0c3869100c24c4413d823f0ad60a7a030c20d113222ec10d931112c9009e0068763030e2234012c1bf0609006e006876f030e024c04b809900c200940ad80b3004e06dc337867100362e0c19c88e8804f00340c3802705121a840db4027801a01840c3802502b602cc7de802726a102ce13881a880c31b9c1a9806101660cf414440b38102061c35086ab0c2a1fdc0994061830e0be4a3e8dbf051100960d481e9113900361128025001a1d3c0c38095013222340308081119218ec038828b11ae08346c0806d015a080a030c1a9030e07a4074405583d20332012c287001b1dbc3a7809501324f940068025111e38dc117822926210096012800d03d61dbc030820d00aa0644117405583d6003401280610ede4f9402a4061887e1dbc9f2818709da1f3c3b187eb012e026c1858305024e19ec33e8671028601c411785df20860e2436185810a8623a2012c00d0ede4f940f588e1004a015c4474055842e21aa012c76f0e9e025404c8e3704ea038c117400d83d61f3c3b1874f012e026c04a8099044a003402a8061041a0c2c18281270cfa00940598275051608244a540b3812e026c44a826711350186006829680ab0034112818703d601b4013c1ff2a2d003611281eb001a009c1db8226804f07ac3b181a9001a08341858127060a19f4112874f012a0264012801b113657d443c401b8f9e025c04d927e801b07ac2bd82250ec600341dc85ed289a009c21b87cf0e9e025c04d80950132006a013c57b0ec60ee4a2687cf0e9e025c04d8095013211cc02a80250037006c71b927f1135006e04b809b24fe25ea006c1eb05e6024c3b181eb048e089412c800d0af6024c00d8273135d00360498247003609cc01b800d0182025c04d81270232045c18580610de2487c05980271c263d740b5823a81671a7431695be80c3024c139803702321f443169516803719ec049801b01aa02cc72f811900c200da06ac093012e026c04c8f570c6a04642fc40b3812610c40308037023202cc85c834f01aa041200dc67b0af6024c118827f08c6018400d427f813602647bf83031dd908c604a80991d120c0c0034061830e01c4049803105fe173c6c888b70462))) (q (ReplayFast.packedGroup 6 0x50e04a86e5004a20540a1815905221934b83964d00d905663728661012a009440990350c823954027857d1455050e372813301722d743be84f1015d038604a811f026603ec0a28691004a205c05c81550dda048431c869f102a050c4f48355187a19046768bff0dca03820a1c1330172224c570885f0efa020c5864121826618e40a18095004a205405c8121019a1df402b8044824305640f4809516ba04845d94159812a0094409903500e218dc4f481e906aa079c5ff8c0906621e946014155812a04cc0aa8b0b2ef605620aac095004a207c0aa889315c22bf4568979d1a4e158c261819103922c3a0aac55b02aa2b1434e899b16e638820aac6e50986065c2788a18828b047c04a80fb163202e40998025102a2dec3be805718b5048673f815881f7009440b881500e204cc348863b191a02e407d96ff03fa2db45b78b71015a180a08fc0950d2202e40128815102e1d8c08f80810242060c109830b028a26540788c4703d22ffa0a2c277012a009440a8763030657bc988925f0102055405684590289055604a8025102a1d8c0c195390cfa57bc2e0815517a201d46978bc882ab04d404a8025102a1d8c0c195390cfa17040b5951702aa34bc404416baa2e01120a2c14500e904860408606823f02043038081012a009440a876300e2170408f8b111bca2c34988820d2a2e05aa08fc095004a20543b185c12ee21a6ca8685e9041a0c141768b6a8153020402a40178ada005a04acb790d2e048463080b9015202040998095162e18ec10d856310c21b147028c590ed6049c182867b1636188a04ac1210152047c1a886e718b202040998c0b16f202e43be878306a2020404a411f847608c458b812118ee08fc6348b79179e318408f805718b108fe120823f189909066058c7702662f3c5bc812118c202e42b08d27036908fe7478c0b18ee2de41188b17179e0a441468ced0c82349c707423198162de45e78e8f2bf6060a090cb791816048458b8183042631dc34b82db004e26ac62680ad179d04865bc823b024208c4626856f179e02e40998c77036a349c60541218462313409081330c7218dc14680b90ade0f243f7809902b108ee04080a8846324fc117d2ad06dd08a68b1917f20360b9a112c0452ce2046a111c13d019908261aa962a840708340e341738a4a05ca0ffcb2717165c8469641fd8d765a720f9c525019d07c608a81c6839f538c0fe41c386ae00bc0e1406180c2073c44241e780ae55220ebc45d0ccd06fe1749750836f01c4a0880cd0afe2d8c0278b528253448409441b38b825dcc13791eb061a233a0b6c07102d9030610d80c0815f2a5461380af008a06dc60e86b1184a06cc0eb85c1160206fc61182a5102a34bc3b1867d2a722d820dbc6b1184a06cc58081bf184606dc5db8a95054a20543b195ef16c106de3588c250366075c2e08b010d22309c35c80ad181e4c4410680e70712485a0d9c6b1184a02bc6138045037e308c0db857f183a079c10681b318422d8454a86172b7a2edc0f5c0ad0241079e0578045184e06dc2bf8c1d0d623094487836f00d906de3588c25184e06fc6118a950c2e0a94a0893ad102a19041aa876316a22edc0f8820d2622079c61041b38d2602bc06481bf18462a540d98b010c764e2c3f793db184d06ce0df8c2303e6309454a86130dc21a642de80af008a2d840db8c0f0c7217743f487f3206a1dac8908bb705f227a49408c2706aa1a8c19881b3183906de0f98c2516c206fc34c81b706a20be413792a7015a07aca379435206620dc68593d30652209a0dbc1f3184a1b840578b61036e298a0f9c1bf184616f42e886a10c1e075c0128de9102a204c6078763206a07ac5db81f1a2422d820f5c0af008a06fc61189e9015a309c1aa8331183902be54a8081184202bc0f3c21716c102be3718c25004a20543f58081184206fc611860f03ce16f448785dd0bbe18e41c48c0f18ba48bc0578c2708622d8473f8125176d079e0408c2116022d8410d81d7184a06fc6118a9527161fcc3b5830b2786209a0ebcc21160218ec0df8c23141a2a520dfc1bf04c21ac45b08c25037e02046108a9503ae2c046138e7f0c6e2eda0ebc6b1184a06fc0408c211802186c5b09533184d06fe48797072e06171c3588c25037e18dc1398b0102b6308434d8385021a24a20dfcbb72e0619346138b61184a06fc61093512c42199422d80fc837f39fc54a41b7984e06dc5db82ef02c6283c413953a836f1ac4612410b8216198a0d8c0ad01650676012881500e21a444008d810d76029a0b9c52b008903761119310804b00940db8071225a0374350808119b219ac420817281bb009403886af225a0984b81933f01ba28fc0ae8161033a21040f8419d83ce5c0cb89884120a90586272837d2e25037634e84db0aee248472e893904be10b2012c0710d5e06dc335912d0d2206c402b80dd05864c4410681610a5604b459e8c9129fa0094078416181ba06c40db86a100e21abc896819d19a614bc0b0419d80e206c406e9311041a0b0c02b81b70cd644b434880031d42313c5bd8abf004a03c458c416194aa31d44d8899081bb06c402b80710d5e06dc350912d020a14ac0b080dd168e056c66c41618266056c58c4105999e056c59e40dd89b61a746c283dd0e1e0674082801102c206fc06e88bd0b3506fe26d85050a3a) (q (ReplayFast.packedGroup 6 0x1a6c34c811e80bb014c8d7801280a7001c01d803500260064366869b0d9e1b1c34c868302fa05fc6958d330782094c56a85d72c7a34e2003c01300321b3c0298ccd000d014e94d8012800f004c9b38013006a01740bf817d0076014c00380d300761a6c34c8eb2800f00646958d330502001a029c09500261a6c34c869d0d062d04596877f072234e402991950a31017601d80350026006434d86cf0d321a740479375055613bc02e811e80771a74320803b0afa01840389411083a1a04bc5803b00c201ec00980870c8215f403894110d3a237c6b8832f00fb00646db83691b3901ee030803b0afa190434d832f00f63ac4326872a80f75eec030c071006a017436686cf0d8e0f0201dc0130d0600ec861812080bb004c34e817f027d00ee01d869d00261a6c341809502e601740308dc100a6465428a40618d3a05cc6ea8ddd07fe088a02ec69d012a05cc01a80130d0636d402e817d0a2d017634c869d1bbe026c6a1403b8d9a1b1c2d94035806a00ec00980190d8e1a0c1078179234219a201dc01300321a74341820f2d8a045c28c84170ac900d66d88095006a369c1fb8dac806b025401a8da5080636b201ac0130d361a74b9a4013806a00ec00c86cd0d8e1a0c3348663099a004cb3485990c51004e00c803523821b1c33186850026394c01d404180321b1c3314013806a048426484cd0076124400980190d9a1b1c341851903a6596c7ea4013803200ec24d80350d9a1a1436386690cc64704266805d01f60c9c0098d03110200d400c86c70cd2198c020969f05a631442824041806a00642098564802700ec24d803507ce006436686c700ba048426684c90826198c05e80fb002636cc6cd8d5701f203dc0b7824d00fd004e00c86c70cc601ec6d0801304aa093c6b9975f1b0d004e02e8121006a104c05e801900f635440b786cd0076126c26684c90d8e198c07d8d9900820f9c03e86f90e2a43740308d872476004c7dd4061806a048400c8da1110201746a886c70cc6133401d82d300c2442c6b0407b80821b3401d849b006a048426684c900321b1c33180fb07ce03e407b80db00f503ee16a81ba81ef095c07b40db8e021d7437c871501f201740908035082602f406d80fb056604240b78d5481f703ec170410980321b1c01a81210cc60b4c266805d00760acc6dd8d55110201848708d6481f7006436380350cc60b4c209969f099a00ec24d827726ba00ec34286cf2c6604e206dc685064d02f600c86c70cc600d4266803b1b8236746ef924f1102095c38088df02650176289803a806b017407d80bd012a036c1fc840b006a130c6e4405d817a025406d805d024103ee00c8565017a1a0c01d809501b60fe407d851900bb103c02e40fb865e1a7434c8d250a2634f40bd8da681b702f409080db19ce05041978ce502f633ca06dc095028e036c67b81111a05036e05e869b0d3a1a0c197851901f6339205eccff0076006434d869d017a036c6ce8dc1077e5ef41ba8513087e34846b594e31ab6350c09581451afd036e9848094806b025434d869d077e00d205ecdcb012a0fec6ef403b8d06145401d81430242036c26180950d361a741df80bc81b7050c01d8095021202f606d80bc821300ec09080190d361b3c34e83bf08ce0dd46b594e3039e087c08497c28257095c1288d8281ef092c1288d8f2ebe360a01dc6830a2a1a0c28b80190242104c0958143062a00ec6cf8dc31bc636e412b8264807704840a1812b099a132400c86c70cc6104c1f3801901ee00ecba58d9b1b82220412b8177235a01fc1268db28077006401d8d9d1bbe095c440924f235a1c04099d6cd1b6d00ee00c86cd0d9e1b1c34e85a302ee00ec02280cd0dfe04d4399813302aa34cc1b483c11a6e22048d641558d3a05ec09f412b8286048400c86c71a3a365c09584cd1b5a51d42098da50cc636c401d888104ae1c048d6875d105a368a095c09502861b3434d86c70d321a746d685b3080a0fe40958da51b4e03ec0c441458502162a0a1c68310ba145a0a0c01919e21b3c34c869d065e339408b95732582338c1558ceb0502148c0c784c9012904ce0de81ec824300642b241118806101c67f4109812a1a740b9973e80bb1b3436786c7012a036c084805d065e0f02085c5f50519042634d869d0826465201ac073006a044206dc40f080a371205ed3091b8100d601a895d19f100d61f683fb19ed006668086850d32006416382c52c55006634d801922fe5274113901b22825cdc01a80db19d500d600c901b22fe450405e815d0d0600d438780950d36089ca4e81091afa102c6bf4109a93a5cdc34d80da817b1a6c1138699021500d6340978b1a0202f408480350d0a1a64341899f0466145446e962a823f3acc69540bd817a1a6400c869b044e042e68893f9065600fc0bb8dac81f701748ca40bd80321a1401a9557058e5274b9b869b02ba1b34363869d0d06042c94e97130452433c4078553017a1d545668422806b0064a5392e5058a006434d869d0d06090c0108031006a03ec18b85170a3257fc1f3811f028221fc6de803f1a96059c695411f8d3a03ec18b898681f71a7410793b10281038610a802681731d8c1769538812b1ac408f809501f605143488025102e02e40aa86ed024204cc31c881f01c20564261814315c22bf4693819082b32db45ff8d271789) (ReplayFast.packedGroup 6 0x1fac02c85d1020a177433d830515c653b458a8c051565041631d96b51d4d00462e880590022009202cc0590ba2041408c4059820a04ac4908e5d00b24c8a095c12b0026158c35d8025102a0414a768025102a262c0a080af03c227620a0c6bb0f7637ec3be852900c904fe1c481c5271e004a082c15f00da2104082813f02b6197a09fc2f902be01b409ccdbf129d04ae2e881b0820b13b43488071004a2054082806d041a15640958ea702672acc400412b804a20543dd876300e204862ec856d1a6904160828579004a20543dd80ad002610e48938094820b13b42e8815b020a379408fc1e915bd047631c8d44822f250403641158026009440b8691038a067453393950abe5dec55841038d0e040a082c0c9004a20543dd876300e21a940668043020a17646c04111819a010c08a940081df1804009404b81de054c066402798765164025802719b5012e0259458819712e401b404b8222004c66d80cb0096324a088ccdb022e5162030c0610455032e29c811117ee0d4406a404b8a7204445fb8351175210fc08e8783023e0dac16b826f0096032a08fc53902222fdc1aa89e8823b10fc1a8876301e61b9c1069401195d009e56a945b168239e401388411925045e56a945b0ae208dc07b80ad168239e40138c928223004c61d835703260ae46578ba9021704d46a64109843606b2003c00703ad040e00388ec81f7001c12f406b800e01aa07cc007033103de0038b7281b7001c16740d5800e1baa069c0070e5102f6003865a814f001c172409b800e395a04cc0072b8d023e003956a810f001cb12407f800e248a03ec007250101be00390a880c3001c835403d800e1a32008c8150ec607c2002c6a5000a0caa004c0070d0e2492002c08502fe05f404780050012004428d4015af1a27a4137812511be3762008c0070afa0be401288150f9e00f4064971300223e4cb128def2f16134c00982730029002628d808f010e02142be8009000e00f40648025102a1f3c27b971300223e4c03796251bde5e2c26980132c7e018400ac9850a79001603e817f011e021c0be8085082a105c01e921700e21a940028227002a542c29094cd191500567c78ee51f2e13cc2d38042800b0014bc689e907b2109a002c007242e009440a876300e20f5c017807f2642245400288190a1a0052002c0070062571c74f800520c501fe841807f000e0f5c1ec802f1a2e248c2cc85cf01d608ac1348dfe802b00541124061804a207c3c388150d4a4bac756835522e623cc19d90e5091e348c13580c900c253b4597408fa55e1054b8a407faee24c04036407d80fa0194042817f010e002401e80cd0a4201fc03680cd0a4208f4046c1e9015d01fe42d822704564c040fd891510fa173c0cf86350c82345403f823d086e06dc5ca407f800e08ac2e79301044e216c49180b4807b449c0408841007a15c405a822680fb1a940b1832a80f7149437a8ab480ef15d400940619686552c56b405d9642069c94940198c721ae472081cb0369004e0098081003201743588cc080bb004c02e801900c24f0c5cd4061803201843588ac680c3018400c8013042e01dc03e828d0b7a184c04c87f300f61dac04a80a706161ae409a8df3194216bc728407d802601ec130809480f701dc00c80610026187c70d8cfd1082394203bc05d2786004a030c0610d6200640098b350c7601da030c0070032004c3588061198218e4643802f0dd5017600c805d00261b8c01540538722025200cc07b00fa009400c80a7029a018440f878700e2014c69681ef03fe2f7410681d880a70674029806100e201ec00c806d041a035464f863918f101f6012881500e201ec00c80a70d7202bc3be80d501c630aa03dc01300f600645c58b63014e004c012819d102618ec31c903515ce2dfc37284c30af201045a984c5276d00660098019004a01c440a805300da083403e8b1516fe18e459c407d8ec61fac9e98305024e19ec38d862280a721040094019802601ec0098081002615dc4208007004a20543b1801300da194c106816d224200645b9805280f702045cc405d83c2029c02e8b63025e01846159431152d0176358805c80ef020466040618102004a02ec1e11859004e358801316c630a46168de5015e0184615815b00b901865b18de5015e170403b80a726220254106852b15a6545c5dc405d80ae2c0a009c0a703d232f401281e9019a32f402e80130b820534a8b811a8027018404a80cd1972056c30d80251662205440f814d0fd61e1c08d826f05f2004c1a8863728de0d34a8f8e85197640cc10685bd0e363ada030c0cd00ee029c65c815b004a2cc40a6811b04de0be4009835128de0d34a8f83ab20663ada02ec045014e5adc35c8525012a13dc65d805d19721df4360405da6220834a7080d480a702045f44041800e047201dd7710f36170426d857b10ca0a8201ac36502c90066642873b0c762c72009c00700da015c26d8194801f0e4c72040078082004c3678035000e1a6c113805124a21a0c00c808d0eae145c00980350d9e001c34d822700a2494400c808d0eae040c980800f0d0a237c193400780a60cbc6ef803b006a006434c800700c236746bf805d04a60c4c03e8a9e80c30cbc0294007800e004c20b812080bb36346ef86810d32372c305810a80a71a74029813f00321b3c02e82ab0076)))) (q (q (ReplayFast.packedGroup 6 0xc2c3b5881f0049018e00080790426016c1138063004a20543b1830b024e05740d78e9126ce0602031c00100f2084c01f805b044e01b44208063004a205440d87630e8a0c2c093814b02ba060403986f1000a0a0c12d4079807e016c113806d008600040068b3f16561cf430b81f30dca382404a403f80b6089c0368043001a009440a876300f2022457c9125224204bc4a7803e8113089c03691fd0d4a010c08080950af60004006808901220cac22189dc811301b417c813880f3016c113806d23fa009440a87630d4a010c0808001042654e47c582ed02720caa02dc0790002016c10985c10102022401288150ec60c140e3867d05da30e49ab80131a5e04a2044c06d2ee201e406b800100b6170401280870172205203cc00100b6084c2e080430d4a1a4401282f9102a207c40b87630f0e0c1433b867d010201e4036838b177a032407880872c56004c1aa954b183634bc60940798102016c2e08451012a545c0008213004a20543b1830b00e204d4044405b8102016c2e08d6900f24c44858803a80f31a943a896b70cbd01768fa921680b722e4aef404380f2010c059804300b601e4b83864d2e061b9404780e28087016c02182fb05f20a44b83864d0dca587c891405b80f2009440a87630ede010c17c80ab2e0e0974326821d0026039417e82fb2e06016c21282ed0d16204c81a87cf001a01741838bab16ce2d5c2bf93b680bb0034093858d00b9039606694550235038e036885b051e1d7c33340ab80860bb401288150ec601e4036800d041a0c14a0e408f80d60a5403640438156023c2e3808700264d5c01e84d3004a01e4b83826f102640d440a87cf0ec6003486c84f90085023e04782910157023c2e3807926ae021c01e84d30156210401288150ec61a9408840ab8b8e004c0128079001a167469790d8811f171c0439357007a134c055808f00f2004c01285c7022a2c7c6978d40811f02ac2e3808700264d5c047803d09a600944099035102a1f3c3b18079001a28a486c806d09f2080a055c5c7010e023c01e80ab1452195c03692cf2e061b94a3f83828157171c043803d0b8e5c0c37280e5070501e62e38fbd2e0e04348a393512e063ef4b83864d00f102366f28be48113023409e4069815e07a40224067897e0252031c0c9001a360486c4011801a2c1caf78b668003000454080e90b82019ca8b811c800303a4033800103d603a400080670022004c2bf85c109b223640ef86411d6214ac05580948017148494588150f9e1eec09840018d3e1ae407480110d2215a407380012622083400580950a56009440a87630f9e018c6f29461060a39a433e95011066004a031cd6d14b1002e00880e70002225c07481e3011226447348de501c50006074812100e244b4409903510361e7c40a87cf0f7610fc008856900ce0cb4006852b094a077405680131a2650a4b8881e909520b041ae87790ef61e3c0c38a4300c60004005806907361042073c0110d3e1ae407480e7266e04862e08d690129039e0749311041a00442b4869f0d721a449f89337242e1704290809507120ec453080e7156103a60068a9b03d20042033c01100ce0034463406781d2009440a87630022019c0f48a82823b00446f28ac281d30044071c1e914dd013e2be803599c2004a008c0350022009440a8763009e033408d806781c64482027c0810021010e11280cc806b004401288150ec602040668035008a04d4071830a806b2ef4008c00d159621040068acb14f6009440a876300da0834113830b224204d45458abd06a21b9a006c067006a010c0128815025608343b1800d009e2df4890801117a5013e0388559004a205400686910c725d64099403580e2009440a87eb02560834006811d006a04fc5c44035804a2054095820d00e215643f58043023a04843728813206a1dbc006813f00222d3c0b8804f0bbe13240744011802217441a882f9006904fe0388025102a08342ac877c806b27a4953806b00690486006877d16bd010e0388025102a1fac095820d0f761d8c0068043023a04fc0908b5e827f01c4012881500861eec3b1812100a9010e352804282570034036406780ae0042006c01100ae21040064015af1a18dc1378125002a137c23484310c9e12dc250400d801a02543528025102a1eec0088067002610e402141198a120a7421b812b046a30ca006c00d01ff15e4893400d802200340338012801b47f4352800d008702bc0f48042801b1aec01288150efa0032069c13f01a5013e012881f0f0e44eca78804e80cf15d48d4822e801b004408c822f02820094008801300ae050c27b80250282004c008805702860f9c0668067132e00944099035087e03bcb888355058227a407f800d1a26148404640ff86b20d6c5a5400d81fe0032033c06700d217f44664143819a20543dd8095087202320a0c299002104fe07b8654825709b439b411f8c5216e208cc0110ba25e3432a932081df0094409903500e230f485294290c8203ba082d08309c6081c7b740598aa2004a008c0110b3a056c08f8025102a1d8c02c9121002207a452d4059802216740ad805903d22bc2008c011020a01641a980d4820b009440a87630fd6205c038806d041a156408286390bba178c33d8393060a046455994ed15c9046631c8691027d0416038806d041a156401288150ec6) (q (ReplayFast.packedGroup 6 0x2a604480ab004a18ec05440ab811202ac0468639015302a401340ab807e04e43728197008202aa074c081027102ae00980a3010e02ac044835701d21f543e987870eea20ec955962d226219c40fb85850b0e1b6c15d8a33227503a6361808701120d5c32a80ab01e20974b83812d0d4603ec32086db106e20f43b78787227658b40f281db04fa0abc33e81f701d216146b340fbad0a18cc01384250c764994949802501060ae406640f1810e0d5c36186b9066e1dd441e80f101f642642bf80cd0102035401381b5011903ee361866f0daa03a2078c3570d864fd4968866f025a055c2a140e98a7e1f543e98775107644c201ac57d0069034607d82f4819f0d541ab89e9010d02e60408132815b02b405c80cf1cc60412067c0b9255a158c00940ad819e02e409e80ad042a03442b6807a81a303c405c802f00d502b606880e901e202b42b6804901ae020c0d5880c81a315b402e40cf8ada002205cc0ff019e02e406483b701a103fe05c80cf015a009c05c80c9019e1b0c07f8121022a47f404a861f042e38ac433411183d201d207bd54f11c902de0958e40802b015c007c0b7002a003c39c8027023e02dc08880b704de5c1c096800f0e720d4415182d7281a0054064835501ee009c06480390c2606140344125894e0252007c01504de02dc00797710365003e0888027001e047e31c813282231ae4097400fae0e04b401385bd041a0324088808b001e02ba088d707025a16f410680c91c8207a408840f7a08e022a00ac01504de0d44228932101ee06fc1b2811f024903de00a826f05f20d4422880ad28da05941a64015802a009c076c9b526225dc42e080991d15005604a80ad002609bc05b9707025a18442de80f700d2005410685df0fe21f04abf80ed033500561a881bf002903de1c8806881db000406640eb80fe019c01f80ed00b9002e10b800a816f02dc07583510dca03dc0b48041290e3abc33440eb816e1b94020826f0bed02de1b282e906a21b9407b81692f1a0be407589190dca02dc2d8413f8c72009a09ec081004d000600097408097000402540278002009a09cc0012945006e000801a81270004049402b800200aa01cc001007104ce000948281470004051413180020862097c0012a4504b6000828c82570004759412980022bd2091c001142104860008a92823b000453941198002291a08bc0012a490456000950482270004bae411180023932082c0011ca103fe000911081e3000445040ef800222b2074c0010ddd039e00082b081cb000427740e3800233d206ec0012de5035e00095ec819f0004a9040b98002540a05ac00112a902ce00088d481570004468409b80022f0204bc001186902460008c7e811f0004591408d80022e1a045c001183102260008b68810f00045ac408380022e4a03fc00115b901ee0008b2c80f3000459d407580022c22039c001169101c600088a680db000462040678002326a032c00117f9018e0008cd480bb000465b405b80022f62028c00115f501260008be28087000447d403f80022ec201dc001151d00960008aec80230004534400d800229fa005c001153d00260008ac0800b0be401e400180020014bb8800d00da022c004805700010026008800d000a002c000806d041a009440a87632242020403a8009011900460029771001a0004036822101ba1e6c1e8400d800a485c98880012a1a0374bb88204800b00040179321001600340128057102a1d8c008800500da045c106937710b60c2c9af96d5010a026c27180b4800b000402b802f26420034002935f004a20543dd8057005e003411780d5002609146fd804503c628e2002c011004a20543b1800100ae01c4017815d052600ecb6a8005087e0f9c0068f171bc220a47a18b210292044c0dc8717007e406420a8463204647b4814403f8f1a1a7c0008277001a01241ce84f50c7e341a01dc0012642002c00681270232449418382ed13ae2f846f280d502350046000805700221a9404a80710016003414c82231a3e3804077835513d2033c69440118086000402b802f00da0efc42d806726ce416404b400b8002003400888cb001601b49bb885b00ae00bc08b803b09c601ac04d80cd2daa048a01dc001002200340058057022e2e3c0368043174e1a8400980b50d5a0144b6a8064801700345d588cb00ae00bc1178b8f01aa002c00940358afe00d2008c0010022002698892172a1a0374bb880710f36015c0048205079e25b48ee8515088e0d7a008c08129e9002e00580cc800300ec113806d007e00345758001004a205440f87630f0e2eac02d8013015a2d5c80b801080b7003401f803b00862eac113806d00b604b400581e3171e253c032405b801a00fc01d88cb0086016c04a822700da01c426180830a962e3c4b5807b07120fa202dc025102a1d8c01f800d0076089c03686a523fa2e3c5d5805b0026002c07f811080b7130421b8575015a041201dd311007e020409685c100860e2c352805b00760be44cb820901dd00ee858803f010200944099035102a1f3c09695e5084a10dc009805d16b6064c01d926517290176af2843700265c44320871280b742c402d805d0b825dc4031951701ad018e85885c12ee253dc03f405b8b825dc422885e7110604348a38087063500fe000805b007e01e4109807300e2018a039c00d26be) (ReplayFast.packedGroup 6 0x1a8c0548029065a006c013863b0022004c84c8837107a1d8c3b78787004244948f380e306d6084410b90f68027062c2be819300250046351802901520bbc420832d066a1dc43ba9087107a0044198804f213100a601480d5005e006c013863b005900a600d80270c7600a4016c00500a100a60078028803f064c08540078036009c31d8007000a195406a802a800f006c017932109820e7c0038099003e18d413680ca803f00bc06a8425010e007c43e826d005a07e415482a308ca02f2016c2fb0152003c06f962b041a0d5401087610f9a1db45228112803f006c01780d5000e0264098932109820e7c01b83af1539001e343802f01aa13dc26081312e264a740ae83d9003e02c41d7846f092600b431380cf000e0754081401f8d0e5c4c1ec929d0b9e1a24017932101aa13dc26080610bf205d4103962b003e00b200dc0ed003500a608d81e90135006e002801b0052001422880a9010200c4024811b022a15fc0748ec71bf610943dc9703254640d449d812c806300a400280a9010202ec02280a103260084a0c876104ba08e436c4029800a02a4040807300c60174032801b056e084c03f401b8b82006a010d121022a0c2a00dc041006100460008106801f000c00789e8800b006c010801100060204019830b0ed21f0403480050bda013407d400580360084008808102620574014854f00364c3c92f802100660c2c3b187830ed21f0400882f9015a000c00285e709a60e2405384fb2c56002403d9635015d00a60ae82f908a2063498880f924be170407d810d005100ce00d8021002202040158213007100ae088807880231a5c0568003004e04ac1858767210e1fbc01593a502560c2c3b087cd004e02b431d80e700f601cc03a8011029e0e2402984c1005a13540198425285e14f46418078806748bc0f48078805b01dc043846c805704ac18587670fde009c00180231c0a18ec2e980110416025427b812c80471ae435d80eb0252021cb814021803602b4001811d01ca038c049815d04260b6c00e86b90042009c11382010c76030433a812d00b2220404a825d1b220b441ee83890109008600d8003010200040f480e2803b03fc02e401b800650340448019815202b401f86b90dda1ef400180f30afa020c05481e9019a020403e80271082031426a808d034e0692001c6b10032000c010801d00460ef472e8e950261000e00d8921000604c200dc01900ae006c0fa802b0b7e497c2f5402b8036000c07a401b8276000e00181370035000e26d8003003205742a780052e2a0b0c02b92af017e036a00dc003003205742a784db007a0bb408c8127000a02b416180570036293401a80da8037225c83680b28007006426d8c3125665e5403580032e1e5c5409b849b07ae033c06c8a4c8007136c00c8c3100064acc07a813a803300643649089003201ac2bb84db00360bec03781312e1e5c54aab849b003f0754067401b80ae136c0d4801900d615dc368801b003e0be4098970f005658ccb71402b805600cc74a8207018d007e0358547014602acb87801f0066073419584dc803700642bd805700364d04b9292ae8037015c09580190af6015c073802700d61aec2bb855b0da2006c0128e0513fe016200dd45b0d76006c01682f9069a097413c8132805b1aec02d803b076a026a00dc0e7032639ec3b2801a805700642bd806b0da2015c04f802d003a0274b1b822d005601c402180b501ba0c02015d78500331c9c00c92292aca017a00cc08f00320bd499f80d080331c9c02f93230056006407780ad00ae009c26d81232b3a0542047c01901de009c393922900be2ddc09685bd0712015c8fe80e7015a02da00cc0270e4e015c26d80050b7602b400c93230712017cb87807d0d76210407380b68033015c05680270e4e049c26d810123fa48a4b858389074207d402f8b77025a047c0848073011e045c00c411f81660a82080c101016603440a8802a82031c9c093805705f2136c00285bb020201c406881228203009c31d931f1b7e040208ac1350091044e032811b285e0122014c03704e635d431a849900510216042841e820b02b4a2140ff826a00fa050c08300f6084c00440598d260742018c08700ee37e4050805900625b3a07dc5c100820012079c01501e6023402a8025015a020401f80270d7206d43a98e6b001903ce2da805481e31ae401f401380ee021c00940958c3e0252074c51f0129033e29c859a815714e40d040a38a72068a009c555002502862ab8012810f10dc009407d8b1e004a035c5730025011e2b880128083138c009403582c210b200ac0350c82010400a8b508083022402a8089007e021c1ab80350c8203a4a2d86b9015202b441287cd0eda00bc15c806b0106004c05184d5066e011c2a14035811203a4a2d803f006a02ac0668041010e0d5c35c80a9015a20945e180a3227d010637280e9004e00fc35c80a906a218dc03e80410dce04b42ad80f3022616f405040ab806a004c2ae808901d2516c01f86b901520704412835506ae1b641c68086806b03a4a2d803f0152033c07880cd0156023401a80ad07e503c6067808901d2516c01f80a900d60d44056808706ae2f0a055c567019e0224074945b007e02a405540cf807e02a4059866f0d4604b427b9703005e08bc02b8095084a01ac046808308a60332055c0cf1785))) (q (ReplayFast.packedGroup 4 0x19cc011931f00e5000606680ad000e0004a2180050235002600981e9008a002402e8081004e50344208010802707a400780ef281a00540568007002604140e1801c802703bc0568007022a046c3768081210e009c185821700750046048807b01c202ba003c011002618f400380e7010200aa009c007002202e40734011800e003c009801100b6012431c8027015202042e09311242e046c10683890f0203a404c83ce802702d4bb8813e8023004400380132622006a009c011000e004c00dc0270c7204cc02380d28027004c054879b05de485c1c482210b82020410683cf12da18d412e909501ee0172009c007011602bc31c8027015202049889217012e08341c48781018603a2008c0070d86003c008805b00ca01240218639004e02042e0921702360e242bf879b061a0494074909a8023001c008806700ba18e401380bb015100460088007001e024406b8639004e02a404080fd26220114096820d2bfa0cc2008c0070152004431c80bb004d00460458357003d001e4208029000e006c01380a905de004402e954f00a620d2008c02901520bbc420832d0036009c3618013002204b4b83970304ba1094043804b066615fc3b987750fa620f4a2e853c802700a400380a905de2104196801b004e1b0c06b835700a6552407193148023) (q (ReplayFast.packedGroup 3 0x5c0348009800a5034003800900ba020c35c800b00f6003c02480ad021d002e004805d0d72020c04080270002001c10d80ad00b10026002940d003200040038016800b02b4004806d0d72503400386c50ed60204013800501360224005912080135034002800700da1ae406486c50ed6026c0449671015d00160078004800300040448007001201d4007809b01c60412004c001011209dc03686b9015e503400380ad0d8a1dacb38800501350006009800903d20002004c009002602b41c4940d000e0204013805307261324008808d004a0034078905f0d8a02943a99342802302040958027015a04d40038e050d72) (ReplayFast.packedGroup 0 0x3588003000a002402a8001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38934 : (runProg 6 (evenMask 217) (s38934,get4 s38934 0) p38934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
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
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h64 h78 h84 h90 h91 h96 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R Z7772 u108 108),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4819,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R Z5588 u96 96),Z1831,Z1831⟩,⟨Z2652,Z6745,Z2652,Z2652⟩⟩,⟨⟨Z178,(R Z4168 u84 84),Z178,Z178⟩,⟨Z1088,(R (R (R Z5087 u84 84) u90 90) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5716 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z6923,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4421 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R Z5237 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,Z6018,Z2180,Z2180⟩,⟨Z3357,(R (R Z7133 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4646 u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u65 Z1701 65),(R Z5366 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2409,Z6390,Z2409,Z2409⟩,⟨Z3613,(R Z7512 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7825 u116 116),(R u65 Z22 65)⟩,⟨Z897,Z4843,Z897,Z897⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5611 u96 96),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2686,(R Z6816 u116 116),Z2686,Z2686⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4232,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,(R (R (R Z5126 u84 84) u96 96) u127 127),Z1119,Z1119⟩,⟨Z2024,Z5766,Z2024,Z2024⟩,⟨(R u57 Z3020 57),(R Z6993 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4451 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5262,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2254,(R Z6086 u108 108),Z2254,Z2254⟩,⟨Z3443,Z7181,Z3443,Z3443⟩⟩,⟨⟨(R Z649 u78 78),Z4687,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1740,(R Z5398 u90 90),Z1740,Z1740⟩,⟨Z2459,(R Z6526 u116 116),Z2459,Z2459⟩,⟨Z3661,(R Z7578 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z961 91),Z4881,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1925,(R (R Z5652 u96 96) u127 127),Z1925,Z1925⟩,⟨Z2825,(R Z6861 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),(R Z4285 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R Z5155 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2068 120),Z5826,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u62 Z3182 62),(R (R Z7032 u108 108) u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4510 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1484,Z5301,Z1484,Z1484⟩,⟨Z2319,Z6150,Z2319,Z2319⟩,⟨Z3506,(R Z7285 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R Z4757 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,(R Z5519 u96 96),Z1760,Z1760⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6614 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3713,Z7636,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,⟨(R Z1046 u53 53),(R Z5063 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1955,Z5685,Z1955,Z1955⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6891 u28 28),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4379,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),(R Z5196 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2119 121),(R Z5947 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7086,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4564,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R Z1579 u27 27),(R (R Z5342 u90 90) u96 96),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u62 Z2356 62),Z6250,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3563,(R Z7351 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4785 u90 90),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨(R u107 Z1805 107),Z5545,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2585,(R (R Z6695 u108 108) u116 116),Z2585,Z2585⟩,⟨Z3757,(R (R Z7737 u28 28) u108 108),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3825,Z7798,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4825 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R Z5593 u96 96),Z1835,Z1835⟩,⟨(R (R Z2661 u116 116) u123 123),Z6757,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4184 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1100 u30 30),(R Z5108 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1996 7),(R Z5731 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),Z6947,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4428 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1312 u28 28),(R Z5245 u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2187,Z6030,Z2187,Z2187⟩,⟨Z3382,(R Z7143 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4651,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1712,(R (R Z5372 u90 90) u127 127),Z1712,Z1712⟩,⟨(R Z2423 u43 43),(R Z6410 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3620,Z7519,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R (R Z7838 u108 108) u116 116),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z4849,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1893,(R Z5625 u96 96),Z1893,Z1893⟩,⟨(R u117 Z2758 117),(R Z6835 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z270,(R Z4251 u127 127),Z270,Z270⟩,⟨(R Z1127 u118 118),(R Z5132 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2048,Z5772,Z2048,Z2048⟩,⟨(R Z3092 u64 64),(R (R Z6997 u28 28) u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u14 Z441 14),(R Z4464 u96 96),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R u91 Z1430 91),Z5270,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2258,Z6106,Z2258,Z2258⟩,⟨Z3455,(R Z7213 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4702,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1746,(R Z5406 u90 90),Z1746,Z1746⟩,⟨(R Z2475 u64 64),(R Z6546 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3675,(R Z7590 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3980 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,Z4887,Z974,Z974⟩,⟨Z1931,Z5657,Z1931,Z1931⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6870 u108 108),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4291 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5171 u84 84) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2073 120),(R Z5837 u127 127),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3202 126),(R Z7049 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z514 u27 27),Z4516,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1496 u125 125),(R Z5312 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2330,Z6166,Z2330,Z2330⟩,⟨Z3519,Z7320,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R Z4762 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1764,Z5524,Z1764,Z1764⟩,⟨(R u121 Z2547 121),Z6634,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3729,(R Z7671 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4127 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5071 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1965,Z5691,Z1965,Z1965⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6895,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4391,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R Z5201 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),Z5966,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7103 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z550,Z4570,Z550,Z550⟩,⟨(R u16 Z1614 16),(R (R Z5350 u90 90) u96 96),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6274,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3569,(R Z7366 u108 108),Z3569,Z3569⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z4789 u90 90),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1819,Z5560,Z1819,Z1819⟩,⟨(R (R Z2608 u116 116) u118 118),Z6714,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3775,(R (R Z7744 u28 28) u108 108),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7802,(R u1 Z14 1)⟩,⟨Z873,(R Z4830 u96 96),Z873,Z873⟩,⟨Z1842,(R Z5600 u96 96),Z1842,Z1842⟩,⟨Z2669,Z6772,Z2669,Z2669⟩⟩,⟨⟨(R Z192 u84 84),(R Z4203 u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1104,(R (R Z5115 u84 84) u96 96),Z1104,Z1104⟩,⟨(R u71 Z2012 71),(R Z5737 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6957 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,(R Z4439 u96 96),Z387,Z387⟩,⟨(R u91 Z1370 91),Z5251,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u107 Z2230 107),Z6046,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3388,Z7158,Z3388,Z3388⟩⟩,⟨⟨(R u14 Z606 14),Z4666,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1726,(R Z5377 u90 90),Z1726,Z1726⟩,⟨Z2429,Z6446,Z2429,Z2429⟩,⟨Z3641,Z7547,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z4857,Z917,Z917⟩,⟨(R u117 Z1900 117),(R Z5632 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6844 u28 28) u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z292,(R (R Z4264 u90 90) u96 96),Z292,Z292⟩,⟨(R u7 Z1135 7),(R Z5138 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),(R Z5778 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),Z7009,(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u14 Z453 14),Z4485,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1461,Z5285,Z1461,Z1461⟩,⟨Z2262,Z6122,Z2262,Z2262⟩,⟨Z3471,(R (R Z7253 u28 28) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z4708 u127 127),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1752,(R (R Z5417 u90 90) u127 127),Z1752,Z1752⟩,⟨(R (R Z2502 u80 80) u108 108),(R (R Z6562 u28 28) u116 116),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3691,(R Z7594 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R Z4893 u127 127),Z982,Z982⟩,⟨Z1943,Z5664,Z1943,Z1943⟩,⟨(R u120 (R u117 Z2855 117) 120),(R (R Z6879 u108 108) u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4305 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R (R Z5177 u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,Z5845,Z2078,Z2078⟩,⟨(R u126 Z3209 126),(R Z7058 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4535,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u126 Z1535 126),(R Z5330 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),Z6190,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3531,Z7332,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z748 71),(R Z4768 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1789 u43 43),(R Z5531 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2560,Z6654,Z2560,Z2560⟩,⟨Z3737,Z7698,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4147 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1064 117),(R (R Z5076 u84 84) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1974 u118 118),(R Z5697 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2941 57),(R Z6899 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4399,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u57 Z1244 57),(R Z5222 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2149,Z5986,Z2149,Z2149⟩,⟨Z3326,(R Z7118 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z557 16),Z4584,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u1 Z1666 1),(R Z5355 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2377 126),Z6350,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3593,(R Z7379 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R Z4794 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,Z5570,Z1823,Z1823⟩,⟨Z2619,Z6731,Z2619,Z2619⟩,⟨Z3782,(R Z7754 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R (R Z7813 u108 108) u116 116),(R u1 Z18 1)⟩,⟨Z881,(R (R Z4837 u96 96) u127 127),Z881,Z881⟩,⟨Z1857,(R Z5606 u96 96),Z1857,Z1857⟩,⟨Z2676,(R Z6802 u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4215,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,(R (R Z5120 u84 84) u96 96),Z1110,Z1110⟩,⟨(R u71 Z2019 71),(R Z5746 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4444 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1379 91),(R Z5257 u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6071,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3425,(R Z7169 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z641,(R Z4671 u127 127),Z641,Z641⟩,⟨Z1736,(R Z5391 u90 90),Z1736,Z1736⟩,⟨(R u107 Z2440 107),Z6498,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3647,(R Z7561 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨(R Z941 u27 27),Z4862,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1911 117),(R Z5638 u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2789 62),(R Z6854 u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4274 u90 90),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1143 7),(R (R Z5147 u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2061,Z5817,Z2061,Z2061⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7018 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z481,Z4494,Z481,Z481⟩,⟨(R Z1472 u30 30),Z5292,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3500,Z7265,Z3500,Z3500⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4752 u84 84) u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1756,(R Z5513 u96 96),Z1756,Z1756⟩,⟨(R (R Z2506 u80 80) u108 108),Z6590,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3707,Z7605,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z992 u28 28),(R (R Z5057 u84 84) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1950,Z5670,Z1950,Z1950⟩,⟨(R u120 Z2912 120),Z6887,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4370 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1187,(R Z5185 u84 84),Z1187,Z1187⟩,⟨(R u57 Z2102 57),(R Z5856 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3232 u64 64),Z7062,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u91 Z525 91),Z4559,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1563,(R Z5338 u90 90),Z1563,Z1563⟩,⟨(R Z2347 u125 125),Z6214,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,(R Z7339 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),Z4774,(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨(R u107 Z1796 107),Z5540,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2579,(R Z6682 u116 116),Z2579,Z2579⟩,⟨Z3752,Z7713,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z163,(R Z4159 u84 84),Z163,Z163⟩,⟨Z1077,(R (R Z5081 u84 84) u90 90),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z5709,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R Z6915 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4415,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5229,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2159,Z6002,Z2159,Z2159⟩,⟨Z3351,(R Z7129 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z574,Z4624,Z574,Z574⟩,⟨(R u65 Z1694 65),(R Z5361 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2388 126),Z6374,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3609,(R Z7394 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z840 65),Z4814,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z5576 u127 127),Z1827,Z1827⟩,⟨Z2634,Z6740,Z2634,Z2634⟩,⟨Z3789,(R (R Z7763 u28 28) u108 108),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3822,(R Z7780 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4820,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,(R Z5590 u96 96),Z1832,Z1832⟩,⟨Z2655,Z6748,Z2655,Z2655⟩⟩,⟨⟨Z180,(R Z4170 u84 84),Z180,Z180⟩,⟨Z1092,(R (R Z5102 u84 84) u96 96),Z1092,Z1092⟩,⟨(R u7 Z1992 7),Z5725,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6925,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4422 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1296,(R Z5239 u96 96),Z1296,Z1296⟩,⟨(R Z2183 u108 108),(R Z6022 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3359,(R Z7134 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4647 u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1703 65),(R Z5367 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2411,(R Z6394 u116 116),Z2411,Z2411⟩,⟨Z3615,Z7514,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3868,(R (R Z7828 u108 108) u116 116),(R u65 Z23 65)⟩,⟨Z909,Z4844,Z909,Z909⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5612 u96 96),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2689 u56 56),(R Z6819 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4235,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5127 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2030,(R Z5767 u127 127),Z2030,Z2030⟩,⟨(R u57 Z3029 57),(R Z6994 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4461 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u91 Z1391 91) u123 123),Z5266,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2255,Z6090,Z2255,Z2255⟩,⟨Z3451,Z7182,Z3451,Z3451⟩⟩,⟨⟨(R Z650 u78 78),Z4688,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1741,(R Z5401 u90 90),Z1741,Z1741⟩,⟨(R u16 Z2461 16),(R Z6534 u28 28),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3663,(R Z7586 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3977 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z4882 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1927,Z5653,Z1927,Z1927⟩,⟨Z2842,Z6864,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z309 7),(R Z4287 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R (R Z5156 u84 84) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2070 120),(R Z5827 u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u62 Z3191 62),(R Z7033 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4511 u127 127),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1487,(R Z5302 u127 127),Z1487,Z1487⟩,⟨Z2320,(R Z6154 u108 108),Z2320,Z2320⟩,⟨Z3509,(R (R Z7288 u108 108) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z720 7),(R Z4758 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,(R (R Z5520 u96 96) u127 127),Z1761,Z1761⟩,⟨(R u121 Z2541 121),Z6618,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,(R Z7641 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4044,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u53 53),(R Z5066 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1957,(R Z5686 u127 127),Z1957,Z1957⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6892,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4380,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1206 u56 56),(R Z5197 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5954,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3302 126),(R Z7091 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z546,Z4566,Z546,Z546⟩,⟨(R u91 Z1590 91),(R (R Z5344 u90 90) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6254 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3564,(R Z7353 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z4786 u90 90) u96 96),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R u107 Z1808 107),Z5549,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2586,(R Z6702 u116 116),Z2586,Z2586⟩,⟨Z3759,(R (R Z7739 u28 28) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R Z7799 u108 108),(R u1 Z11 1)⟩,⟨Z859,(R Z4826 u96 96),Z859,Z859⟩,⟨Z1836,(R Z5596 u96 96),Z1836,Z1836⟩,⟨(R (R Z2663 u116 116) u123 123),Z6759,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z189,(R (R Z4187 u84 84) u127 127),Z189,Z189⟩,⟨(R Z1101 u30 30),(R Z5109 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),Z5732,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6948,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4430 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5247,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2188 u108 108),Z6031,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3384,(R Z7148 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z599,Z4652,Z599,Z599⟩,⟨Z1717,(R Z5374 u90 90),Z1717,Z1717⟩,⟨(R Z2426 u43 43),Z6422,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3632,(R (R Z7529 u28 28) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R (R Z7844 u108 108) u116 116),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4851,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),(R Z5626 u96 96),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2761 117),(R Z6839 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z285,(R Z4259 u90 90),Z285,Z285⟩,⟨(R Z1128 u118 118),(R Z5133 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2052,(R Z5773 u127 127),Z2052,Z2052⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6999 u28 28) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4467 u96 96) u127 127),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5271,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2259,Z6114,Z2259,Z2259⟩,⟨Z3456,(R Z7217 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4703,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1749,(R (R Z5407 u90 90) u127 127),Z1749,Z1749⟩,⟨Z2482,(R Z6550 u28 28),Z2482,Z2482⟩,⟨Z3677,(R Z7591 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3986 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,(R Z4888 u127 127),Z976,Z976⟩,⟨Z1934,Z5658,Z1934,Z1934⟩,⟨(R Z2850 u56 56),(R Z6874 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4292 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5172 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,Z5838,Z2074,Z2074⟩,⟨(R u126 Z3203 126),(R Z7051 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z515 u43 43),Z4523,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1497 u125 125),(R (R Z5327 u90 90) u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,Z6178,Z2334,Z2334⟩,⟨Z3521,(R Z7322 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z742 71),(R Z4763 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨(R u121 Z2548 121),(R Z6638 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3732,(R (R Z7683 u108 108) u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4135 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R Z5072 u84 84) u127 127),Z1054,Z1054⟩,⟨Z1968,(R Z5692 u127 127),Z1968,Z1968⟩,⟨(R u57 Z2938 57),Z6896,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4392,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5202 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2128 121),Z5974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R Z7108 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u16 Z551 16),Z4571,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5351 u90 90) u96 96) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2365 62),(R Z6277 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3570,Z7370,Z3570,Z3570⟩⟩,⟨⟨(R u16 Z777 16),(R Z4791 u90 90),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1820,(R Z5565 u127 127),Z1820,Z1820⟩,⟨(R Z2611 u118 118),Z6715,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3776,(R Z7749 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z7808 u108 108),(R u1 Z15 1)⟩,⟨Z875,(R Z4831 u96 96),Z875,Z875⟩,⟨Z1845,(R Z5601 u96 96),Z1845,Z1845⟩,⟨Z2670,Z6773,Z2670,Z2670⟩⟩,⟨⟨Z194,Z4208,Z194,Z194⟩,⟨Z1105,(R (R Z5116 u84 84) u96 96),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z5741,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4441 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1372 91),Z5252,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u107 Z2233 107),Z6047,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3390,(R Z7159 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z609 14),Z4667,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1729,(R Z5380 u90 90),Z1729,Z1729⟩,⟨(R u107 Z2432 107),(R Z6454 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3642,(R Z7548 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z924,(R Z4858 u127 127),Z924,Z924⟩,⟨Z1902,(R Z5633 u96 96),Z1902,Z1902⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z6846 u28 28) u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4266 u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1137 7),(R Z5141 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2056 u56 56),Z5781,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7012 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z456,Z4490,Z456,Z456⟩,⟨(R Z1469 u30 30),Z5286,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2264 u43 43),Z6126,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3472,(R (R Z7255 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4731 u127 127),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1753,(R Z5509 u96 96),Z1753,Z1753⟩,⟨(R (R Z2503 u80 80) u108 108),Z6570,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3692,(R (R Z7595 u28 28) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3996,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,Z4896,Z983,Z983⟩,⟨Z1945,Z5665,Z1945,Z1945⟩,⟨(R u120 Z2857 120),(R Z6880 u108 108),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4307 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R Z5178 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5846 u127 127),Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7059,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z520,Z4547,Z520,Z520⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5332 u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2344 u125 125),(R Z6194 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3534,(R Z7333 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),(R Z4771 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),Z5532,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2572,(R Z6666 u116 116),Z2572,Z2572⟩,⟨Z3739,(R Z7701 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R Z4150 u84 84),Z141,Z141⟩,⟨(R u117 Z1067 117),(R (R Z5077 u84 84) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1975 u118 118),Z5700,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2942 57),Z6900,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4400,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),Z5223,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2151,(R Z5990 u28 28),Z2151,Z2151⟩,⟨Z3333,(R Z7124 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u16 Z559 16),(R Z4587 u127 127),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u1 Z1672 1),(R Z5356 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2380 126),Z6358,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3595,(R Z7381 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z817 1),(R Z4797 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R Z5571 u127 127),Z1824,Z1824⟩,⟨Z2620,Z6732,Z2620,Z2620⟩,⟨Z3783,(R (R Z7755 u28 28) u108 108),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3862,(R Z7814 u108 108),(R u65 Z19 65)⟩,⟨Z882,Z4838,Z882,Z882⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5607 u96 96) u127 127),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2680,(R Z6804 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4223,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,(R (R Z5121 u84 84) u96 96),Z1113,Z1113⟩,⟨(R u71 Z2021 71),(R Z5752 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6978 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4446 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1381 91),Z5258,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6074,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3427,(R Z7170 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z644,Z4674,Z644,Z644⟩,⟨Z1737,(R Z5395 u90 90),Z1737,Z1737⟩,⟨(R Z2451 u127 127),Z6502,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3649,(R (R Z7562 u108 108) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u27 27),Z4863,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 Z1914 117),(R Z5641 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2790 62),Z6856,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4275 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5150 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2062 120),Z5818,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7020 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4495,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1476,Z5296,Z1476,Z1476⟩,⟨Z2310,Z6139,Z2310,Z2310⟩,⟨Z3501,Z7273,Z3501,Z3501⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4754 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1757,(R Z5514 u96 96),Z1757,Z1757⟩,⟨Z2507,(R Z6594 u116 116),Z2507,Z2507⟩,⟨Z3708,Z7613,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z996 u28 28),(R (R Z5060 u84 84) u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1951,(R Z5671 u127 127),Z1951,Z1951⟩,⟨(R u120 Z2913 120),Z6888,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4371 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1193,(R (R Z5186 u84 84) u127 127),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5862 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3233 u64 64),(R Z7064 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u107 Z526 107),Z4561,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1569,(R (R Z5339 u90 90) u127 127),Z1569,Z1569⟩,⟨Z2348,(R Z6218 u108 108),Z2348,Z2348⟩,⟨Z3548,(R Z7341 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4777,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1797,(R Z5541 u127 127),Z1797,Z1797⟩,⟨Z2581,Z6686,Z2581,Z2581⟩,⟨Z3753,(R Z7716 u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z164,(R Z4161 u84 84),Z164,Z164⟩,⟨Z1079,(R (R Z5082 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5710,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),Z6918,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4416,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5233,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2161,Z6006,Z2161,Z2161⟩,⟨Z3352,(R Z7130 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z575,Z4627,Z575,Z575⟩,⟨(R u65 Z1695 65),(R (R Z5362 u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2391 126),Z6378,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3610,(R Z7491 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z843 65),Z4815,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z5579,Z1828,Z1828⟩,⟨Z2635,Z6741,Z2635,Z2635⟩,⟨Z3799,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R (R Z7792 u108 108) u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4821,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R Z5591 u96 96),Z1833,Z1833⟩,⟨Z2658,(R Z6754 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z182,(R Z4171 u84 84),Z182,Z182⟩,⟨(R Z1097 u30 30),(R Z5103 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1993 7),Z5726,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6926,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4424 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5240 u96 96),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2185 u108 108),Z6026,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3373,(R (R Z7135 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z596 u108 108),(R Z4648 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1704 65),(R Z5368 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2415,Z6398,Z2415,Z2415⟩,⟨Z3616,Z7515,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R Z7832 u116 116),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4847,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R Z5615 u96 96),Z1871,Z1871⟩,⟨(R Z2692 u56 56),(R Z6825 u108 108),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨Z247,Z4247,Z247,Z247⟩,⟨(R Z1125 u118 118),(R Z5128 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2035,Z5768,Z2035,Z2035⟩,⟨Z3071,(R Z6995 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z436,(R Z4462 u96 96),Z436,Z436⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5267 u127 127),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2256,(R Z6094 u116 116),Z2256,Z2256⟩,⟨Z3452,(R Z7184 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z651,(R Z4691 u127 127),Z651,Z651⟩,⟨Z1743,(R (R Z5402 u90 90) u127 127),Z1743,Z1743⟩,⟨(R u16 Z2463 16),(R Z6538 u28 28),(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3665,(R Z7588 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3978 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,Z4883,Z971,Z971⟩,⟨Z1928,Z5655,Z1928,Z1928⟩,⟨Z2843,(R Z6865 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z310 7),(R Z4288 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1161 71),(R Z5165 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z5830,Z2071,Z2071⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7034 u116 116),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4512 u127 127),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1490,Z5305,Z1490,Z1490⟩,⟨Z2323,Z6158,Z2323,Z2323⟩,⟨Z3512,Z7313,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z722 7),(R Z4760 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,Z5521,Z1762,Z1762⟩,⟨(R u121 Z2542 121),(R Z6622 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3725,(R (R Z7650 u28 28) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4046 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5067 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1959,Z5687,Z1959,Z1959⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6893,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4382,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u56 56),(R Z5198 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5958,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7093 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u16 Z547 16),Z4567,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u91 Z1591 91),(R (R Z5345 u90 90) u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u62 Z2360 62),Z6258,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3566,(R (R Z7358 u28 28) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z4787 u90 90),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1814,(R Z5550 u127 127),Z1814,Z1814⟩,⟨Z2596,(R Z6710 u116 116),Z2596,Z2596⟩,⟨Z3760,(R Z7742 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,Z7800,(R u1 Z12 1)⟩,⟨Z864,(R Z4827 u96 96),Z864,Z864⟩,⟨Z1837,(R (R Z5597 u96 96) u127 127),Z1837,Z1837⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6760 u108 108),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4191 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1102 u30 30),(R Z5110 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2007 71),Z5733,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6950,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4431 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1368 91),Z5248,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u107 Z2226 107),Z6034,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3385,(R Z7154 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z602 14),Z4654,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1723,(R Z5375 u90 90),Z1723,Z1723⟩,⟨(R Z2427 u43 43),(R Z6434 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3633,(R Z7535 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R Z7846 u116 116),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z4852,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1897 u53 53),(R Z5630 u96 96),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2764 117),(R Z6841 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z286,(R (R Z4262 u90 90) u96 96),Z286,Z286⟩,⟨Z1129,(R Z5136 u84 84),Z1129,Z1129⟩,⟨(R Z2053 u56 56),Z5774,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7002,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4468 u96 96) u127 127),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1447,Z5275,Z1447,Z1447⟩,⟨Z2260,Z6115,Z2260,Z2260⟩,⟨Z3458,(R Z7236 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z657 14),Z4704,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1750,(R Z5410 u90 90),Z1750,Z1750⟩,⟨Z2488,(R (R Z6554 u28 28) u108 108),Z2488,Z2488⟩,⟨Z3689,(R Z7592 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3987 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,Z4889,Z977,Z977⟩,⟨Z1937,Z5661,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6876 u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4293 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),(R Z5173 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2075 120),Z5841,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3205 126),Z7054,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4531,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R Z1498 u125 125),(R Z5328 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,Z6182,Z2336,Z2336⟩,⟨Z3524,Z7325,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z745 71),(R Z4766 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1787 u43 43),Z5526,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6646 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3733,(R (R Z7693 u28 28) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4139 u84 84) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5074 u84 84) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1971 u118 118),Z5693,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2939 57),(R Z6897 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4394,Z334,Z334⟩,⟨Z1235,(R Z5206 u90 90),Z1235,Z1235⟩,⟨Z2136,Z5978,Z2136,Z2136⟩,⟨Z3323,Z7112,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z553 16),Z4582,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1659,(R Z5352 u90 90),Z1659,Z1659⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6278 u108 108),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3589,Z7377,Z3589,Z3589⟩⟩,⟨⟨(R u16 Z783 16),(R Z4792 u90 90),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1821,Z5566,Z1821,Z1821⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6721 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3778,(R (R Z7752 u28 28) u116 116),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7810 u116 116),(R u1 Z16 1)⟩,⟨Z877,(R Z4832 u96 96),Z877,Z877⟩,⟨Z1848,(R Z5602 u96 96),Z1848,Z1848⟩,⟨Z2674,(R Z6775 u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4211,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1107,(R (R Z5117 u84 84) u96 96),Z1107,Z1107⟩,⟨(R u71 Z2016 71),(R Z5742 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6964,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4442 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1373 91),Z5253,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6062 u28 28),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3422,(R Z7165 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z625,Z4668,Z625,Z625⟩,⟨Z1734,(R (R Z5381 u90 90) u127 127),Z1734,Z1734⟩,⟨(R u107 Z2434 107),(R Z6478 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3644,(R Z7550 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u27 27),Z4860,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1903 117),(R Z5636 u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6847 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4271 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1139 7),(R Z5142 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,(R Z5782 u127 127),Z2058,Z2058⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),Z7016,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u14 Z459 14),Z4491,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1470 u30 30),Z5290,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2266 u43 43),(R Z6130 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3489,Z7258,Z3489,Z3489⟩⟩,⟨⟨Z705,(R Z4732 u127 127),Z705,Z705⟩,⟨Z1754,(R Z5510 u96 96),Z1754,Z1754⟩,⟨(R Z2504 u80 80),Z6582,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3694,(R Z7596 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3997 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R Z4897 u127 127),Z986,Z986⟩,⟨Z1946,Z5666,Z1946,Z1946⟩,⟨(R u120 Z2858 120),Z6884,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4308 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5181 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R Z5852 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3228,Z7060,Z3228,Z3228⟩⟩,⟨⟨(R u91 Z522 91),Z4548,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1553,(R Z5333 u90 90),Z1553,Z1553⟩,⟨(R Z2345 u125 125),Z6198,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3545,Z7336,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),Z4772,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),Z5535,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2573,(R Z6674 u108 108),Z2573,Z2573⟩,⟨Z3741,Z7705,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z161,(R Z4151 u84 84),Z161,Z161⟩,⟨Z1070,(R (R Z5078 u84 84) u90 90),Z1070,Z1070⟩,⟨(R Z1976 u118 118),(R Z5701 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2943 57),Z6910,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4403,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1253 57),Z5224,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2154,Z5994,Z2154,Z2154⟩,⟨Z3337,(R Z7126 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z561,(R Z4588 u127 127),Z561,Z561⟩,⟨(R u65 Z1689 65),(R Z5357 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2382 126),(R Z6362 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3596,(R Z7384 u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4798 u90 90) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,Z5572,Z1825,Z1825⟩,⟨Z2623,(R Z6738 u28 28),Z2623,Z2623⟩,⟨Z3784,(R (R Z7757 u28 28) u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R Z7821 u116 116),(R u65 Z20 65)⟩,⟨Z884,Z4839,Z884,Z884⟩,⟨(R Z1866 u108 108),(R Z5609 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2681,(R Z6808 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4227,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R Z5122 u84 84) u96 96),Z1114,Z1114⟩,⟨(R u71 Z2022 71),Z5761,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6985,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4447 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1384 91),Z5260,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6078,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3428,(R Z7172 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z646 u78 78),Z4675,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1738,(R (R Z5396 u90 90) u127 127),Z1738,Z1738⟩,⟨Z2454,(R Z6518 u108 108),Z2454,Z2454⟩,⟨Z3651,(R Z7563 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z943 u27 27),Z4866,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1919,(R (R Z5642 u96 96) u127 127),Z1919,Z1919⟩,⟨(R u62 Z2792 62),Z6858,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4276 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z5151 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2064 120),Z5821,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7021,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),Z4506,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1478,(R Z5297 u127 127),Z1478,Z1478⟩,⟨Z2316,Z6142,Z2316,Z2316⟩,⟨Z3503,(R Z7274 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4755 u84 84) u96 96),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1758,(R Z5515 u96 96),Z1758,Z1758⟩,⟨(R u57 Z2509 57),Z6602,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,(R Z7614 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5061 u84 84),Z1023,Z1023⟩,⟨Z1952,Z5680,Z1952,Z1952⟩,⟨(R u120 Z2914 120),Z6889,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4372 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1199,(R (R Z5192 u84 84) u127 127),Z1199,Z1199⟩,⟨(R u121 Z2115 121),(R Z5868 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3234 u64 64),Z7084,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4562,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R Z1574 u27 27),(R (R Z5340 u90 90) u96 96),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u62 Z2351 62),(R Z6226 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3550,Z7347,Z3550,Z3550⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4778,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R u107 Z1799 107),Z5543,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2582,(R Z6690 u108 108),Z2582,Z2582⟩,⟨Z3754,(R Z7725 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z165,(R Z4162 u84 84),Z165,Z165⟩,⟨Z1080,(R (R Z5083 u84 84) u90 90),Z1080,Z1080⟩,⟨(R u7 Z1986 7),Z5711,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),Z6920,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4419 u127 127),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5235 u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2162,Z6010,Z2162,Z2162⟩,⟨Z3353,(R Z7131 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z580,Z4631,Z580,Z580⟩,⟨(R u65 Z1698 65),(R Z5363 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z6382,Z2401,Z2401⟩,⟨Z3611,(R Z7499 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z845 65),Z4816,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,(R Z5586 u127 127),Z1829,Z1829⟩,⟨Z2637,Z6743,Z2637,Z2637⟩,⟨Z3800,(R (R Z7765 u28 28) u108 108),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,Z7797,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z4824,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z5592 u96 96),Z1834,Z1834⟩,⟨(R (R Z2660 u116 116) u123 123),Z6756,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z185,(R Z4172 u84 84),Z185,Z185⟩,⟨(R Z1098 u30 30),(R Z5104 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1995 7),Z5730,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z6928 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4427 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5241 u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2186 u108 108),Z6029,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3375,(R Z7141 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4650,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1706,(R Z5371 u90 90),Z1706,Z1706⟩,⟨Z2417,Z6406,Z2417,Z2417⟩,⟨Z3619,(R Z7518 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R Z7835 u116 116),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4848 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1876,(R (R Z5616 u96 96) u127 127),Z1876,Z1876⟩,⟨(R u117 Z2757 117),(R Z6829 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u14 Z267 14),Z4248,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1126 u118 118),(R Z5131 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2041,Z5769,Z2041,Z2041⟩,⟨Z3079,(R Z6996 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z440,(R Z4463 u96 96),Z440,Z440⟩,⟨(R (R u91 Z1393 91) u123 123),Z5269,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2257,Z6102,Z2257,Z2257⟩,⟨Z3454,(R Z7186 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4692 u127 127),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1744,(R Z5403 u90 90),Z1744,Z1744⟩,⟨(R u16 Z2472 16),(R Z6542 u28 28),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3672,(R Z7589 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3979 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,Z4884,Z973,Z973⟩,⟨Z1930,Z5656,Z1930,Z1930⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6867 u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4290 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5170 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2072 120),(R Z5831 u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3200 126),(R Z7043 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z493,Z4515,Z493,Z493⟩,⟨(R Z1495 u125 125),(R Z5306 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2325,(R Z6162 u116 116),Z2325,Z2325⟩,⟨Z3517,(R Z7316 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R Z4761 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,Z5522,Z1763,Z1763⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6626,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3727,Z7668,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4126 u84 84) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z5068 u84 84),Z1051,Z1051⟩,⟨Z1963,Z5688,Z1963,Z1963⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6894,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4383,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),(R Z5200 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5962,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3318,(R Z7097 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z548,Z4568,Z548,Z548⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5346 u90 90) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u62 Z2362 62),Z6262,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3568,(R (R Z7360 u28 28) u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z4788 u90 90),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1818,Z5559,Z1818,Z1818⟩,⟨(R (R Z2607 u116 116) u118 118),Z6713,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3763,(R Z7743 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R Z7801 u116 116),(R u1 Z13 1)⟩,⟨Z866,(R Z4828 u96 96),Z866,Z866⟩,⟨Z1838,(R Z5598 u96 96),Z1838,Z1838⟩,⟨Z2668,Z6767,Z2668,Z2668⟩⟩,⟨⟨(R Z191 u84 84),Z4199,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1103,(R Z5113 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2010 71),Z5736,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2965,(R Z6955 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z386 u80 80),(R Z4432 u96 96),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u91 Z1369 91),Z5250,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u107 Z2228 107),Z6038,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3386,(R Z7156 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u14 Z605 14),Z4655,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1724,(R Z5376 u90 90),Z1724,Z1724⟩,⟨(R u107 Z2428 107),(R Z6442 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3635,(R Z7544 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R (R Z7849 u108 108) u116 116),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4853,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1899,(R (R Z5631 u96 96) u127 127),Z1899,Z1899⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6843 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z289,(R (R Z4263 u90 90) u96 96),Z289,Z289⟩,⟨(R u7 Z1132 7),(R (R Z5137 u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2054 u56 56),Z5777,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7005 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u14 Z452 14),Z4475,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1459,(R Z5276 u127 127),Z1459,Z1459⟩,⟨Z2261,Z6118,Z2261,Z2261⟩,⟨Z3469,(R Z7246 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4707 u127 127),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1751,(R (R Z5411 u90 90) u127 127),Z1751,Z1751⟩,⟨(R Z2501 u108 108),(R (R Z6555 u28 28) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3690,(R (R Z7593 u28 28) u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3988 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,Z4892,Z980,Z980⟩,⟨Z1942,(R Z5662 u127 127),Z1942,Z1942⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6878 u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4295 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5176 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2076 120),(R Z5842 u127 127),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3206 126),Z7057,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4532,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1499 u125 125),(R Z5329 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2339,Z6186,Z2339,Z2339⟩,⟨Z3528,(R Z7328 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4767 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,Z5530,Z1788,Z1788⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6650,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3735,(R (R Z7695 u28 28) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4142 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1058 117),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1973 u118 118),Z5696,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2940 57),Z6898,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4396,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5207 u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,Z5982,Z2140,Z2140⟩,⟨Z3325,(R Z7114 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z555,Z4583,Z555,Z555⟩,⟨(R u1 Z1663 1),(R Z5353 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6286 u116 116),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3591,Z7378,Z3591,Z3591⟩⟩,⟨⟨Z811,(R Z4793 u90 90),Z811,Z811⟩,⟨Z1822,Z5567,Z1822,Z1822⟩,⟨Z2613,(R Z6727 u108 108),Z2613,Z2613⟩,⟨Z3780,(R Z7753 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R Z7812 u108 108),(R u1 Z17 1)⟩,⟨Z879,(R Z4836 u96 96),Z879,Z879⟩,⟨Z1851,(R Z5603 u96 96),Z1851,Z1851⟩,⟨Z2675,(R Z6796 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4212,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R (R Z5119 u84 84) u96 96),Z1108,Z1108⟩,⟨(R u71 Z2018 71),Z5745,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6967 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4443 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1375 91),Z5256,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6070,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3424,(R (R Z7168 u108 108) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z638,(R Z4670 u127 127),Z638,Z638⟩,⟨Z1735,(R Z5390 u90 90),Z1735,Z1735⟩,⟨(R u107 Z2438 107),(R Z6494 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3645,(R Z7559 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,Z4861,Z940,Z940⟩,⟨(R u117 Z1905 117),(R (R Z5637 u96 96) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6852 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z296,(R Z4272 u90 90),Z296,Z296⟩,⟨(R u7 Z1141 7),(R Z5143 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2059 120),(R Z5788 u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7017,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z470,Z4492,Z470,Z470⟩,⟨(R Z1471 u30 30),(R Z5291 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2267 u43 43),Z6134,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3498,(R Z7263 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4751 u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1755,(R Z5511 u96 96),Z1755,Z1755⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z6586 u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3696,(R Z7603 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R Z4903 u127 127),Z989,Z989⟩,⟨Z1949,Z5667,Z1949,Z1949⟩,⟨(R u117 Z2863 117),Z6885,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4311 u90 90) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R (R Z5182 u84 84) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z5855,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3231,Z7061,Z3231,Z3231⟩⟩,⟨⟨(R u107 Z523 107),(R Z4551 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1557,(R Z5334 u90 90),Z1557,Z1557⟩,⟨(R Z2346 u125 125),Z6202,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3546,Z7337,Z3546,Z3546⟩⟩,⟨⟨(R Z754 u80 80),Z4773,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u107 Z1793 107),Z5536,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2576,Z6678,Z2576,Z2576⟩,⟨Z3750,Z7712,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z162,(R Z4152 u84 84),Z162,Z162⟩,⟨Z1076,(R (R Z5080 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1977,(R Z5707 u127 127),Z1977,Z1977⟩,⟨(R u57 Z2944 57),(R Z6913 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4414,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u57 Z1254 57),Z5228,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2157,Z5998,Z2157,Z2157⟩,⟨Z3341,(R Z7128 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z564 16),Z4621,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1692 65),(R Z5358 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2386 126),Z6370,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3606,(R (R Z7393 u108 108) u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z828 1),(R Z4813 u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1826,Z5575,Z1826,Z1826⟩,⟨Z2632,Z6739,Z2632,Z2632⟩,⟨Z3787,(R (R Z7761 u28 28) u116 116),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R Z7823 u108 108),(R u65 Z21 65)⟩,⟨Z887,Z4842,Z887,Z887⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5610 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2682,(R Z6814 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4231,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,(R (R Z5125 u84 84) u96 96),Z1116,Z1116⟩,⟨(R u71 Z2023 71),Z5762,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R Z6988 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4448 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5261,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2253,Z6082,Z2253,Z2253⟩,⟨Z3430,Z7176,Z3430,Z3430⟩⟩,⟨⟨(R Z647 u78 78),Z4676,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1739,(R Z5397 u90 90),Z1739,Z1739⟩,⟨(R u16 Z2458 16),Z6522,(R u16 Z2458 16),(R u16 Z2458 16)⟩,⟨Z3656,(R Z7568 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3895,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z958 91),(R Z4867 u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,(R Z5645 u96 96),Z1924,Z1924⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z6859 u108 108),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4283 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5152 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2067,(R Z5822 u127 127),Z2067,Z2067⟩,⟨(R u62 Z3181 62),(R Z7023 u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4508,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1481,Z5298,Z1481,Z1481⟩,⟨Z2318,Z6146,Z2318,Z2318⟩,⟨Z3505,(R Z7276 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R Z4756 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,(R Z5516 u96 96),Z1759,Z1759⟩,⟨(R u121 Z2535 121),Z6610,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3712,(R Z7616 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R Z5062 u84 84),Z1044,Z1044⟩,⟨Z1954,Z5681,Z1954,Z1954⟩,⟨(R u120 Z2924 120),Z6890,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4374,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1203,(R (R Z5195 u90 90) u96 96),Z1203,Z1203⟩,⟨(R u121 Z2117 121),Z5923,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3235 u64 64),(R Z7085 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4563,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R Z1578 u27 27),(R (R Z5341 u90 90) u96 96),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u62 Z2354 62),Z6238,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3551,(R Z7349 u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),Z4782,(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨(R u107 Z1802 107),Z5544,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2584,(R (R Z6694 u108 108) u116 116),Z2584,Z2584⟩,⟨Z3756,(R (R Z7728 u108 108) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z166,(R Z4166 u84 84),Z166,Z166⟩,⟨Z1082,(R (R Z5086 u84 84) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z5715,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),(R Z6922 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4420 u127 127),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 Z1279 121),(R Z5236 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,(R Z6014 u108 108),Z2171,Z2171⟩,⟨Z3355,(R Z7132 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z586,Z4643,Z586,Z586⟩,⟨(R u65 Z1700 65),(R Z5365 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2404,(R Z6386 u108 108),Z2404,Z2404⟩,⟨Z3612,Z7506,Z3612,Z3612⟩⟩,⟨⟨(R u65 Z847 65),Z4818,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,(R Z5587 u96 96),Z1830,Z1830⟩,⟨Z2651,(R Z6744 u108 108),Z2651,Z2651⟩,⟨Z3811,(R (R Z7768 u28 28) u116 116),Z3811,Z3811⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38934 ok38934)
