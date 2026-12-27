import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s35497 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918817895927611416) (lf 891795195497594902) (lf 155653)) (node (lf 30239321546787) (lf 1026915279751790636) (lf 30239321546787) (lf 30239321546787)) (node (lf 1053955576194228362) (lf 8412670172889455689804) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 9224480056518695862450) (lf 6272523563778688778248) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 684626317392527492) (lf 16644104312) (lf 104465953980478) (lf 684626317392527492)) (node (lf 3288719399) (lf 139650460008506) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 1130514566271811592) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 828755799051681800) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 1117019160754192486) (lf 855775194571587622) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 954868679756480566) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357382577569822) (lf 1103492969715548186) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3408183) (lf 909815095054909452) (lf 3408183) (lf 3408183))) (node (node (lf 156136825323532) (lf 442408) (lf 8191264204709729747014) (lf 156136825323532)) (node (lf 1613893) (lf 1053944574500356154) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 1103492970789290026) (lf 2040037) (lf 2040037)) (node (lf 3514795) (lf 6272631656766815633428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 109960223064104) (lf 738675004505620506) (lf 1204359)) (node (lf 26940786647049) (lf 8633977040986658373676) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849485) (lf 9150593983432754987092) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114783975) (lf 7453151213295266594824) (lf 17114783975) (lf 17114783975))) (node (node (lf 81000834017446539126980612) (lf 954865384644313146) (lf 108862389469254) (lf 81000834017446539126980612)) (node (lf 35737416572945) (lf 126457259802696) (lf 35737416572945) (lf 35737416572945)) (node (lf 135254024700054) (lf 137998104920076) (lf 135254024700054) (lf 135254024700054)) (node (lf 3211535) (lf 7231979435594699227144) (lf 3211535) (lf 3211535))) (node (node (lf 954846693886673028) (lf 116558433779736) (lf 882798991359115306) (lf 954846693886673028)) (node (lf 96111964126363120197550110) (lf 1008918473160097846) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025212065) (lf 138001863934020) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375425) (lf 101164465389580) (lf 3375425) (lf 3375425))) (node (node (lf 14966579351) (lf 128649974431784) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 9150503900445091135552) (lf 125908377247941) (lf 125908377247941)) (node (lf 137454725906602) (lf 134705073340464) (lf 137454725906602) (lf 137454725906602)) (node (lf 3457387) (lf 765693306419363860) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 1105974) (lf 909828290133966874) (lf 2483134469)) (node (lf 129205167038635) (lf 1116987273641672748) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 9150639028225121796196) (lf 13893198023) (lf 13893198023)) (node (lf 2056427) (lf 6125012661583527231496) (lf 2056427) (lf 2056427))) (node (node (lf 1302673) (lf 1144019867797536832) (lf 909817289648767012) (lf 1302673)) (node (lf 65425170161687) (lf 128657088397396) (lf 65425170161687) (lf 65425170161687)) (node (lf 52233044189211) (lf 1103486372243030036) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277083) (lf 720657313635139596) (lf 3277083) (lf 3277083))) (node (node (lf 48929945346057) (lf 9371810764144247308312) (lf 108857557303344) (lf 48929945346057)) (node (lf 1144019321196232862) (lf 1035953265466703926) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15772442787) (lf 1130507971080994852) (lf 15772442787) (lf 15772442787)) (node (lf 3457353) (lf 891789697939456012) (lf 3457353) (lf 3457353))) (node (node (lf 2885984291) (lf 1117002666804314152) (lf 2885984291) (lf 2885984291)) (node (lf 15503794375) (lf 8265060189303468556360) (lf 15503794375) (lf 15503794375)) (node (lf 13503516619794991923246) (lf 1130514569895690302) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408249) (lf 909808494495481876) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 14228217940) (lf 891802896910827556) (lf 73735)) (node (lf 59926672416781) (lf 15033172022) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 1103472077786349576) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 6125057697579801018376) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288473609) (lf 1035944471588290644) (lf 90167336173604) (lf 3288473609)) (node (lf 32439015923739) (lf 136354743648356) (lf 32439015923739) (lf 32439015923739)) (node (lf 794717) (lf 1130511268676403222) (lf 794717) (lf 794717)) (node (lf 3457321) (lf 7305586270103599759372) (lf 3457321) (lf 3457321))) (node (node (lf 828750302635278472) (lf 1116976278525394968) (lf 111063023157322) (lf 828750302635278472)) (node (lf 4765294659) (lf 7527172404258653405242) (lf 4765294659) (lf 4765294659)) (node (lf 65428391780391) (lf 1130507971215212582) (lf 65428391780391) (lf 65428391780391)) (node (lf 3277145) (lf 7010456383720266088468) (lf 3277145) (lf 3277145))) (node (node (lf 15235113123) (lf 11543167020) (lf 15235113123) (lf 15235113123)) (node (lf 13490512009) (lf 1117002666804461640) (lf 13490512009) (lf 13490512009)) (node (lf 111830139851395718072385586) (lf 1130525565549002822) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3383707) (lf 828753600967917590) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 1026904286984699928) (lf 999881586957287446) (lf 155659)) (node (lf 88859811084653856798556166) (lf 7822257251347178405932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710789) (lf 9371900864724097204300) (lf 59928551710789) (lf 59928551710789)) (node (lf 2040053) (lf 7305541231908302716936) (lf 2040053) (lf 2040053))) (node (node (lf 900803498022609030) (lf 105562444922934) (lf 12349341784) (lf 900803498022609030)) (node (lf 4228243499) (lf 12885639232) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 137997836992520) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 765686709349597192) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 837753097467265048) (lf 909818390100131878) (lf 7748434236364146507923)) (node (lf 105565801365676) (lf 1053947873035026486) (lf 105565801365676) (lf 105565801365676)) (node (lf 140202833862863) (lf 134701181567012) (lf 140202833862863) (lf 140202833862863)) (node (lf 3359035) (lf 7453223273088327909388) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 13690830888) (lf 999907976310145094) (lf 6375596059)) (node (lf 55531042086981) (lf 9371981919621785370682) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925227) (lf 1130525563669954602) (lf 1925227) (lf 1925227)) (node (lf 3424613) (lf 738671708655091732) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 126452897726504) (lf 828753601236353050) (lf 1335435)) (node (lf 1333091880732491784) (lf 8633995055385167888428) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 121509793800333) (lf 9150611997831264501844) (lf 121509793800333) (lf 121509793800333)) (node (lf 1693419988264583256) (lf 720658412878348296) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 774698310208405636) (lf 1008908580441292858) (lf 828753601907441700) (lf 774698310208405636)) (node (lf 11215908654132681310224) (lf 116561923440716) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769429) (lf 1130512367516958732) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 7305793433487435923464) (lf 3326223) (lf 3326223))) (node (node (lf 30238650343447) (lf 126454038577176) (lf 104465953177648) (lf 30238650343447)) (node (lf 106115691405487) (lf 1026937269984591926) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859683) (lf 16442982488) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 999876089398820876) (lf 3522881) (lf 3522881))) (node (node (lf 106113677861009) (lf 1008908577555300392) (lf 106113677861009) (lf 106113677861009)) (node (lf 7822338331541218279556) (lf 8634031095177303195712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742821) (lf 138001461477438) (lf 7315742821) (lf 7315742821)) (node (lf 3285391) (lf 81369766428692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 12482723851) (lf 855768597501820954) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 9150593961442522431532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695949) (lf 16845283376) (lf 1695949) (lf 1695949)) (node (lf 893021) (lf 7305604282303086018568) (lf 893021) (lf 893021))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 909828290805055524) (lf 1433739)) (node (lf 11437512780695877238806) (lf 15301640282) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 1130512368053829652) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473693) (lf 666609713886167052) (lf 3473693) (lf 3473693))) (node (node (lf 84122774184073) (lf 8265042148516679974936) (lf 122052099637296) (lf 84122774184073)) (node (lf 175926223028272) (lf 1117021358502264886) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604257418382426180) (lf 134701180977188) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244363) (lf 999876089399148556) (lf 3244363) (lf 3244363))) (node (node (lf 6644097059) (lf 1026932871938015272) (lf 6644097059) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 9150503904843137646664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 958547) (lf 138001460871230) (lf 958547) (lf 958547)) (node (lf 3506553) (lf 7453178242589612261398) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122439) (lf 15033491552) (lf 101166211137574) (lf 1122439)) (node (lf 11068532859376786243596) (lf 16643981366) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1745107) (lf 1130496974085505032) (lf 1745107) (lf 1745107)) (node (lf 14093884496544365527102) (lf 7231862342004387381256) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805715081) (lf 123154631229530) (lf 882796790993518630) (lf 10805715081)) (node (lf 11585104749883086422042) (lf 139653412798566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305045) (lf 1130525562327777302) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 6051225687487578062860) (lf 3244331) (lf 3244331))) (node (node (lf 6107389979) (lf 11543085096) (lf 7305793463174249873470) (lf 6107389979)) (node (lf 5570650179) (lf 8412616119798322495546) (lf 5570650179) (lf 5570650179)) (node (lf 13208400238163494748198) (lf 1103492970520854566) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440987) (lf 738678309751390228) (lf 3440987) (lf 3440987))) (node (node (lf 55528088969251) (lf 112161729380396) (lf 55528088969251) (lf 55528088969251)) (node (lf 1663051) (lf 8634085142770878251080) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 1130525565817438282) (lf 2007251) (lf 2007251)) (node (lf 3506559) (lf 765694403246637078) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548883) (lf 94560953106439) (lf 101165808435226) (lf 548883)) (node (lf 95668720124038) (lf 9371783753541599313964) (lf 95668720124038) (lf 95668720124038)) (node (lf 12249124504285601153092) (lf 8486529206778466173004) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523817079) (lf 5534689829625983565832) (lf 8523817079) (lf 8523817079))) (node (node (lf 352267) (lf 116557561364534) (lf 104464342777918) (lf 352267)) (node (lf 7449600047) (lf 128655746220096) (lf 7449600047) (lf 7449600047)) (node (lf 14967005335) (lf 1130484879725854732) (lf 14967005335) (lf 14967005335)) (node (lf 3260681) (lf 909801896485978120) (lf 3260681) (lf 3260681))) (node (node (lf 5704458261) (lf 7822194189957278826520) (lf 891806189405732906) (lf 5704458261)) (node (lf 69823350956091) (lf 1008916274136809526) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621381278) (lf 138000119103530) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3506491) (lf 7305658327697637818380) (lf 3506491) (lf 3506491))) (node (node (lf 10805829787) (lf 15301640232) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 900825484630753344) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076801067) (lf 138001460478000) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359079) (lf 7231871355800711905300) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 136348502523944) (lf 828755800259641370) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 8412670155297269645356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 9372062998708729348180) (lf 6375989323) (lf 6375989323)) (node (lf 16712130745) (lf 828744803935240200) (lf 16712130745) (lf 16712130745))) (node (node (lf 918828891447050372) (lf 1144016568994218042) (lf 747687704002871332) (lf 918828891447050372)) (node (lf 3691405331) (lf 126457528238156) (lf 3691405331) (lf 3691405331)) (node (lf 66526426865689) (lf 1130525561656688652) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 7453376393276635529224) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856673923078) (lf 837753097467379736) (lf 12348932144) (lf 10256632915856673923078)) (node (lf 140200686117023) (lf 1144030862041055286) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504023779) (lf 1103473179177041956) (lf 15504023779) (lf 15504023779)) (node (lf 3260741) (lf 909828289194442764) (lf 3260741) (lf 3260741))) (node (node (lf 864779649745617040) (lf 1144016568389681192) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 138002266783818) (lf 7315693613) (lf 7315693613)) (node (lf 3359091) (lf 7453340371076686266388) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221568645) (lf 12886040640) (lf 7453376403172240179226) (lf 13221568645)) (node (lf 1417261) (lf 9371972904725949218860) (lf 1417261) (lf 1417261)) (node (lf 1679561) (lf 1103458883646619656) (lf 1679561) (lf 1679561)) (node (lf 2007261) (lf 747685508200841224) (lf 2007261) (lf 2007261))) (node (node (lf 1695879) (lf 1144024265844047944) (lf 7453340379872779288612) (lf 1695879)) (node (lf 12886417560) (lf 17046683738) (lf 12886417560) (lf 12886417560)) (node (lf 104576584816600607743361050) (lf 1130488178931875862) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162407) (lf 7305577262904345001996) (lf 3162407) (lf 3162407))) (node (node (lf 101715094462601) (lf 9371846792941266337816) (lf 909831590682116158) (lf 101715094462601)) (node (lf 106115691389089) (lf 7527136375461634375738) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134604257418382180388) (lf 1130496976098770982) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457357) (lf 675621311187435540) (lf 3457357) (lf 3457357))) (node (node (lf 11208532131) (lf 128649974726696) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 8486457146985404858440) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 134703328460868) (lf 974931) (lf 974931)) (node (lf 3375485) (lf 891800697216483350) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 15301640203) (lf 91270203244582) (lf 1122313)) (node (lf 103915460010125) (lf 112162668904506) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 138001058430984) (lf 1728659) (lf 1728659)) (node (lf 1148555360443547838) (lf 738665113061720072) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1543675923) (lf 136348770959450) (lf 855785095410728998) (lf 1543675923)) (node (lf 103916399583387) (lf 900822184887795766) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 1130493676758532122) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 7010456379322219577356) (lf 3391789) (lf 3391789))) (node (node (lf 86871821664394) (lf 954857684640038952) (lf 999903577189843006) (lf 86871821664394)) (node (lf 14161584323) (lf 9371846811632964010042) (lf 14161584323) (lf 14161584323)) (node (lf 16577781959) (lf 1130525563401519142) (lf 16577781959) (lf 16577781959)) (node (lf 3244383) (lf 101165808386068) (lf 3244383) (lf 3244383))) (node (node (lf 125905692565637) (lf 125355869110316) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 8634103157169387765832) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 138003608223832) (lf 2023635) (lf 2023635)) (node (lf 105562444922887) (lf 909809593067372566) (lf 105562444922887) (lf 105562444922887))))) (node (node (node (node (lf 1138821) (lf 1105960) (lf 909815095994433562) (lf 1138821)) (node (lf 1035923583015338118) (lf 900814489514475564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980293) (lf 9371981929517390020684) (lf 13758980293) (lf 13758980293)) (node (lf 8523800631) (lf 666607514862911496) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400971) (lf 125351036895243) (lf 999906880153960516) (lf 1400971)) (node (lf 104465350082726) (lf 116561655005256) (lf 104465350082726) (lf 104465350082726)) (node (lf 16577519767) (lf 747674511809495052) (lf 16577519767) (lf 16577519767)) (node (lf 3195149) (lf 891813890416492552) (lf 3195149) (lf 3195149))) (node (node (lf 117108257235077) (lf 102264782405656) (lf 101166478983210) (lf 117108257235077)) (node (lf 69823350956063) (lf 1117002666804314166) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818524) (lf 16443179168) (lf 193520556818524) (lf 193520556818524)) (node (lf 3244351) (lf 828755799320117260) (lf 3244351) (lf 3244351))) (node (node (lf 10671579287) (lf 17046683688) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 9371846814931498893376) (lf 117111747322053) (lf 117111747322053)) (node (lf 109412288176133265261412394) (lf 134703730999344) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539303) (lf 747678909386244116) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1409359877) (lf 11543863340) (lf 909811792090628122) (lf 1409359877)) (node (lf 102816082665643) (lf 9371900847131911159852) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449862223) (lf 1117021358502264922) (lf 7449862223) (lf 7449862223)) (node (lf 1007723) (lf 7453160220494521352200) (lf 1007723) (lf 1007723))) (node (node (lf 647199) (lf 105562445135936) (lf 765702102512386084) (lf 647199)) (node (lf 34638307680295) (lf 14227816532) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426767385) (lf 1130496974890811412) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326231) (lf 999873890375893000) (lf 3326231) (lf 3326231))) (node (node (lf 711652314142883974) (lf 1143997876691976216) (lf 891820483057057840) (lf 711652314142883974)) (node (lf 1144019871287689390) (lf 139646433181750) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15772475619) (lf 137999715532836) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 855760900920426508) (lf 3227975) (lf 3227975))) (node (node (lf 8265006124671624741008) (lf 954873077803057192) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217785703672605851654) (lf 9371999937318829768768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833839) (lf 16845832302) (lf 61030076833839) (lf 61030076833839)) (node (lf 3506547) (lf 882786896731209748) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074183301) (lf 13690830859) (lf 84669778034714) (lf 11074183301)) (node (lf 24741897609229) (lf 13422362678) (lf 24741897609229) (lf 24741897609229)) (node (lf 1843401) (lf 1130485978969063432) (lf 1843401) (lf 1843401)) (node (lf 2089087) (lf 891800696276959240) (lf 2089087) (lf 2089087))) (node (node (lf 7600842271574581133446) (lf 116557292978260) (lf 7453376408669798318116) (lf 7600842271574581133446)) (node (lf 136352328261784) (lf 136354475212896) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241869901) (lf 1130496975025029142) (lf 6241869901) (lf 6241869901)) (node (lf 3309863) (lf 666609718046916620) (lf 3309863) (lf 3309863))) (node (node (lf 101715631349897) (lf 8634031073187070640152) (lf 107764488454212) (lf 101715631349897)) (node (lf 106115624304800) (lf 8486367067296275890234) (lf 106115624304800) (lf 106115624304800)) (node (lf 1099004218327990436) (lf 134702523793446) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3424597) (lf 7453160227091591118868) (lf 3424597) (lf 3424597))) (node (node (lf 11476983971) (lf 1144039658134208552) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 1008916274136957000) (lf 13490512069) (lf 13490512069)) (node (lf 1007667) (lf 138001863524420) (lf 1007667) (lf 1007667)) (node (lf 3473789) (lf 738672805482364950) (lf 3473789) (lf 3473789)))) (node (node (node (lf 79791760533807327459983364) (lf 15704342535) (lf 93469226500138) (lf 79791760533807327459983364)) (node (lf 846771849111306380) (lf 125356808634426) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933972254741) (lf 1130511267736879112) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195139) (lf 7305658325498614562824) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 1035951068658057312) (lf 101166210547750) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 1035930175722176566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451407) (lf 138001058578458) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211569) (lf 101165808320524) (lf 3211569) (lf 3211569))) (node (node (lf 1812111373) (lf 1035922479140667432) (lf 891820485741428804) (lf 1812111373)) (node (lf 15235342531) (lf 8412670162993851039802) (lf 15235342531) (lf 15235342531)) (node (lf 16711999717) (lf 138001058709546) (lf 16711999717) (lf 16711999717)) (node (lf 3375457) (lf 909815095591780372) (lf 3375457) (lf 3375457))) (node (node (lf 125355399856260) (lf 139649520484396) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 9371981927318366765128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 5460866824533992112136) (lf 2056371) (lf 2056371)) (node (lf 10201686040) (lf 855766398478565398) (lf 10201686040) (lf 10201686040)))))) (node (node (node (node (node (lf 286725) (lf 954846692946640920) (lf 909809594007109654) (lf 286725)) (node (lf 56628540153895) (lf 1053936877918666796) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053954476615417994) (lf 8486457149184428113996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 991349) (lf 630578717843881992) (lf 991349) (lf 991349))) (node (node (lf 7379382255801213173892) (lf 16643981323) (lf 107764488863812) (lf 7379382255801213173892)) (node (lf 4228259887) (lf 109964048269376) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 134699301928968) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 7231889363602151653384) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 1117021359777448042) (lf 7305793449980110340134) (lf 14161207443)) (node (lf 12953559227) (lf 105559156588598) (lf 12953559227) (lf 12953559227)) (node (lf 15101321423) (lf 1130514567479771162) (lf 15101321423) (lf 15101321423)) (node (lf 3424567) (lf 87970326183948) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 12482723880) (lf 909835983762571334) (lf 1302559)) (node (lf 46734412161093) (lf 1144016568389943354) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876169) (lf 1130514568553513002) (lf 1876169) (lf 1876169)) (node (lf 3539297) (lf 738671705970737172) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335431) (lf 112159246352424) (lf 828752501724708890) (lf 1335431)) (node (lf 1333091880732508196) (lf 9150485875051465343020) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14832738501) (lf 9371954912317672259668) (lf 14832738501) (lf 14832738501)) (node (lf 2089207) (lf 666607517547266056) (lf 2089207) (lf 2089207))) (node (node (lf 95117487743109) (lf 102263641817146) (lf 111061412544586) (lf 95117487743109)) (node (lf 91880723694654925561987088) (lf 128656283091016) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135254830006422) (lf 101164465954828) (lf 135254830006422) (lf 135254830006422)) (node (lf 3244303) (lf 7305766411889671651336) (lf 3244303) (lf 3244303))) (node (node (lf 116558232961156) (lf 10201284632) (lf 891806190613872682) (lf 116558232961156)) (node (lf 96114251527134608856825886) (lf 1026932871938015286) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321377) (lf 138001998151750) (lf 15101321377) (lf 15101321377)) (node (lf 3408193) (lf 891789696731316236) (lf 3408193) (lf 3408193))) (node (node (lf 14966841503) (lf 136347495350312) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 954868680159297600) (lf 117111747289221) (lf 117111747289221)) (node (lf 137454725709994) (lf 138003608223792) (lf 137454725709994) (lf 137454725709994)) (node (lf 3506539) (lf 882786895388868628) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630618117) (lf 442379) (lf 101165405241370) (lf 4630618117)) (node (lf 129205167055019) (lf 8412724198492798189612) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972619) (lf 9372063010803357253738) (lf 14966972619) (lf 14966972619)) (node (lf 2056379) (lf 693629112627183624) (lf 2056379) (lf 2056379))) (node (node (lf 1433745) (lf 954873081225707592) (lf 90165859450916) (lf 1433745)) (node (lf 11437260579116744491030) (lf 136353669906516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 51133398212635) (lf 1130507970007253012) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375389) (lf 6051198665889813790732) (lf 3375389) (lf 3375389))) (node (node (lf 48929945329673) (lf 7527172385566955733016) (lf 999907975236206640) (lf 48929945329673)) (node (lf 1581121) (lf 1053967664244621366) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 1103489671851704356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490121) (lf 8191246158425383026700) (lf 3490121) (lf 3490121))) (node (node (lf 3422855203) (lf 954875276826345512) (lf 3422855203) (lf 3422855203)) (node (lf 13893165251) (lf 8412634141893413404744) (lf 13893165251) (lf 13893165251)) (node (lf 13503584176538449985582) (lf 134702925807678) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3424633) (lf 999880487445659668) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 737291) (lf 909817295420342308) (lf 188423)) (node (lf 59926403915789) (lf 15301640246) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107603027) (lf 1130493675550572552) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902529118) (lf 6272631650169745866760) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9731940489) (lf 1053958868151468043) (lf 828755801064947750) (lf 9731940489)) (node (lf 11585104751532957909034) (lf 139653278580836) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820749) (lf 1130512368188047382) (lf 6241820749) (lf 6241820749)) (node (lf 3522857) (lf 7453160222693544607756) (lf 3522857) (lf 3522857))) (node (node (lf 828750302635262088) (lf 9150593950447406153752) (lf 111063023337546) (lf 828750302635262088)) (node (lf 5033730115) (lf 7822320309438543102010) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 1103489671985922086) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342681) (lf 7231817312605183361044) (lf 3342681) (lf 3342681))) (node (node (lf 8338730055520019054755) (lf 102266124582956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646789) (lf 1144024264971337800) (lf 1646789) (lf 1646789)) (node (lf 2023669) (lf 138001997742150) (lf 2023669) (lf 2023669)) (node (lf 3408255) (lf 7305658333195195957270) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286731) (lf 1035911486239457304) (lf 82470754779158) (lf 286731)) (node (lf 88859811120685952419553286) (lf 837764094731173932) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 1117004865827717196) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007269) (lf 7453115184498247565320) (lf 2007269) (lf 2007269))) (node (node (lf 1138699) (lf 109960223064118) (lf 122058140024926) (lf 1138699)) (node (lf 7449468971) (lf 123158187999296) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 666609718516678668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 101164196954120) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 1116976278524985368) (lf 999890383050309670) (lf 1220629)) (node (lf 1564735) (lf 1116998268757737526) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 137999716450340) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391803) (lf 738667310608580620) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 14227767336) (lf 999910174259609674) (lf 4228112407)) (node (lf 97926090784102505085681668) (lf 9371999934020294885434) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030211084363) (lf 138000118693930) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457381) (lf 6272640663966070390804) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 126450682626059) (lf 7453232287984164061210) (lf 1597579)) (node (lf 1400875) (lf 9150503889449974857772) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 9371972926716181774420) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161204) (lf 6051207670890045292552) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 918813498284261508) (lf 1053944574500093963) (lf 7231871364596804927524) (lf 918813498284261508)) (node (lf 1466419) (lf 13690945612) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1130514566540247052) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277077) (lf 882780299661443080) (lf 3277077) (lf 3277077))) (node (node (lf 84022336846697872777953286) (lf 128653061865496) (lf 108863999754288) (lf 84022336846697872777953286)) (node (lf 106115691405471) (lf 1035944469373550646) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 16845635672) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 855785093665898508) (lf 3547567) (lf 3547567))) (node (node (lf 123705863905425) (lf 1035930175722176552) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412634141899923931268) (lf 9150539929242110165056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742797) (lf 134703329247300) (lf 7315742797) (lf 7315742797)) (node (lf 3309935) (lf 855785094202769428) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 12483387450) (lf 8191210137324945391642) (lf 9463472261)) (node (lf 8633913991695816810634) (lf 8486529189186280128556) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1695945) (lf 138001460928574) (lf 1695945) (lf 1695945)) (node (lf 1711434936395595868) (lf 7453178234893030866952) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1695883) (lf 1026930675532202056) (lf 101166076330020) (lf 1695883)) (node (lf 11437512784544503480342) (lf 15435874394) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357961290) (lf 134700107235348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3490077) (lf 828743704692031500) (lf 3490077) (lf 3490077))) (node (node (lf 101715094462613) (lf 8412616101106624823320) (lf 7382695984) (lf 101715094462613)) (node (lf 21475369008) (lf 1144042956669141046) (lf 21475369008) (lf 21475369008)) (node (lf 13134604257418382426148) (lf 1103503965503078436) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3293515) (lf 76973196640268) (lf 3293515) (lf 3293515))) (node (node (lf 3422904355) (lf 1117004865827602472) (lf 3422904355) (lf 3422904355)) (node (lf 1646665) (lf 954873078205808712) (lf 1646665) (lf 1646665)) (node (lf 958515) (lf 1103490773510832196) (lf 958515) (lf 958515)) (node (lf 3539321) (lf 693636811892932630) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1237127) (lf 15033171979) (lf 882796797167697958) (lf 1237127)) (node (lf 103915460059301) (lf 17046683702) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916739) (lf 134699301601288) (lf 14295916739) (lf 14295916739)) (node (lf 140204310257855) (lf 7305649318299359805448) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1187977) (lf 125351037190155) (lf 891803990382477350) (lf 1187977)) (node (lf 105016045559987) (lf 136355146301546) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101305037) (lf 137998776516630) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 6272586616372495335436) (lf 3260715) (lf 3260715))) (node (node (lf 50031738740763) (lf 837764092583575592) (lf 882809986475393086) (lf 50031738740763)) (node (lf 6644392003) (lf 8486403096093294919738) (lf 6644392003) (lf 6644392003)) (node (lf 13208400242012120989734) (lf 1130514568285077542) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473755) (lf 747685509006147604) (lf 3473755) (lf 3473755))) (node (node (lf 55528357437477) (lf 116559775957036) (lf 55528357437477) (lf 55528357437477)) (node (lf 50033081294923) (lf 9150593976835685220424) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007219) (lf 111058527043658) (lf 2007219) (lf 2007219)) (node (lf 3539327) (lf 7453250300183650320406) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548899) (lf 94567060045864) (lf 855771900465889306) (lf 548899)) (node (lf 1035923583015338118) (lf 7527136367765052981292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153036) (lf 8634103159368411021388) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8121147495) (lf 720657313366704136) (lf 8121147495) (lf 8121147495))) (node (node (lf 614411) (lf 9328869430) (lf 891820489096872004) (lf 614411)) (node (lf 11745452199) (lf 136352327729216) (lf 11745452199) (lf 11745452199)) (node (lf 14161600663) (lf 134700912967692) (lf 14161600663) (lf 14161600663)) (node (lf 3293449) (lf 74772696662024) (lf 3293449) (lf 3293449))) (node (node (lf 5704425477) (lf 8264916047727113371672) (lf 909820588183650346) (lf 5704425477)) (node (lf 35738356211759) (lf 1026930672914726966) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 16442982448) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 7453232280287582666764) (lf 3522875) (lf 3522875))) (node (node (lf 10805829783) (lf 15435874344) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 8265042170506912530496) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 134703328297008) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 7305658332095684329492) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7158066364012550996100) (lf 136348770959400) (lf 7010528444612839030810) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 8486457131592242069548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449731147) (lf 1117018059967332442) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437688) (lf 7010438362724686807048) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 253969) (lf 1144016569262653498) (lf 828755800930730020) (lf 253969)) (node (lf 12550824099) (lf 128656551526476) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769417) (lf 137998105427980) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 891787498916200456) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856606773254) (lf 864774695634255896) (lf 891817184522125360) (lf 10256632915856606773254)) (node (lf 140200551866543) (lf 125351037190198) (lf 140200551866543) (lf 140200551866543)) (node (lf 15772459235) (lf 1130494776941264932) (lf 15772459235) (lf 15772459235)) (node (lf 3342661) (lf 101164465717260) (lf 3342661) (lf 3342661))) (node (node (lf 1008894837821472912) (lf 1026926274868150312) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56629748359235) (lf 8486529200181396406336) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315497005) (lf 16443179096) (lf 7315497005) (lf 7315497005)) (node (lf 3391859) (lf 855765298966937620) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000375941) (lf 13422878792) (lf 891797394520850458) (lf 10000375941)) (node (lf 26941055131685) (lf 9371999926323713490988) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843405) (lf 1130480481410842632) (lf 1843405) (lf 1843405)) (node (lf 2007229) (lf 87970057420808) (lf 2007229) (lf 2007229))) (node (node (lf 1433759) (lf 1026932871938015243) (lf 855774095059959844) (lf 1433759)) (node (lf 16644571321) (lf 125359358771296) (lf 16644571321) (lf 16644571321)) (node (lf 1810525) (lf 137999447932950) (lf 1810525) (lf 1810525)) (node (lf 3211559) (lf 7453151215494289850380) (lf 3211559) (lf 3211559))) (node (node (lf 88520954912905) (lf 7822338305145354944536) (lf 104465953390654) (lf 88520954912905)) (node (lf 106115557171361) (lf 7822284280641524072506) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789637) (lf 134701314867238) (lf 15369789637) (lf 15369789637)) (node (lf 3490125) (lf 828744804740546580) (lf 3490125) (lf 3490125))) (node (node (lf 11476967587) (lf 136347495645224) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 8634031099575349706824) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 138001863344196) (lf 974899) (lf 974899)) (node (lf 3391869) (lf 909815095725998102) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40134926016521) (lf 15301959780) (lf 91270203424806) (lf 40134926016521)) (node (lf 103365704237220) (lf 116560715481146) (lf 103365704237220) (lf 103365704237220)) (node (lf 1744981) (lf 1103486371437723656) (lf 1744981) (lf 1744981)) (node (lf 140204511576254) (lf 828753600028393480) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1812111379) (lf 139646433181703) (lf 882806693175001126) (lf 1812111379)) (node (lf 105015911276715) (lf 954865381221548086) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034767) (lf 1130494776270176282) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457325) (lf 7453178237092054122508) (lf 3457325) (lf 3457325))) (node (node (lf 102265185853578) (lf 94564040146984) (lf 999903578263633982) (lf 102265185853578)) (node (lf 15235326147) (lf 8633995063081749282874) (lf 15235326147) (lf 15235326147)) (node (lf 15503777959) (lf 137999850258470) (lf 15503777959) (lf 15503777959)) (node (lf 3277151) (lf 855771900063236116) (lf 3277151) (lf 3277151))) (node (node (lf 94569074278532) (lf 126455380754476) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 9150611991234194735176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 16442572888) (lf 2023603) (lf 2023603)) (node (lf 116557561364487) (lf 82469278056470) (lf 116557561364487) (lf 116557561364487))))) (node (node (node (node (lf 1204357) (lf 327691) (lf 87971265708058) (lf 1204357)) (node (lf 26940786663461) (lf 8265042159511796252716) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832738507) (lf 9150639015030982262860) (lf 14832738507) (lf 14832738507)) (node (lf 7986798647) (lf 7010429355525432049672) (lf 7986798647) (lf 7986798647))) (node (node (lf 1663115) (lf 136348502523958) (lf 909835987118014534) (lf 1663115)) (node (lf 35737416622121) (lf 13422510152) (lf 35737416622121) (lf 35737416622121)) (node (lf 135254830104774) (lf 1130494775330652172) (lf 135254830104774) (lf 135254830104774)) (node (lf 3244301) (lf 909828288926007304) (lf 3244301) (lf 3244301))) (node (node (lf 83572884127876) (lf 105563317338136) (lf 7453340383171314171946) (lf 83572884127876)) (node (lf 34638576148527) (lf 1144024264971190326) (lf 34638576148527) (lf 34638576148527)) (node (lf 193520556818520) (lf 16845832352) (lf 193520556818520) (lf 193520556818520)) (node (lf 3277119) (lf 7305676342096147333132) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 102258474139688) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 7822338327135587500096) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288167125515646877738) (lf 138002265882672) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359083) (lf 765693303735009300) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 837764092583575559) (lf 84668301312026) (lf 2483101701)) (node (lf 129204361732267) (lf 1008900880974168108) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695947) (lf 1144042956669141082) (lf 1695947) (lf 1695947)) (node (lf 1007707) (lf 675614716802023432) (lf 1007707) (lf 1007707))) (node (node (lf 81605370723245044590002182) (lf 1008911878976176192) (lf 101166076002340) (lf 81605370723245044590002182)) (node (lf 34638307680279) (lf 123159530176596) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691792317210304249880) (lf 137998641790996) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3424537) (lf 74774173384712) (lf 3424537) (lf 3424537))) (node (node (lf 1253401) (lf 7084387477402337886232) (lf 909834881834975280) (lf 1253401)) (node (lf 1144019871287689374) (lf 1026943867054456886) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15504007363) (lf 134702523777060) (lf 15504007363) (lf 15504007363)) (node (lf 3260743) (lf 7305793435686459179020) (lf 3260743) (lf 3260743))) (node (node (lf 1008911880453030032) (lf 109957203165224) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12027736542807803314182) (lf 9372062987713613070400) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438324303) (lf 1130511271360757822) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539315) (lf 882786898207604756) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221666949) (lf 13691347020) (lf 747687708834709540) (lf 13221666949)) (node (lf 59926403964965) (lf 13690830902) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646737) (lf 1130488177992351752) (lf 1646737) (lf 1646737)) (node (lf 69826975227999) (lf 909815094786473992) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1187857) (lf 116557561413716) (lf 891802892078989348) (lf 1187857)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (node (lf 761947) (lf 137998776008726) (lf 761947) (lf 761947)) (node (lf 3326247) (lf 6051207673089068548108) (lf 3326247) (lf 3326247))) (node (node (lf 720660063086346376) (lf 9150539907251877609496) (lf 108863999901766) (lf 720660063086346376)) (node (lf 106115624272032) (lf 8633941019886220738618) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892455) (lf 101166210834470) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 675621313871790100) (lf 3473749) (lf 3473749))) (node (node (lf 12013854883) (lf 1053968763756265512) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 1026930672914874440) (lf 13490512069) (lf 13490512069)) (node (lf 811091) (lf 1130514570432561222) (lf 811091) (lf 811091)) (node (lf 3506557) (lf 7305649325995941199894) (lf 3506557) (lf 3506557)))) (node (node (node (lf 79791760605864921497911300) (lf 15704342539) (lf 108862389141552) (lf 79791760605864921497911300)) (node (lf 103365704188044) (lf 126456320278586) (lf 103365704188044) (lf 103365704188044)) (node (lf 102762974726248130400632900) (lf 1103490769484300296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3219847) (lf 7453232278088559411208) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 1117015861950873696) (lf 999900283486847014) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 1053944574500094006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451359) (lf 1130507970409906202) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244337) (lf 855771899526365196) (lf 3244337) (lf 3244337))) (node (node (lf 156136825372692) (lf 1053936877918584872) (lf 999906875724726340) (lf 156136825372692)) (node (lf 14161633475) (lf 8634031091878768312378) (lf 14161633475) (lf 14161633475)) (node (lf 2040039) (lf 1130507971483648042) (lf 2040039) (lf 2040039)) (node (lf 3408225) (lf 87970863054868) (lf 3408225) (lf 3408225))) (node (node (lf 1026915284114751620) (lf 837764092583657516) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129206375243971) (lf 9150639012831959007304) (lf 129206375243971) (lf 129206375243971)) (node (lf 1859795) (lf 720652915320127496) (lf 1859795) (lf 1859795)) (node (lf 83571943850008) (lf 8191210135125922136086) (lf 83571943850008) (lf 83571943850008)))))) (node (node (node (node (node (lf 548869) (lf 83571944144920) (lf 8191264178321450680342) (lf 548869)) (node (lf 56628540203047) (lf 1144008871808253996) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 8634031101774372962380) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 958565) (lf 828739306377019400) (lf 958565) (lf 958565))) (node (node (lf 900799099506311300) (lf 16644137080) (lf 108864000491590) (lf 900799099506311300)) (node (lf 7449485359) (lf 112163071557696) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364932) (lf 137997836812296) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3449251) (lf 7305676339897124077576) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 1144050654123114616) (lf 882796792335859750) (lf 12013756563)) (node (lf 12685107373) (lf 1026926274868150326) (lf 12685107373) (lf 12685107373)) (node (lf 17114603743) (lf 1130525562596212762) (lf 17114603743) (lf 17114603743)) (node (lf 3473719) (lf 828752500785184780) (lf 3473719) (lf 3473719))) (node (node (lf 2080595991) (lf 12885426216) (lf 999907975236354118) (lf 2080595991)) (node (lf 55530505183301) (lf 9371972912422530613306) (lf 55530505183301) (lf 55530505183301)) (node (lf 2040009) (lf 134701583630378) (lf 2040009) (lf 2040009)) (node (lf 3375461) (lf 7231862348601457147924) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597575) (lf 116557292929064) (lf 7305649328194964455450) (lf 1597575)) (node (lf 1333088032240467976) (lf 9371846803936382615596) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13758931085) (lf 8486529211176512684116) (lf 13758931085) (lf 13758931085)) (node (lf 2023655) (lf 8191020976244990836744) (lf 2023655) (lf 2023655))) (node (node (lf 112711552868493) (lf 102260621656075) (lf 999910178688843850) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 136352864600136) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1108007568218308758) (lf 134702523580428) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3260687) (lf 7453340364479616499720) (lf 3260687) (lf 3260687))) (node (node (lf 116558434312324) (lf 123155503644696) (lf 909820589123387434) (lf 116558434312324)) (node (lf 96114251527134608588390430) (lf 1117004865827602486) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101304993) (lf 134703731703882) (lf 15101304993) (lf 15101304993)) (node (lf 3440961) (lf 909804095509233676) (lf 3440961) (lf 3440961))) (node (node (lf 106113677910169) (lf 139646432886824) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377182341) (lf 8265096213702441074752) (lf 125908377182341) (lf 125908377182341)) (node (lf 1126029114627145898) (lf 16845226032) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3539307) (lf 891794094777827348) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483200005) (lf 1138742) (lf 7231979445490303877146) (lf 2483200005)) (node (lf 129205167022243) (lf 8486511174787770613804) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972615) (lf 137998105485324) (lf 14966972615) (lf 14966972615)) (node (lf 1007725) (lf 828747002958528520) (lf 1007725) (lf 1007725))) (node (node (lf 1695889) (lf 954873081494143048) (lf 882806693040783396) (lf 1695889)) (node (lf 11437512784544503578662) (lf 139652204838996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 1103489670777962516) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391773) (lf 6124985642184786214924) (lf 3391773) (lf 3391773))) (node (node (lf 1261056275853246472) (lf 7822320290746845429784) (lf 108859033698352) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 1144039658134208566) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 909804096448970764) (lf 3162443) (lf 3162443))) (node (node (lf 2886000675) (lf 112156226453544) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 8486421118188385828936) (lf 15503777987) (lf 15503777987)) (node (lf 13503584176538181550126) (lf 138001460691006) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3449251) (lf 81371243151380) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 1138778) (lf 90170691616804) (lf 319495)) (node (lf 11068532859376786292772) (lf 15435874358) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5704933443) (lf 1103473177297993736) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902529086) (lf 738665108900970504) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805715085) (lf 1117009264881107028) (lf 7453250308979743342630) (lf 10805715085)) (node (lf 11585104751532957909018) (lf 128658296356966) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761941) (lf 1130514567211335702) (lf 761941) (lf 761941)) (node (lf 3162411) (lf 675616915825278988) (lf 3162411) (lf 3162411))) (node (node (lf 1269787) (lf 9150638986443679940632) (lf 122058139484248) (lf 1269787)) (node (lf 5033746499) (lf 900822186095870010) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219142) (lf 1130511269750145062) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359067) (lf 7453178241490100633620) (lf 3359067) (lf 3359067))) (node (node (lf 1351717) (lf 105564659515436) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 8412724213885960978504) (lf 13490495625) (lf 13490495625)) (node (lf 2056437) (lf 134703731114058) (lf 2056437) (lf 2056437)) (node (lf 3441023) (lf 7453232285785140805654) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 548875) (lf 1116976279532273688) (lf 738678310154043418) (lf 548875)) (node (lf 88859811120685952352403462) (lf 8264979109117012951084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551710733) (lf 8412724216084984234060) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007253) (lf 630578720528236552) (lf 2007253) (lf 2007253))) (node (node (lf 106507) (lf 109960491499574) (lf 891817190561988670) (lf 106507)) (node (lf 4228243495) (lf 125357211287616) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653250196) (lf 1103463281961631756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211529) (lf 882780298319101960) (lf 3211529) (lf 3211529))) (node (node (lf 1677893651) (lf 94568200896536) (lf 91266847801382) (lf 1677893651)) (node (lf 35738356244535) (lf 954873077803057206) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114587343) (lf 134701315784742) (lf 17114587343) (lf 17114587343)) (node (lf 3440955) (lf 828753600296828940) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 737320) (lf 111058057101386) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 9372062984415078187066) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61030211084331) (lf 16443179056) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506533) (lf 747678905225494548) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 128651921014824) (lf 747682206444732442) (lf 1335443)) (node (lf 58827831877675) (lf 9371864818334892130348) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 9150621005030519259220) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 6124994647185017716744) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7527046280383705464964) (lf 1053944576715079738) (lf 7305658340891777351716) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 123158993305676) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 134699570364428) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293461) (lf 8191237149027105013768) (lf 3293461) (lf 3293461))) (node (node (lf 10256524826167014998022) (lf 136349643374616) (lf 111063023042608) (lf 10256524826167014998022)) (node (lf 140200686117051) (lf 1053958868151468086) (lf 140200686117051) (lf 140200686117051)) (node (lf 7181475939) (lf 138003608764510) (lf 7181475939) (lf 7181475939)) (node (lf 3178821) (lf 882806691430170636) (lf 3178821) (lf 3178821))) (node (node (lf 123708011454617) (lf 1053944574500093992) (lf 123708011454617) (lf 123708011454617)) (node (lf 8412670170696942895236) (lf 9371900858127027437632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 134703463465030) (lf 7315742765) (lf 7315742765)) (node (lf 3342703) (lf 909828289731313684) (lf 3342703) (lf 3342703)))) (node (node (node (lf 10000343173) (lf 12886007872) (lf 7305793443383040573466) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 8634103141776224976940) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1843407) (lf 138002266234954) (lf 1843407) (lf 1843407)) (node (lf 2056413) (lf 693629115311538184) (lf 2056413) (lf 2056413))) (node (node (lf 1302663) (lf 1035937874518523976) (lf 101166076510244) (lf 1302663)) (node (lf 93696104730988573316399126) (lf 15704342618) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 1130525562193559572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522845) (lf 7010429357724455305228) (lf 3522845) (lf 3522845))) (node (node (lf 88520954929289) (lf 8633977029991542095896) (lf 882809992917844030) (lf 88520954929289)) (node (lf 106115691421881) (lf 1144050653250650166) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134604253569890156580) (lf 1130525563267301412) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342667) (lf 720658413683654676) (lf 3342667) (lf 3342667))) (node (node (lf 6644129827) (lf 1026937269984591912) (lf 6644129827) (lf 6644129827)) (node (lf 48933166964805) (lf 8265096218100487585864) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007735) (lf 1130512371275055172) (lf 1007735) (lf 1007735)) (node (lf 3187075) (lf 8191048005539336503318) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 15033524320) (lf 891803996422455334) (lf 1368199)) (node (lf 95119232770189) (lf 105565599039546) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 137997836484616) (lf 14295916691) (lf 14295916691)) (node (lf 140204511772894) (lf 7453223270889304653832) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1319057) (lf 128649974726667) (lf 909818389160394790) (lf 1319057)) (node (lf 105016045559979) (lf 139653681234026) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832804045) (lf 134700913082394) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 693631311650439180) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 900814488306286632) (lf 891817185730150462) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 8633977048683239768122) (lf 13356277955) (lf 13356277955)) (node (lf 15504007367) (lf 134701315194918) (lf 15504007367) (lf 15504007367)) (node (lf 3490139) (lf 765699907515662356) (lf 3490139) (lf 3490139))) (node (node (lf 55528088969221) (lf 11543461932) (lf 55528088969221) (lf 55528088969221)) (node (lf 58829979623499) (lf 9371954905720602493000) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 138002266177610) (lf 2056439) (lf 2056439)) (node (lf 83571943604235) (lf 765694405930991638) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560953106443) (lf 882793498230161434) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 7527172396562072010796) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939107644646129676) (lf 9150611993433217990732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147447) (lf 6051198663690790535176) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155211) (lf 123154362794038) (lf 909834887606386756) (lf 1155211)) (node (lf 12819226795) (lf 139650862661696) (lf 12819226795) (lf 12819226795)) (node (lf 16577716423) (lf 137999447851020) (lf 16577716423) (lf 16577716423)) (node (lf 3326217) (lf 855785093397463048) (lf 3326217) (lf 3326217))) (node (node (lf 10182981044251920580612) (lf 9150359763266782461976) (lf 93464394334250) (lf 10182981044251920580612)) (node (lf 35738356211743) (lf 1035937872303685686) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348696) (lf 16845635632) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162431) (lf 747674509863337996) (lf 3162431) (lf 3162431))) (node (node (lf 12819112095) (lf 15704342568) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311491) (lf 8412616123096857378880) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133265261609034) (lf 138001863180336) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424615) (lf 7453232284685629177876) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1089541) (lf 139646432772107) (lf 7453250302382673575962) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 8634031084182186917932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989319) (lf 1053968763756265562) (lf 6375989319) (lf 6375989319)) (node (lf 2056315) (lf 7231799291609604079624) (lf 2056315) (lf 2056315))) (node (node (lf 647185) (lf 954868683447631936) (lf 7305676355290286866468) (lf 647185)) (node (lf 12550824083) (lf 136353133035596) (lf 12550824083) (lf 12550824083)) (node (lf 53332287234073) (lf 137999447916564) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277079) (lf 891787500392595464) (lf 3277079) (lf 3277079))) (node (node (lf 10268893331) (lf 900803493190090776) (lf 909831583300042800) (lf 10268893331)) (node (lf 140200551866527) (lf 126450683035702) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789635) (lf 1130496975964553252) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 7305766414088694906892) (lf 3162439) (lf 3162439))) (node (node (lf 1008911880453079192) (lf 1116998268757737512) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 56630151012419) (lf 9371972915721065496640) (lf 56630151012419) (lf 56630151012419)) (node (lf 69826438324327) (lf 138003608961118) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424627) (lf 7305793440084505690132) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074117765) (lf 13422911560) (lf 909811793030365210) (lf 11074117765)) (node (lf 26941055131661) (lf 12482723894) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101173905) (lf 1103463281693196296) (lf 15101173905) (lf 15101173905)) (node (lf 1810621) (lf 101165808287752) (lf 1810621) (lf 1810621))) (node (node (lf 1695903) (lf 1053954470104891403) (lf 7305793448880598712356) (lf 1695903)) (node (lf 136352328261784) (lf 126458870415456) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321755) (lf 1130493676490096662) (lf 6510321755) (lf 6510321755)) (node (lf 3227943) (lf 666609716570521612) (lf 3227943) (lf 3227943))) (node (node (lf 101715631349909) (lf 9150503878454858579992) (lf 891820490707484740) (lf 101715631349909)) (node (lf 106115624304824) (lf 864793389076840506) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789605) (lf 137999849750566) (lf 15369789605) (lf 15369789605)) (node (lf 3375445) (lf 7010438369321756573716) (lf 3375445) (lf 3375445))) (node (node (lf 12013838499) (lf 139646433181736) (lf 12013838499) (lf 12013838499)) (node (lf 1477229061188665412) (lf 9150539933640156676168) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1007715) (lf 1103503967650562116) (lf 1007715) (lf 1007715)) (node (lf 3416479) (lf 87970997272598) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926082057) (lf 15436144742) (lf 891806195445710890) (lf 40134926082057)) (node (lf 95119165653132) (lf 12482986042) (lf 95119165653132) (lf 95119165653132)) (node (lf 48933972369429) (lf 1130507969201946632) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162371) (lf 7010510420318724866056) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 139646433181707) (lf 891813892429758502) (lf 1812127763)) (node (lf 105015911276699) (lf 102260621656118) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 1130496975293464602) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522861) (lf 738678309214519308) (lf 3522861) (lf 3522861))) (node (node (lf 102264984453258) (lf 1008900880973791272) (lf 7453376426261984362564) (lf 102264984453258)) (node (lf 13624729795) (lf 954865381624414266) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 138000118186026) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 882793497827508244) (lf 3318163) (lf 3318163))) (node (node (lf 125355869642914) (lf 128654404042796) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 8634112164368642523208) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 16845226072) (lf 2056419) (lf 2056419)) (node (lf 83571943735320) (lf 909828289865531414) (lf 83571943735320) (lf 83571943735320))))) (node (node (node (node (lf 1335429) (lf 9060139048) (lf 6125057707475405668378) (lf 1335429)) (node (lf 22542605918217) (lf 8412616112101741101100) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980237) (lf 1008922871206723668) (lf 13758980237) (lf 13758980237)) (node (lf 17114800375) (lf 7231790284410349322248) (lf 17114800375) (lf 17114800375))) (node (node (lf 1155085) (lf 136348770959414) (lf 108862389289030) (lf 1155085)) (node (lf 35737416605737) (lf 123158724870216) (lf 35737416605737) (lf 35737416605737)) (node (lf 122059885166742) (lf 1130496974353940492) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293453) (lf 101164197281800) (lf 3293453) (lf 3293453))) (node (node (lf 954846693886673028) (lf 109961363914776) (lf 855777393594843178) (lf 954846693886673028)) (node (lf 34638576148511) (lf 954875276826345526) (lf 34638576148511) (lf 34638576148511)) (node (lf 193520556802136) (lf 138001461280830) (lf 193520556802136) (lf 193520556802136)) (node (lf 3309887) (lf 7453250294686092181516) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 125351036895272) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 8265060184905422045248) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176132714901618730) (lf 16442392624) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391851) (lf 7231889370199221420052) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 1053936879865249836) (lf 855785094605422618) (lf 4630585349)) (node (lf 102815948431523) (lf 1035922479141044268) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695943) (lf 9372063005305799114848) (lf 1695943) (lf 1695943)) (node (lf 1007675) (lf 720660611901636616) (lf 1007675) (lf 1007675))) (node (node (lf 1187979) (lf 1053947873035026443) (lf 882795691481890852) (lf 1187979)) (node (lf 34638307581975) (lf 125358553464916) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900403601361141784) (lf 134702523645972) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3522841) (lf 5534689831825006821388) (lf 3522841) (lf 3522841))) (node (node (lf 13745439023113) (lf 9371783742546483036184) (lf 107758045659184) (lf 13745439023113)) (node (lf 9371810785588751483038) (lf 1035951066443415606) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007331) (lf 138001058660388) (lf 15504007331) (lf 15504007331)) (node (lf 3293511) (lf 882782498684698636) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 1026930672914726952) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347334) (lf 7822338331533634011208) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 69826438291535) (lf 1130512370872401982) (lf 69826438291535) (lf 69826438291535)) (node (lf 3252619) (lf 7453376399873705295892) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 90170691289124) (lf 13221798021)) (node (lf 26941055082509) (lf 14227767350) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843345) (lf 134700912934920) (lf 1843345) (lf 1843345)) (node (lf 69826975227967) (lf 87970057748488) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1140957193) (lf 1008922873824018516) (lf 909817290588504100) (lf 1140957193)) (node (lf 34638576115739) (lf 126459138850916) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 134702523662358) (lf 6510321749) (lf 6510321749)) (node (lf 3408169) (lf 6272568601973985820684) (lf 3408169) (lf 3408169))) (node (node (lf 828750302635278484) (lf 9371900836136794882072) (lf 999907981276201030) (lf 828750302635278484)) (node (lf 106115490054304) (lf 9150449853951027707962) (lf 106115490054304) (lf 106115490054304)) (node (lf 61029808365607) (lf 138001058676774) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490133) (lf 720660612706942996) (lf 3490133) (lf 3490133))) (node (node (lf 15235080355) (lf 1117021358502264872) (lf 15235080355) (lf 15235080355)) (node (lf 1646791) (lf 1035937872303833160) (lf 1646791) (lf 1646791)) (node (lf 811059) (lf 134703462678598) (lf 811059) (lf 811059)) (node (lf 3539325) (lf 7453223278585886048278) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605869319544422404) (lf 15704612970) (lf 111061412429872) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 128655343566906) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 1130512367248523272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3227907) (lf 747672310840082440) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 1117015862219309152) (lf 101166210727974) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 1116994970222805046) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153249393756454942) (lf 1130511268944838682) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309873) (lf 882793497290637324) (lf 3309873) (lf 3309873))) (node (node (lf 156136825372684) (lf 1116987273641295912) (lf 107759522218052) (lf 156136825372684)) (node (lf 15235375299) (lf 9371900854828492554298) (lf 15235375299) (lf 15235375299)) (node (lf 1892553) (lf 1130511270018580522) (lf 1892553) (lf 1892553)) (node (lf 3440993) (lf 87970863235092) (lf 3440993) (lf 3440993))) (node (node (lf 125355869642884) (lf 918828887084285996) (lf 125355869642884) (lf 125355869642884)) (node (lf 927853687049044106) (lf 9372062992111659581512) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 6051162634893771505672) (lf 1859763) (lf 1859763)) (node (lf 837753102634795032) (lf 7305793441184017317910) (lf 837753102634795032) (lf 837753102634795032)))))) (node (node (node (node (node (lf 286727) (lf 1008889888475185176) (lf 909809595483504662) (lf 286727)) (node (lf 88858040197222780681601030) (lf 7379535393577343860780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1679437) (lf 9150539935839179931724) (lf 1679437) (lf 1679437)) (node (lf 958549) (lf 7231754255613330292744) (lf 958549) (lf 958549))) (node (node (lf 900803497552822404) (lf 17046683659) (lf 111063023747146) (lf 900803497552822404)) (node (lf 3154468903) (lf 116561118134336) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364884) (lf 1130525561388253192) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3547567) (lf 7453250292487068925960) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 10200875032) (lf 891803991590617126) (lf 14161240211)) (node (lf 12953559213) (lf 1035933474257109046) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 137999044952090) (lf 15101321375) (lf 15101321375)) (node (lf 3522871) (lf 7305649320498383061004) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 13422362664) (lf 108859033845830) (lf 4228112411)) (node (lf 55531042054213) (lf 8634112156672061128762) (lf 55531042054213) (lf 55531042054213)) (node (lf 136354878750920) (lf 138000118513706) (lf 136354878750920) (lf 136354878750920)) (node (lf 3391845) (lf 7453223277486374420500) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 123154362794024) (lf 7453223280784909303834) (lf 1204363)) (node (lf 1333091880732508168) (lf 8412634126500250615852) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14832738445) (lf 8634103163766457532500) (lf 14832738445) (lf 14832738445)) (node (lf 2039929) (lf 666607519023661064) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835717) (lf 102263910252602) (lf 10738319448) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 139651399532616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 1130507969470382092) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 855758701897170952) (lf 3293455) (lf 3293455))) (node (node (lf 1237015) (lf 125354526933016) (lf 999892582073565226) (lf 1237015)) (node (lf 96114251522628260181950494) (lf 1008922871206674486) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709958095008) (lf 138002266587210) (lf 123709958095008) (lf 123709958095008)) (node (lf 3506497) (lf 76971719917580) (lf 3506497) (lf 3506497))) (node (node (lf 123705863954585) (lf 102260621656104) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167502018) (lf 8486457142587358347328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1126029114627145898) (lf 134702926594110) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3162479) (lf 909808493555744788) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630683653) (lf 12483354682) (lf 7453340374375221149722) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 8634085127377715462188) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101190349) (lf 137999716098084) (lf 15101190349) (lf 15101190349)) (node (lf 1007709) (lf 7010456377123196321800) (lf 1007709) (lf 1007709))) (node (node (lf 1302667) (lf 109960491647048) (lf 891813892295540772) (lf 1302667)) (node (lf 11437512784544503578646) (lf 15033172058) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 1103490770289606676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 6272559594774731063308) (lf 3440925) (lf 3440925))) (node (node (lf 88520954929301) (lf 900803494398197784) (lf 111056580591664) (lf 88520954929301)) (node (lf 21475369022) (lf 1144040757645852726) (lf 21475369022) (lf 21475369022)) (node (lf 59930162520133) (lf 1130514568150859812) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195211) (lf 909804097925365772) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 1008918473160097832) (lf 3422871587) (lf 3422871587)) (node (lf 15503843527) (lf 8633995070778330677320) (lf 15503843527) (lf 15503843527)) (node (lf 958563) (lf 1130525565012131902) (lf 958563) (lf 958563)) (node (lf 3473785) (lf 7010456384819777716246) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 15033171975) (lf 91270202916902) (lf 581639)) (node (lf 11068532857727317475340) (lf 15704342582) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933395) (lf 1130494775062216712) (lf 5704933395) (lf 5704933395)) (node (lf 14093884496544902398014) (lf 828752500516749320) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1187981) (lf 1144030862913814612) (lf 101166210220070) (lf 1187981)) (node (lf 11585104751532957843482) (lf 136354877866086) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 761933) (lf 134700241453078) (lf 761933) (lf 761933)) (node (lf 3195179) (lf 720660612170072076) (lf 3195179) (lf 3195179))) (node (node (lf 6107160603) (lf 9372062965723380514840) (lf 12348932184) (lf 6107160603)) (node (lf 5570617411) (lf 8265042167208377647162) (lf 5570617411) (lf 5570617411)) (node (lf 13208400242012121219110) (lf 1130512369261789222) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391835) (lf 693635712381304852) (lf 3391835) (lf 3391835))) (node (node (lf 24741763391523) (lf 109962706092076) (lf 24741763391523) (lf 24741763391523)) (node (lf 1646729) (lf 8486511190180933402696) (lf 1646729) (lf 1646729)) (node (lf 2007267) (lf 138002265997386) (lf 2007267) (lf 2007267)) (node (lf 3473791) (lf 747680007421476886) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286739) (lf 1143997877296545816) (lf 747685509408800794) (lf 286739)) (node (lf 127005338427555) (lf 8633913990591875072044) (lf 127005338427555) (lf 127005338427555)) (node (lf 59928551661581) (lf 9150593979034708475980) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 8190984947447971807240) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 116557292929078) (lf 909831589071503422) (lf 221195)) (node (lf 7449468967) (lf 126456722931776) (lf 7449468967) (lf 7449468967)) (node (lf 14967005383) (lf 666609718919331852) (lf 14967005383) (lf 14967005383)) (node (lf 3227913) (lf 891787497708060680) (lf 3227913) (lf 3227913))) (node (node (lf 5704425491) (lf 7379472332187444281368) (lf 101166478655530) (lf 5704425491)) (node (lf 35738356244527) (lf 109957203165238) (lf 35738356244527) (lf 35738356244527)) (node (lf 17114587295) (lf 137999850668070) (lf 17114587295) (lf 17114587295)) (node (lf 3473723) (lf 7231871351402665394188) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 15033172008) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943859833552900) (lf 7822320312737077985344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 59930564976683) (lf 134702925594672) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539301) (lf 828753600833699860) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 128652189450280) (lf 765696602269892634) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 8265096202707324796972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 9150639019429028773972) (lf 5302214727) (lf 5302214727)) (node (lf 206716307144792) (lf 675614714117668872) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 918828891648401546) (lf 1116994971498381370) (lf 7453232293481722200100) (lf 918828891648401546)) (node (lf 3691405347) (lf 125358016593996) (lf 3691405347) (lf 3691405347)) (node (lf 48933972287513) (lf 1103503963892465676) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 882780301137838088) (lf 3162391) (lf 3162391))) (node (node (lf 10256632912558071889926) (lf 139648178307096) (lf 12348751920) (lf 10256632912558071889926)) (node (lf 140200686117039) (lf 1117009263874179126) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181492323) (lf 16845635694) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 891813890684928012) (lf 3195205) (lf 3195205))) (node (node (lf 123708011454609) (lf 1116994970222805032) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167501956) (lf 1144019866924826688) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315693645) (lf 134703731900490) (lf 7315693645) (lf 7315693645)) (node (lf 3482023) (lf 101165002588180) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 12885426187) (lf 882790195266093082) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 9150611975841031946284) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101173961) (lf 138003608412254) (lf 15101173961) (lf 15101173961)) (node (lf 2056381) (lf 738678308946083848) (lf 2056381) (lf 2056381))) (node (node (lf 1433735) (lf 1144024265575612488) (lf 7305766427282834440228) (lf 1433735)) (node (lf 136902151184537) (lf 16643981402) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584825608357357895706) (lf 137998642298900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359011) (lf 7231790286609372577804) (lf 3359011) (lf 3359011))) (node (node (lf 101715631349911) (lf 9150485864056349065240) (lf 891817192172601406) (lf 101715631349911)) (node (lf 106115691421857) (lf 7379562422871689527354) (lf 106115691421857) (lf 106115691421857)) (node (lf 107598678076771388835266596) (lf 137999716040740) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391821) (lf 6124994653782087483412) (lf 3391821) (lf 3391821))) (node (node (lf 87650737709102135901454371) (lf 126450683035688) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 40136939708425) (lf 8412670170690432434248) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 1130514570298343492) (lf 974947) (lf 974947)) (node (lf 3219847) (lf 101165808402454) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 15301927012) (lf 909818394931970086) (lf 1630343)) (node (lf 103915460059277) (lf 109963645616186) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728707) (lf 134702523547656) (lf 1728707) (lf 1728707)) (node (lf 140204511772862) (lf 738665111585325064) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1204243) (lf 128652189450330) (lf 91265371078694) (lf 1204243)) (node (lf 105016045559963) (lf 139654620758136) (lf 105016045559963) (lf 105016045559963)) (node (lf 123160135106764) (lf 137999447965722) (lf 123160135106764) (lf 123160135106764)) (node (lf 3326251) (lf 828747003226963980) (lf 3326251) (lf 3326251))) (node (node (lf 102815008776339) (lf 918828887084204072) (lf 909831584239665214) (lf 102815008776339)) (node (lf 13624713411) (lf 9150485882748046737466) (lf 13624713411) (lf 13624713411)) (node (lf 15504007335) (lf 137999850078246) (lf 15504007335) (lf 15504007335)) (node (lf 3539291) (lf 87970862727188) (lf 3539291) (lf 3539291))) (node (node (lf 125905692565667) (lf 123156845821996) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 8486529204579442917448) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 134705073340504) (lf 2023651) (lf 2023651)) (node (lf 102263909990407) (lf 891795194289455126) (lf 102263909990407) (lf 102263909990407))))) (node (node (node (node (lf 1106053) (lf 94567328481320) (lf 891800697484918810) (lf 1106053)) (node (lf 126455515504774) (lf 7822320301741961707564) (lf 126455515504774) (lf 126455515504774)) (node (lf 12249124504285601103884) (lf 9371972922318135263308) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8523800679) (lf 6124985639985762959368) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 123154631229494) (lf 107762877661252) (lf 1269899)) (node (lf 12819226791) (lf 112163608428616) (lf 12819226791) (lf 12819226791)) (node (lf 14966907031) (lf 1130493675819008012) (lf 14966907031) (lf 14966907031)) (node (lf 3178765) (lf 882806691161735176) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235091) (lf 10200989720) (lf 909828291207708714) (lf 117108257235091)) (node (lf 69823350956087) (lf 1053952271081603126) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457348696) (lf 12349341813) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211583) (lf 8191102043237306908684) (lf 3211583) (lf 3211583))) (node (node (lf 14966595743) (lf 16643981352) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 9150485886046581620800) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133265261609002) (lf 138001997414448) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457383) (lf 747678907909849108) (lf 3457383) (lf 3457383)))) (node (node (node (lf 872488965) (lf 11543085067) (lf 891797393312710682) (lf 872488965)) (node (lf 96218878664867) (lf 9150539918246993887276) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731143) (lf 1144040757645852762) (lf 7449731143) (lf 7449731143)) (node (lf 1040507) (lf 7305586267904576503816) (lf 1040507) (lf 1040507))) (node (node (lf 253963) (lf 105559156588555) (lf 7453250307880231714852) (lf 253963)) (node (lf 102266595197074) (lf 139651667968076) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526963769369) (lf 1103472078591655956) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293463) (lf 909801897425715208) (lf 3293463) (lf 3293463))) (node (node (lf 10671562903) (lf 1116976278525100056) (lf 104459510726704) (lf 10671562903)) (node (lf 864796144299262110) (lf 128649974726710) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 134701180649508) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7453340366678639755276) (lf 3211591) (lf 3211591))) (node (node (lf 1008911880453079184) (lf 918844280247222312) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027628456416746422278) (lf 9371981922920320254016) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076833871) (lf 16443179118) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473779) (lf 7453367392674450538516) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221601413) (lf 13691314252) (lf 999883785980543002) (lf 13221601413)) (node (lf 59926672416811) (lf 12885426230) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679505) (lf 1130484879457419272) (lf 1679505) (lf 1679505)) (node (lf 137455329837244) (lf 882793497022201864) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1695919) (lf 1117004867103031372) (lf 882795692824231972) (lf 1695919)) (node (lf 16644513944) (lf 128657893703776) (lf 16644513944) (lf 16644513944)) (node (lf 6241869909) (lf 1130494776001740822) (lf 6241869909) (lf 6241869909)) (node (lf 3260711) (lf 8191020978444014092300) (lf 3260711) (lf 3260711))) (node (node (lf 101715094446217) (lf 8265096191712208519192) (lf 107764488273988) (lf 101715094446217)) (node (lf 869299194305118368) (lf 8412580091001303466042) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369543845) (lf 101166210785318) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 7231799298206673846292) (lf 3391829) (lf 3391829))) (node (node (lf 15235063971) (lf 1053965465221333032) (lf 15235063971) (lf 15235063971)) (node (lf 1477229061188648968) (lf 9371900862525073948744) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1007699) (lf 1130525565414785092) (lf 1007699) (lf 1007699)) (node (lf 3441021) (lf 6272631657866327261206) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79790579942186610048679940) (lf 15435874315) (lf 909820593955225642) (lf 79790579942186610048679940)) (node (lf 103365704237196) (lf 123157785346106) (lf 103365704237196) (lf 103365704237196)) (node (lf 51133264076821) (lf 1103489669972656136) (lf 51133264076821) (lf 51133264076821)) (node (lf 3187075) (lf 7231871349203642138632) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 139647305891930) (lf 909828290939273254) (lf 10134659219)) (node (lf 105015911211163) (lf 1026922976333217846) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034719) (lf 137999044444186) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178801) (lf 747685508469276684) (lf 3178801) (lf 3178801))) (node (node (lf 837756402512576650) (lf 1026915279751708712) (lf 8191246189211708604484) (lf 837756402512576650)) (node (lf 14161600707) (lf 8265096210403906191418) (lf 14161600707) (lf 14161600707)) (node (lf 1892581) (lf 134702523826218) (lf 1892581) (lf 1892581)) (node (lf 3342687) (lf 891800697082265620) (lf 3342687) (lf 3342687))) (node (node (lf 1026915284114751620) (lf 136350985551916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 9150620998433449492552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 138003608354910) (lf 2056403) (lf 2056403)) (node (lf 10201653272) (lf 101165136805910) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 1597573) (lf 102263641554984) (lf 6272631660065350516762) (lf 1597573)) (node (lf 26940786663433) (lf 8486403088396713525292) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849541) (lf 1117009263874228308) (lf 121509793849541) (lf 121509793849541)) (node (lf 2040055) (lf 7305577260705321746440) (lf 2040055) (lf 2040055))) (node (node (lf 5167751181) (lf 139647305891894) (lf 999907979665588294) (lf 5167751181)) (node (lf 35737416605713) (lf 125357748158536) (lf 35737416605713) (lf 35737416605713)) (node (lf 135254830104726) (lf 76973666074636) (lf 135254830104726) (lf 135254830104726)) (node (lf 3162383) (lf 101164197462024) (lf 3162383) (lf 3162383))) (node (node (lf 116558434312338) (lf 112160387203096) (lf 7305793452179133595690) (lf 116558434312338)) (node (lf 69823216705591) (lf 112156226453558) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321437) (lf 134703329050692) (lf 15101321437) (lf 15101321437)) (node (lf 3350935) (lf 765688908372852748) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 126450682740776) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 8412634137495366893632) (lf 117111478853765) (lf 117111478853765)) (node (lf 137454725906634) (lf 16845045808) (lf 137454725906634) (lf 137454725906634)) (node (lf 3441003) (lf 7453250299084138692628) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 891813891624452122) (lf 1409392645)) (node (lf 129204227498147) (lf 1053936877918961708) (lf 129204227498147) (lf 129204227498147)) (node (lf 1827023) (lf 9371981942711529554020) (lf 1827023) (lf 1827023)) (node (lf 2089211) (lf 6051225685288554807304) (lf 2089211) (lf 2089211))) (node (node (lf 1187975) (lf 1116998270033264704) (lf 891802890870849572) (lf 1187975)) (node (lf 65425170161703) (lf 126458065109076) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900407449987383320) (lf 138001058529300) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163))) (node (node (lf 48929945346069) (lf 9150449835259330035736) (lf 909835981346619440) (lf 48929945346069)) (node (lf 1144019871287591070) (lf 1117015860944044086) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15772442819) (lf 1103486373316771876) (lf 15772442819) (lf 15772442819)) (node (lf 3342663) (lf 7453376395475658784780) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 1053952271081603112) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 918844281186779208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438291503) (lf 1103492972131467326) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375481) (lf 8191246162823429537812) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 14227767307) (lf 882795697656070180) (lf 1105927)) (node (lf 59926672416805) (lf 737334) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008919579920498832) (lf 137999447818248) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 69826975096895) (lf 87970057928712) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 3288473613) (lf 1026937269984591883) (lf 999889283538681892) (lf 3288473613)) (node (lf 34638576050203) (lf 128658162139236) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 1130507970141470742) (lf 6510321741) (lf 6510321741)) (node (lf 3424553) (lf 675616913140924428) (lf 3424553) (lf 3424553))) (node (node (lf 828746454143238280) (lf 1053925882802683928) (lf 108864000081990) (lf 828746454143238280)) (node (lf 1597507) (lf 9371810782835944980538) (lf 1597507) (lf 1597507)) (node (lf 65428391780423) (lf 1103486373450989606) (lf 65428391780423) (lf 65428391780423)) (node (lf 3539285) (lf 828747003763834900) (lf 3539285) (lf 3539285))) (node (node (lf 12013887651) (lf 1144042956669141032) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 1053952271081750600) (lf 13490512009) (lf 13490512009)) (node (lf 679987) (lf 1103503967784779846) (lf 679987) (lf 679987)) (node (lf 3359103) (lf 738672808166719510) (lf 3359103) (lf 3359103)))) (node (node (node (lf 79791760605869320014209030) (lf 16643981319) (lf 10738139184) (lf 79791760605869320014209030)) (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400518164) (lf 1103492968507588616) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3252619) (lf 765686706665242632) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 1053967664244621323) (lf 7453340380972290916390) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 900825483422728246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913288357932668928030) (lf 1130512368456482842) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3359031) (lf 891800696545394700) (lf 3359031) (lf 3359031))) (node (node (lf 1279072873453092876) (lf 1144008871808172072) (lf 999906876798517316) (lf 1279072873453092876)) (node (lf 8338874188302428700867) (lf 1035930175722438714) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711999689) (lf 1130512369530224682) (lf 16711999689) (lf 16711999689)) (node (lf 3490145) (lf 6125057704176870785044) (lf 3490145) (lf 3490145))) (node (node (lf 1368103) (lf 94564040228908) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 954875277229064268) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1728691) (lf 6124949611188743929864) (lf 1728691) (lf 1728691)) (node (lf 900803497418096664) (lf 882787996242837526) (lf 900803497418096664) (lf 900803497418096664)))))))
set_option maxRecDepth 524288 in
private def p35497 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfcc0648407013e02bc64e530d812201940e292f1261708c436993098f9e1b9a983c14d00960f7c04152d9a5b21b52982c06525e14c0e6b58c8125e203848fd53018d3e1f3434b52ff81be097415252c9812a4b2293fc43b24fd4b4621984371bb51a0e36886d90cee1a0c345873d25a14bf635180baa5f702ec34f86a30cee19fc345873925a34b4403d52f98f7a1ce297bc06500ce359a97ac1bd049d4bce69692751b694bc60e28208a5db158c976527f812a190493f52ef8c9e190c31f835d06714bb61b283bea5d71904219843725d3366c9008d96a4d7025c93552bba402378295bc63f087246e46c44211a4a64adc10892baa5cf190c31f819506814b9603b8001025525fe02791ce9023190431f897b12fe20442dd9268a5c71a64970c7cf0df14b7e0268080a5bb026c95fc43b01b108469529281052e01b432186410c7e4a641a08211018e03540d1819b006207442028d151a22349c95f825304aa325a95bc29700da495495b52bba576065468d52db8f7a1aca96cc7bd0d454b5e05d86a325ab19fc3598132a5a702ec35382a70dfb1a0c37e52d1800a0ee2003c2850c820a8c93486f7000e018c033867719b2338c37292010462164c67252cf811e024467a52cd8b6a27ca965ccf5030a3362931c09524c51abe3e686aea593012c054529780c64a5a963c13b01014b1603b92658176499434552b7a56e4b0e14b92c180da084295bc64f052e025495b8273003a4aec06080a88d831ea436052bf8c82164c51f8cef257b131c69652bb852e190c31f83409363190c31f822d136216d44d552b98c8218fc4bd897f0b6a25e295bc6430c82076412752b587b20eaa959c55b077d4ac614080650c8618fc957d26906860ce2942d2850da14ab6036829724a94aae33b86af02594aa63e686d0a54f01a404052a58c9e190c320827704f6026414a92a0a54709ec950c1d3049d4a7e3e68734a53b02ec351867f0e720eda94dc7cf0d41493e32786430c7e493a94cc6430c7e06541a8833ca52f03d494ac0bb0d464a4e33f86b302594a4602a809501c602a2947c19b248d4a3602a80a8a51703dc09c52898d6a1ea436b5287825601dc35792858f9a1a2a941c08307be126a940c6430c8207f604c81fca4ff107420051dd8136477293ec6830db149ee90084a4a4f31f8c3cec7d50f3949de36c80bb0d061a9a935c64324d507f614a824a83eb07d400e81fca4eb190c31f927386a20ce2938c64302e7025c0b9526f812e49aa936c1c5040d49ae07f8176a4d30a8c933c0bb0dee49963e6869ea4c7014c05452618c8210d4218925f9bc648046f6525da4aa353a92dc5f70bda127a92cc6430c7e495e06080c3068149560e88210a4a7190c31f83391b720d44697408780d2021a928c06d052e0744109524f81860d7419e523f8c2248fc332524d803e00c40f951bb80a246ea925c6650d131f7c34487d18fa2192a924c0e90101491e3219245812e05da8cec61123390cee2fb85ed0792111424f43398676034c19c47078c1a0e6427684848d0f1a1c38352438c1a18ca920c1db03ba180291fc7df0d121efc314523d89c2145a91dc6130c5148e60b4817aa46f1844914521ba4361c2291ac0ed036d48ae325851924561f4a919d1e1006548c630c86668e431a243908346a45f0d1c163922d8e421bfe3f086fea4571f543bd52298c6e199a913c6030c2a18aa912c20305891ed63da85e0a4471b1c3acc7c50eb1488631f861d0cdd487e3b687810e211d963f08764a43b1d9490dc7e10f7d1a163428703058d486626685e10ed21f143da5217805a00bc2a15215852a091a909c51524231f0c3e2877ca41f186418b82c4a41b006c01783a89e7b3cf412e913c83ab07540e991f6a417074c1358246a4130cb417d5207892e123c08452058caa13a40da81b3032a0d52901c0fb0235128e1ba84a2a403026c2208375080947fe0a380f7023547f608d802d03f147ee15286d123f31f3437b42ff8c860c1417f51f78c860bfa38ac7cd0e2947d631f91f3860e195a8f8c0c501aa06ca8f7c06f0c4a0f228f6c06901d2054c04151eb8e7647a63d486b48ae30f242b685710c01479e06580d100654796302855123c7192c3c487c50fad47860ea81d70c01477e04d8641190e47762218404a3b703a40c9814d036147662f785fb093d475e27a8518a3ab03a40c9814d0365474e074806902b202028e8c0bf037703340db41b5837603040da51cf80d247361f38084a397182430e8632a39318fc32086431715128e04d844107f9127625185f10939471e2928656a38b147c32b51c39902131c6434521832e06cc2908656a383127c24e8625237d46c604d836f236146fe21e91bd80de0f641b683c8a37701a407583e5010946e60cb8523236f10fc28851b580d210f41ef83c8a36701a407583e5010546c620c843b07f9124632583450fa61f54391415d892205728d7c4d90c760fb42d591ad8996192c3b291ab8fc21f428d4c1d9048d166631d85ab07da16628d3c6030c56152c8d2c7c10f0f1f543c346f38c961bcc3d787d8a34713ac32b51a18c7613641f684d0a33f1354266519d8c5619948cdc7bf23331f843ef5197820e05c28cac603096618ba316c6030c2a18b2236c46b08da00ca8c9c63d055a0c34171519183b20a4c10c518f8406088a314c6030c51) (ReplayFast.packedGroup 6 0x348a9b4d36926d94dbe10f8d90a6db06449358cd2a6d702ec34f87cd0dee0aa29b4c19103360af468e53679b220af466d536596122d6a94dc01501764a6c33c53638d4e08bc376c7750dd94d8632086431a7235d4950c09925414d7e68382df1b154d760e98276a6b703dc2dd473f8e3e1cfa980d30101754d6602a826d03a607ca9abc6a1017549d693a8d0ea6ab35d416f8d90a6a702649275317827a334a695d3171a554d460bc8ca68d374c9c34d534f81ea04aa9a6c2df045d4d2e048822e8dc31b849815349a6621f1a981c60326051b8637087c6a68f0a741a553418c9e09ea927c6410c864d02370c7af0dc2088a65ad24f19694d163f1870b8faa1c2a34ec7750d394d0e3e18724a6830764149824ea67f0f3c67e533b8c564cd632587c10faa1f4a998c7af0dc14cbe2b984a4a65317b4990c5f709354c5e669814118bd4c2e2fb849ea5731904533930b257218fc320831f15d94b7e06080cd25bd4c4e1108cf0a61719043218a7ca573190c95c864114f94ae632092b914cd4c0e308862aa5274a4c37447678faa1d9a95cd2b9261618d49818700a6170ab430c8635058e049c985923126061f8a985c5ed0bee1c82981c7d50e16492295cc6410c7e2bb2390c4f1093d1c2639087088f871f143e151f98d4e02ea3abc7d50ead47261278d7a96130d0c320864316124ae48e446e58dca47e41514bb9838a4c2c9364b4b80ca1904321926d040e4bd467a4b098c7e1904584830d063e2ee2584c63f0c822d2c1888b08a5730c5c57d52919b8210cc6e4528f83360d0293ac19124e149ae0cc926aa49f03e40ba5249855a0c7c172524781ca498a3efc7e10fbe48da05bc0b712d134f667a85931a0502de10880b71aba086c10f8d3d18e225fc06080e9249d477e074814d0101470e8e18c5a902305ac27d8d04816f02dc93946eb886a10c499045bb80d6067c09c40b78b76060c05b80691022491c00d882b0b7602dc4088183248e00bc04b86eb24a64a043208d110b26349c21d8404902301a40c188110036294c40a81510271294e0ac932e902301a4408482b82b24922408d1d3102a054492c80808dd719044fa40b78b7602dc0c1828100ca4a0431f86410c861bac51f897b141e294c10f933302d613ec6348c5b038a491c118802d003600bc07780f90dd207dc8ef8c570f7a155c640867d18f20d8c02380148dd716ec0c19253050207fc03292810bea17b432092751a22164c4088815248e00b400d81f326661baa40ad31319a5204692992810b7649d46888593030607fc2fa85ed24d620540c48d2d18be125c10f8810902b07fc2fa85ed0c82316c681821f240220462ba92b88dd74ae42ad86d18aea480498145bba4a60a0403292810da220ac09d9331102216ec10f881502b2055462c8c6918ae02440e280f102561ad43d486eb251e08c498e9334a51f019435286d7017616f410648158b76086c10f882b0c86317c9478d0b02ae32d494881f3192a00a40168175265116ee415933124a60a040ff80650bea17b432092b912f620542ba85bb2402499c99a931702b24cfa408d33124a60a040ff85f50bda18fc320864306720d0c1a8933b257225ec40a88110aea4c5c900933f8b26349a99dc6430c7e0ce41a8834324b24a0410d821f04024cec99f8c6912fe34d299fc0910502019496982a70b761bdc118933d8f9a1b9299dc0df263232549488d0aa66318fc4fc4c97a662325c64e532d81c60202958c06901d64a661f3808893b719046c192011afd19de032828501761a7c33b86f7267520ae939806524a60a1410886410bea17b499692992632317c10f933d1a4e48042ba8d23086e158c41589db256234444d89266a67b01941428093086602ec34f86770dee4cf2958c099052a190c320824b04a24ac299ec2852677190c31f833906860aa294cc19525320d4406181b0a6731ef436a533781c2037c629533581c24c5c2c98c80a667086c10f8c62a663097412a8d34a65b4cb40ca932f86a203a40d8532d80d24a3c0758080a51f006c025804d251e4cae64a8cb5265305e467746d18c8618fc035819f24ea49641a080c901ae0a5436880df26323254025815101011b4693592cf0da23442993c7bd0d1d1b469358cef00d619043688139003600bc04084050c86190462f8d27043e164c4d6816913a11b4609d815102961b4433b868b18be4c4465a46d180ca0a14320863f0d3e1b4405d8433086e4c9410f92f10b6e16f44ef53258c8232049008c7ca623019410f9310a4e70844321863f24e6343a991c06302594c866b592011acd4b5e03192d6a63f1f84384531d81c2037c93f8c52a63703541a04ca98c82026c9008401083a32a298cc0e118bd4c5e94080db01c2037c6888c69193a06541a8806902b2012c0418095015a4c5622781b8a627061467752e18dce4b841524c9784a6325a8f6c04d23d94c4601c8076a61f35ac2b18ddaa60f4b8c05046998f9e1a62933d267054946ae3208cf31a06158c9008cfe8d13178432591ab0f61199e3448666a55f180c34492368cff024c9838065092e3624321863f031219fc957530780d6036c07080df1a2231a49838c9c8cff067c24b8d89098e0624049806504a219ec05d80db01c2037c63492c9193919ee128809300ca190c31f86a10d4619ec33f87470daa082400992590682)) (q (ReplayFast.packedGroup 6 0x32e2003ccb5064a4d4c967818305be4ae411692552626001a1b5ccb5064a4d4c967818300c234bc6c581971bee498405d869f0f9a1bdc92e82c18442094c1514257864a4d4c10889a5196a4b3c0c180d5018e018432082570582341c697935f0326065c6758df701ea498405d86a10d461f3c3de86bf0e7205b42638ded240210146f1835f06de0edc1e78dd88583018465a832504224d4c4d28257259e060c06a80c70c822c241b5858d0b2616441b480bb0d461ef439c83950582340c900840519fe30ee1af836f267e0eda1cac36901aa031c03086410cc216d41ca81971a4e48042028d2306be0dbc1dc83cf1a410e5606a80c700c219046f49201080a37841af836f1a590da6320871908720da2160c63f05be190c5c18cb5064a4d4c967818300c217b431a86410bee02ec35186a50f7a1ea439c871b064e0e5461d8193032e0b0426d82bb098a49ec6f44c3ba6a6193c31f864324aa342c13986eb84a62842160c32519c2339215dc2c105761a221cac0d5018e17942fa863f0c82190c3028c4d170a49542008405072a15621b5d2cf030617b432085f71a2233d495b8193032e02ec6c486a50f521dcc8e4932e86d310dc0cb92ba84af4d4c96781830c6a18fc3208219a6f6347467d8c4b1b9235ec6e381930dd6337c05d80f50d421f3c35f86e70e8e08642c984c707f20da41fb8c3b002605b41b584e70cb608c417082570d1108660c186eb01761a8c3de873904314b469688de3085e37b25d7c69f0175269693a82831af51bae3208431086a37049008dbc864b1bac0cf83251337266c14782911ac1266e6b9828d1b910c9637581931a5e2694375819f064a32d4320899b1ae2371c6828baf1b120b7c9698433086e4aee95d8de8a5a72ebc6c481c5196a3414047818301aa031c030864101761a8435187cf0f7a1b9c39c82350b2637a490084051bc20d7c1b785631a5b4c646eb4baf996a3414047818301aa034c06680c700c21904321824f006206f40e984051a9a37a410e803b08661ad405d855b0ac61a7c6f087cd24ed266e4d286eb0326060c030843913364b4c04780bb0d461ef439c8d2d1a1e034c5d7821f043a4d825d7c4390306018404780bb0d3e1f3437b864f033e064c1ac92e70cc22ebc69384c719354b9e06980c70c82190c6bd8d9104964b9612882a4975f023c21c863f175e4b9c2638d9aa5a71bac0c98cb519dd266e3758193196a266c67752778d164b928e4c661098e14026bec63f1af6360c33084c7186d34b606a80d3018e0184320864307d21014018835f06de093c6be8d511a5a276a4cdc439134a060c030808f01761a8c3de87390dd6064c0cf80d5018e19044cd9201080a0d7c1b780611a1e348c6908d2d8ac64c6215fc2bf05721a224cdc6410c86266c68e4b4b8b262e024d2c6eb03264c5a4cdcd2705be164c2638b808dd70c9492d46b5a4ee0822192c3250342065c66943258dd6269469683250d6a4dc46d147198c8210cc21b936c864b1bac4d28d2d057a4724192806101c24dc435a87191bed1ad615e91c90d6a0c9238cc08f051a190c38c8d8905be266a38cc18301aa034c06386410c86093c125803104a2101493484331bd10c961468cb50306034c063937916961b543de8719064a198468351c9843e34540cb93711a5534b637592d326de32d49698cfb0dd6034c9bd8d2d134a47246e48cb519f6023c093818308724b9c9b352f58b2635ea973c28f00c203849b552d381a64dec69686eb25ce4bd465a8cef011e060c68a80e11a5e345421c8676934b2694969937b832e068c68e52e587920f2c03d47b38faa1ecc2f051c9a39203d40c1806125ca1b6636c8206a5cb0a046c846d98db21dd435b81329a5b371c9738d2c934b1bac65a82bd26e24de435a8d2b13491a7634e86d8934b18fc32189a50622266a695c21f1b451ad615e828d024e060c0308071032e34ac9a786b50f521b5c97a92e4a6f334140cb8ceea6e313c4969c12724b51bae0938cb501a617b432085f719e6343c97381971ac235c43759379193718fc3219371061a0c5c5c146eb9a1e065c6b886eb01a64b9c6b08cb519e6023c0c180c700c219043218c9b1aa2092c1288d5501c20a0c9694b038c7e190c5818baf063e2d5264dc0d31a1e4b9c6b08289032e35c43758d55196a33cc04781830182031c03080e125a6094412a825319364a346995379898e49ec6b5537780c2087401d807686430b7c1905375a64e1bea955d2ab0d15472606980c70c82190c0de81c523914dce1e98dc4a5d74bac6d2532fa4f6360a98bc071262d49d6144827f1b2132d69978cb524e94da66b585931ae51bae32086eaa5670a446c54d35a6a6495469a421981aa034c06680c70c82370490084051b7a00c41af92b304314cbe0ce926b01a603342f685f7265e085a92ac0d3019a495292ec0d3019a4972670c0d501a6033406380610c8248042028ce300620d7c1b7821919c2156c98cc3cf077132d69358cb50322334a65ac19100e232d498bd3191a2932d60c88cb525eb087c68a4cb5a6d206449358183018e190c9b9828d250e4c5c65a52e581a6031c320864324da081c97a8d10a50f018497287750db2081c0078003250d4b9603086930d6e4b9296cc43924c1082e96c820aa6e7066c0c88d1ca6e318fc3218b3906222bd29b6cd272402) (q (ReplayFast.packedGroup 6 0x97c0c38291011e018405d86a30f7a1acc19d8cd580c2359c24b8cd701ea04b40a08d6e86770264148806101761a8c3de86b30d3e1f3437b830b0c82190c69680cf1a8a125c66d821f06761c6e972824c86771a8c3de86d50d3e1f343458061006206f40e98209040e156c15e833b19aa0f2c38d4cdb80c24d9c6cf8cdb028204c26a2c0990d461ef436a869f0f9a1bdc3458291000e018432086431b2e087c6998251049a00b40de81d3040e351415e937719c6353609d81389a670a441524d2d8132001c320864304960944696844524bd34b634f87cd0dee0a446cb821f0549313e148808f030e018405d86a30f7a1b5439c83b1189e35ac9878d9b043e082400983be989f023c03080bb0d461ef439c83650572313c1db4d2b81321a7c3e6868b00c21904321824f03a634cc01d822100f6313e1e88d6e85730d9403080bb0d461ef439c82b88abb0a44047818700c202ec35187bd0e72360c6a88c4f1afe125c2ae4c4f80c24bb257dc25f0c82190c6c58ded0132493c6b98c4f25a20fbc24b8ceb057a05a457d4c4f9b1602649278d730616266c0c3808f00c202ec35187bd0e72313c6f18497057633aa627c365170f2e1c1e88df4970f01841db4b5f857a4a1a408c283051a35522aeccd9057703d415e92d684bf0aec12f855d0cee4bcc6e346779022023c0c386769023037469646779bee0a2c32092011bc210dc04d806101761a7c3e686971b4649fc21d88b11961157615d8df70c82097c9008de1086e026c0478d89249e35c414785630cee15746e38187102119de15d86769023026c9278d71102219049008de11a560862408c641240237841e791b11bad097e15d825f0cef03846d145618ac62e1a12fc2bb1bee37a4219825f1b8e15746c485930ac208446b84561857637dc04781650c7e19043218da3043e277c33b881113591576003863f0c860da614a834084bf0aec6fb8433011e01840c3829101761a843e786bf0dce1d1c12f935306d2362212fc2bb1bee10cc047818700c20a4405d86a10f9e1b9c6b8825f1b12164c16f81c50469097e15d8d711bee10cc047818700c2130c2648da3043e097a15cc563077d097e04c829101761a8c3de86d5189e18d4320864324ce094412681bd03a61ad41038d4d0ac2157415c825f0d1122c612a8b5f057d1c6e01d807a8b2349cc6ae44c5a4a6372215dc5ed0c820aec9009320898301846b98de31b4a376410f803d079e01ea15fc03701410aee26392d90312023c6f682bf0576370414b92eb25cd0aee26388b11b060afc13e80c31bda313426084c525b20624047800700c218d431f86410c860b7c3308b8b0b1a16446cd80e101761a943d4871b0ee60c9c19183431a4e36c415d8c4b029e06e428984fe9b9f053c0d848b1a5b2023c0c482bf04fa01842638d9b01c202ec34f87cd0d1603249278d6b043e37b414a8dc10cc21a9c2ad930f237e373c01e807b07a6379a353c0bb0d4e1dd43d585c4857f131c6f684c1098a4b640c4808f000e018493b8d8305164adc4588dc125d602ec35086a50f9e1ea4373871b04220afa458cd830c7e190c16f8661116622c493080d8a56f10f49945277898e37b496c8189011e4bac95b9276a5d703846cd52e79ad6366c969c21f0ced0afe003863f0c860afc1a08dc0857f35ac0e2828b189a0624047863505be19841178235064e16b42c882bea4ef018432086430132493c1278d6b004600c40de81d3051e351c05d821d00761a7c35a87cd0ab649dc98752b781a2032c2638ded25b20624047800700c218fc3208643249e093c6b5802d037a074c1478d470176087401d869f0d461f343de868b0daa01dc103813b02720d0462582bd1b814ace99386e8a4f7038406e8ca09a6b34d405d525f8c82190c04c824f0046497a930c0ed1a4d497e32786410c860264125824f01b2074c69e525d80220eda92dc253016d495622b80d89a7b039c13d4d358d464c9c03d4007800e065c0c9925a9a5b49fc6584d21a4fe32ca003d317000d342e6758dc901ea0b7c0b64ce199be339465ac2c106491aa635480ba86d3136c16f86350c7e19043218593098e13241608b8b046608d41fa8c4f0cba0da2625cce9098e3392624c64124bd1406330850096bf101c20043f181ee048a1cac57703f10dae95c8d3d1a0d0c962c983f884af0a249594007864a001c12b82111b21095e00392eb064a4d4c0038d75051232d467b82df18924b3c0c180610c6a18fc320864301761a843e786bf0dce1d1c12b8d972402366c1608da50b262e2c5c0823504660fd432e84c309920da60e681cb0b661a22160c28905be0044009816d07e208d212bc0071a2a0ec42f685f70326065c252421980c24bea003ccb5064a4d4c967818300c218d431f86410422269410c8257064a4d4c10889a5196a4b3c0c180610c9e18fc320864306d60b0405d80070d4633bc68883590f7a0b7c5af8b5b0e72164c1ca42c188660da2003c197064a08449a989a504ae0dac65a92cf0306018405d869f0f9a1bdc00386611b1249541608d4c800f32d41929353259e08444d2818300c202ec35287a90e36064c12b8323000e336416f8cd0800f32d41929353259e08444d2818300c202ec35287a90e36095c191869f0f9a1bdc345819306d6193c0038d3524aa00ec1108273054601dc64b813d248e) (ReplayFast.packedGroup 6 0x1d1c0b5864f0c7e326c58183592372140433b4005877a097c0b5808f00c219044cd80bb0d3e1a8435187cd0f9e1ef434586f70d7e1b9c3a386d5058200142ae8dbd1ac21314900821f1b824bc4192855b06c646fc6dd455d82d608ac622899b077a023c320864305be2e040b6800f045e09546549369077a023c0b582df02da00040778643114618fc5c1800700c2087c9788077189204ec09c8d0a800b0b041de808f00c2266c05d869f0f9a1a2c12f80051b7a35846bd821f0aba46fc6dd803d26e601ea2aec0990c82190c2ad8c4e800b0b041de808f00c2266c05d86a50f521dcc35187bd0d6605ac0028d7319aa32d2002c2c1077a023c030899b01761a7c3e686f704be05ac31f821f0aba02645bf855b000a2754624c6410c8616d45c083110551001612f821f011e018405d869f0f9a1a2c6248de3000a46fc03d8dd907a637d22aec2c102d6001c31f82991b16276c6bf8c4507d201bc2ae8b4b0cc223dc06c80ed1a212dfe04c80bb0d3e1f3437b86410c861ad40de8c9b049a130612882a285830ef40478061133602ec35187bd0daa1a843e786e70d7e1a7c3e6868b04be0ec416084c105be3584262821f0ac64bc2260c5ed0bea15d40b5808f0c7e19043218b811706229c0b68b7f001e03cc2da822f199e1304128825500b632cc66dc0e701510b064cd83bd04be023c03086410c860b046b08d7b098a087c04c8563189f1ad440ac1bd049a094493342c1877a023c030899b01761a8c3de873904be20546b98d51189e0b0265ac5011ae1313e06b8d2a902b05ac1de808f00c2266c05d869f0f9a1bdc12f821f19360aa21dec187077a205212fc16b000e190412f8da5147a365c66b843d186a35d42c98acc986b0a5492f4a3d842235546d2864f0bea17b432086430762158c2ba8c3516fe273c10e8c4f0456164c1168d9b147a49fc13b4c4f9aea0a549b0425f82d6023c0308d91030e369414880bb0d421a8c35287cf0f7a1ea435f86e70e8e1acc3b9825f1b2e335c6279353196a35d2627cd911b4a061c0b58d55189e14046d1425f9b22061c04780611b4a0a4405d86a30f7a1ce40b58cdb26a635d412f83d11b3d336e6d28c37087e0b0266bc64125d1164610f8590800b023c03080bb0d421f3c3a3816b006a001401b83f319ae32cc20382510161335e047806102d6087c64d9268989f125c66d4c37876217b42fa85750c7e36446aa8da51b4619842b18c3684bf023c030927501761a8c3de87390d421f3c35f822b02d64d5412f4c479b2231346d2436793360d9c929473580f61a2c3e68735076d311621f8c45188e313c6268b4a989f10f46de4c4d8c7e190c16f86611705311e21e8de2988b10f46bf4b8b80c234b25a5c6410c8637846c48df724020b7c5a58de88cef05ac0478df71b1219dc6f489ab86ca0c9240ac1870312371a105c20b01751976143926c8c6b190404c92f511dd10063e787468677026c200425fa4ba05b20e5c06101761a7c3e6868b00f6000c35a416b84be0cec32e82110cba4d4c0b581cb0c8236f46c89201134a4a4431a465d82d6097c31f8165135619748dc8d23092e205497792730e32023c96982568cbb05ac0e586411b7a197490092909357072c262465d933618d60b5825f0396023c0308dbd092e337c6e280f5030a050494a416b84be072c0b58211077905ae1d886350396097c04780610bea17b431f8643098a15d421b82c106ce1ce43de86a3017605ac12b91b91a1e158c10f89aa877b18fc8dc8d1c858310dc1d880610cba0d7c1b28b87261e0b041de4b878c822bee04d84048cbb10dc03083b7077e0f442b18d6e8c6b10fc12f4367850a0a3c6aa41cb84be072c19dc0e104af18fc8dc8d148397072c12f84430c7e001c28886410136110c2298400839b0f441e78dd28397097c31f8cd704be095c0e5863f000e10b428882df0c82190c1f583ef08a62dca0e5c2570512061c12f808f00c202ec35086a30f9e1ef435f86e70e8e1acc0e6833b0396376c24b8ce501ea04b40a08de68677073412b8289011e061c03080bb0d461ef4359825f00c20cec07a812d028237d219dcde3092e33aa15dc187011e0aea0e6c2570512023c0c3806101761a8c3de87390d421f3c3a386e70d7e0b7c12f84f10c6a0cec0e58c4d058207341db42c187a2379a0e6c6e7011e004c1b3823509b616348d641cb85be0a240c3808f0c6a18fc32086430992130c160859307ea08d445682331716101c2d981c1039a072c128865d013e1a246228c4700aa02c219dcded04ae0a24047818700c202ec35187bd0e721a843e786e70d7e0b045c34257830e097c04786410c860cec1f4809b2402110c2008405080e00c41b7825715f6493c1268251189e31246b38d971b9a087c01e8ca9260e34ca627c641240210dc6ec8d21098200f434d80a095f718fc8dc8d1084af110c04d8641080a0dbc1af802524020c2c0308257249e266c05d869f0d461f343de868b0e72130457d8d451acd2bee03083b7077e0f3c2b18d6484af110c04d8641080a0d7c1f4806113b6313c39c87bd0d46095c05d433b84be18fc57d833b0866335e8dc8d2686772bec148818704be023c03080bb0d461ef439c86b306764d4c6c18cd71a5b35fc24b8cd901ea04b40a08d8699af4d4c1b28c4f80c20edc1e88d8686772bec12f855d189e)))) (q (q (ReplayFast.packedGroup 6 0x94c50545e5902a35d22c8cd731a9e019410d926887df19043218b5516b6131c2c98df68577349c0028d150e360aec62f80690096038c68d8591000a317c02580690bda17dc37b84a0857720440c3808f1a1e34bc38c8c9500ca037c05d82bb0d46334c3de84970e724bb469143eb8132193c32086432546092a1b4c36904be20521b4c64f04ee00146348d751aa2362466c84c7057a1a5c4ff869f192d0a7e025857d0109001e025881505be03b431f91b91022061c047864f0c86131c6b88065000e1f3c35086d30e2e0fac05d83ef06d20a7c1508db524da1a7c18b827314210da603482df01da18fc8dc81870c82190c5ad832107da0da45a8814d262a020a1f7c06901da18fc8dc864f0bda17dc1aa815925050fae31f91b91be219342f286410c8617dc21783ef07d637845b983df084a47b46eb848b199a11e45bd4007811e1afc373867f000d097e16f8811030e023c32786410c8609dc12f86ab04aa037c505883b141e131c1f78d71017607149b1425f800a190c8e1825f18a5205616f80ed0c7e46e4002864f0c8617dc6368da300d2131c34b88a702b21a7c1398d3914160964650804b015a491c04191b30e0e32ec6ca8d9f08f22dd23a3c04b23a51cd635280ba8e374af4327835900211bde0a8932c8da3056499646ab8c9e09dc3218ca11962131c5058c970d2e1a7e02791d28d2f193c1aa80108cff0944964467b8326127a33bc59326c90d9e002863f18ce316464491c3190e0af41b34635800a317a160c2c11b1116461f080848ac310fc06c44c5a6020282202c04d00964caa1b4c4c718960af46b843678cc22ce2192c0050bea17b4320864318ce31d46408c8905be164c5c091c3092e15d42b08c7c845f04e400d91de82ef360c6c584331aa2019435186a50f7a1ea439c877302ee08bc6c441779b06362c219817719e90b066c585f50bda35fc2ba82c11af90ae60a48080845f125c6bf836505820efa0bbd1c91af505ae025932c800f08bc00781c502da35ac2638d70800b0014108816a800b0d9c0b58005000e18fc321817706d233d20bbc00519ee33cc10f864102ee48041f4816b257217d42f692530aea46ac4d8897924fe4a920bbc36702ed07363d486aa82ef05ac003863f0c860da4192416b800a05ac1b38cfa82d70014003863f0c820ae4900817726a613140e6816b088614442c8926b0a4633ba0e6c6412402026c00280070bda190c2fb81cd0cf633fa0e6c6412402026c00385ed0c8617dc31a8405000a01840e64635800a018493581cd99ee4b3c68380e1086e02ec35187bd0e7210ec61d8b8682ef190415c9201000a01840bb80b3017205ac2218b870b220d7c1b7926b19fa33dc67f8cf3039a00f410f873482ef204432082b92402026c1f48005000e190c33b8cd719fe359c070926b02ee087c07c86348cef0ae432092010136001c2f686430bee19dc33dd26b080b05dc01784050886129233bc81107d200140308d0719ee33cc8d5843701c2087c21d8b8706de33f41e781cb0d06002c10442b98cee266c15c8367000a341c1928cf71a0633fc6798093086619ec0c5816b092e334233dc21f01c2026400280610c82190c05d869f0d461f343de868b0dee1b5433d8cd1057a2054103467b843e038404c86410c8619ec016871a8cf701bc04c800500c219ec9bb807719e200d401e81d300660db467e467b800e01bc6a642b9857219de9a9836706490ae64cd836707624b44002863f1a0e340c67982b902d646e467742b98126001467b80e1057118d66718cc9057a04f494345918bda17dc250455d87da26ea262d275134a35d21b3c00724e10c96002836a8583362c2b18d5084af4a7c345416b8316063c674926b1a090016003864102d60014070825724f649fc9759253147a365c21e8c351aea164c19289d084af0014070816b0582095c6238da2864b01cc1ee8bde858305ac00280e10c7e49ec12b8d911b4a35d404a8da3249e198461b8d9713aa00140b5863f00e60f745f1425f84aa282a008cc9b16050016002863f25b2004421b843304be46e438c425f8c824aea008c63f1bee46e4697400582d6097c002925304220d9c008859100c201c42fa85ed0c7e190432189a713aa27442da822d0b261b444e74011800a08441b3925304be05ac0478165000e01842fa85ed0c7e19040088c351aa2087c4ea89d10b6a273c2ba83b113b619fc96580bb0cf6499a008c0070c7e001432180d70681001612f816b011e018432083bd000a4d4c4d280bb0d421f3c35f86e70e8e0b04008855d098a36f49008dc10c6a164c19283f70026101c118825104aa329c07380ae8abb31144d283bd011e190432182df1702229c0b6800f01e603d4117825104aa094c654855d19c231342c98b4b092e376a008c2c1077a023c030825f000a4d4c4d280bb0d421f3c3a3869f0f9a1a5c0b58641002213144d58dc1013649fc21d88b1194d004616083bd011e018412f800526a6269405d86a30f7a1ce435087cf0dce1afc0b5863f0c82190c16f8b811706229c0b68011001e03cc117825104aa094c2ae85b5077d15766678cb31a9e016466d42c1877a023c030825f000a4d4c4d280bb0d4a1ea43b986a30f7a1acc6bd82c11b1605ac5c5850116950b0600293531af6362c1de808f00c2097c4d280bb0d4a1ea43b986a10f9e) (ReplayFast.packedGroup 6 0x1b6612a8f308da31b44035815102724b7c35946d181ee1ace78081791ef104b60969086845f01ac0c9814d045d1aae11886e70f9e1be4151867f868606c2119c25504a63c22096c04b00d61bda040c12d010243fc89a9047223608cc847432181c619fa119c2331e6e0c84868804f23a64542190c281011e071412a82310dce1f3c37c80df04360a92119c069009620ac8a84081810240e487691131fe2023c0c382df01ea019414681c5057a1baa040c2830466020419090351fd6061c07a82bd0d5642dc83b804f0da11aae03281bf04361b62190c283012207141908fc91dc60b7c11a86e70f9e1be47fa8fd304aa037c34f81591fba086c151834305a10c863559019057a062c0e2809105060b7c11a86e90dce1ef43e786b30e2e19dc190813b0e330d0c35fc2d1210d1aae15e81c50122019414186ab1de6095411886e90f7a1b54936821b0d7e013c81346ab857a062c0e2809100ca0a0c16f8718810301a48158f1302f241bc7ca80e9009a054c040423384661aac02590770da3474c88b46ab8d561b4238dc04b01c601a496346d1a032012c35fc06910564102355c1c501220a0c16f82350dd21ef4359804b01c601a496386771fea1d1c7e94677830e019415e934e846708cc81543ef80c64a4a119c04b01c601a49638fe501ea018c0c390e505be038c1419293046504b633b812d21fe44d4823911b1d4a03840e2808f043e0a041f746a581ea0614351c0e100ca4aac98843ef8d560254128825321a2015466d412d8cee0fbc87690e51cf640ac7f282df030e03d483780610506039411986e90f7a1acc09642338122025411a82330382094494690ae87df19dc032828d0d460fbc15e8fc91fe238e47f5808f030e0b7c0e282350dd21b9c3de87cf0d1e1a8437c86a5200a3f4c07080e5032e1afc1a181b1027605549888f588d7f038410f828d054609449238f592006050c98846a581c202ec21c90068d470a3403286a31c9640e481a8fc901c2087c04881c5031649b494390190daa04f43de8f650dd2491c12882308cef1afc352867721da439473d902b1fca3c4c141809105be061c07a825504661ba43de86b300c204b60968141221119de15e86771f911a9635f86a50d7e023c0c386a321da439473d8fe51e260a0c16f806101ea095436882328d47061c0478065051a1a8c8898ff105be071438cc0f50dd708d4368d2d50dd11a8e1468065030e023c35182df038a08d437487bd0d661b54936821f1c7203d409946a3851a061c7f58e87043e1a8a35fd0ff226a411c88d8ea51e6e0a0404781c5043e038412a86aba5c208c2352d02b1c9640e4779903500ca0a3410f808d04aa2ee2351c0e1250e1a5e0a091248cef023c14682bd1fe238e47f58ee3043e038416f81c504aa4b8411a45e58eea1c722c8c65506a91326896821f1d350fbe87b82bd1fe90dae38f874c8573013415c42c1a4d617b42fb82c0800f001c1b5819d0bda49ac985436ba4e2001a1b4c00518e10b06938819d093d05ae2c282d2800f001c9a9836b02d636a40b5800706d2001463a80e900da0564040804d00964d44661416b87de0da4003806d058213242c8816b1b7116460748159253113261b482c101d2001c036864f06aa05640448081003a01b416b857f0429130e036819302710b061b4800726a6001431f8c8923720b021f7c369000e4d4c0368d79000a31a4074815907de02020b5c16b1b6110160c980d887df01340258cb902f232721b4c0070c6a1014075806d23990c960e881f8857702ec35287a90ee613f2003c00705760dac67c800504be316a15dccef000f18fc0038dc1057646e46b08dc7098e0c946d4436780a246ca192cd91000a31d434f8d410436097c6c88d410c9e35ec139825312e50aee0038d1c82ef01a40278084800f18fc15d91b9000d05ae320864305be19da008c4c909861a22003c2bb000a001c6408ded1bd21984008825f1b6100460028c8102d61a7c6d84007800e0aec00281770022321c6da825f81d201a404c86410c86056434f825f010105de0038177064a362416f859316120fba192c00700210b060028c692386313464341779bee00462638010800f0aec4088187011e0014327834306aa001c6408d6b1b3637a4034869f00ca4b646a3821b06ce0c94655416b9a8e366c327863f0c86360c13982df0dd5001e32783550576001431f800702d605dc6338d7100d2131c33088f3064a0b020bbc16b02ee01941608747000a470c64386610c7e27549ac9332858310cc0bb80991022061c047864f0c82190c1f580cf01860b040ac869f04f6093400e808086cf097406f9268858300148e18c87266e02ec35287a90ee614020b5c177068620440c3808f000a32246fb806902b21a7c96c82c102d632ca160cd4f01be09742c8417781320014320864318da03a40ac869f02ee097e00e804b268209320bbc005254e31b2003c64f06aa0aec00285e50d2e0b040bb8c671aa235c412f800718990b063278355057603040c9836906ce1a7c13992c882ef0aec2f28697086605dc160874706cd0c9602586d085830aec219817701ca025414c86410c8601ac06c82c1064a0b7c2c9800717010b0621e82c082ef019415d85e51022061c047836904be327406f817701751a5e002864f0c8632246c5935f1bee1a7c26382731a9e)) (q (ReplayFast.packedGroup 6 0x18dc95747d58c6e46723e7c05923f90a7e034829e857f023415f47cd850e4c323e2c63d24911ef600291c28f7701640f947b58c6e48fa3d7c63724611eb6321920880f7018403d407780c201da03ec06100f901e6030807880ff018403f459d8c7216722cdc6390b35165e31c85968b2b18e42ca44cf8c76133a265c63b09951536302854c8a9f18142a7420780ca081a050c08d014108c6048823082db023c0b643bb80ce0eea1dcc06707710fd604983f4876f019c1db43bf80ce0efa106c0650419082603282088267018c099412f80c604ba098c063026104ae031812a87e7024c1f943f781260fda23fc60708fd11f6303847c846b024411a43f981260fe2315c6030c55198e31b866285c718f417144d18c761342266c63b09991eae31d919e85d318f417442e78c7a0b9a172c63d05c918be301862e88f7181c23d46658c6e1992334c6370cd1154630285508a9318142a4454b8c0a152a15cc06b0571130e0a784c28f531f143da47958f8a1e52381c7c50e051b7e3e286de8d771f1435d47898f8a1e223d3c7d50f751d3e3ea874e8de31f5437846c58faa1b1233ec7bd0cf91e063e68bae8ceb1f3433a47458f9a1e9a395c7cd0e891ca639587288e271cac38946f58e561bd2371c72b0dc51b3639586cc8d7b1cac35e477f8f021dfa3b6c7810ed91d763c0875c8ea71e043a947438f021d0a365c7810d951e863d787a08f2f1ebc3cb47518f5e1d423a0c7af0e811e2e3d7878a8d031f8434041cf8fc2073a3cdc7e10f351e463f087908e3f1c7c3d647778e3e1dda3b1c71f0ec51cce38f87328eeb1dd43d547738f521dca3b0c7a90ec119e63e786788e5f1f3c397464b8fba192a3e9c7db0c951eee3e9864a8f731f6432547b78fae192a2f0c7bb0bc11ec63dc85e08d9f1edc2f046818f6217820e7c6cf039d005634080148cfb19f400a46798cf2005233ac67500291976032865c9607038c02592a694a701a48ef4a3d832a294a505c61f248527fe04c921493b7016490149cf8132482a1fec09b07f902c604a80b0815b025405643ff81360ffa201c09b0805168632085a0842b01b410a421380da084a10bc06d042d093e04c824e848f0264123424981320922125c099049526c604c91a8849b026412646738c7e19ca337c63f0cdd0bee32182fa8cdb18fc33646718c7e19c2243c60d090d0f2603783c8827301ac09c408380d2020a044c069011102ae04a80aa8153025405440af812a02ba2acc60b0ab11236306848c8913183424444858c1a1212245c60d0915168e32085a28b4f19042d3459f8c82167a042c069010918ce30486328603190c18042fd8c860bf217cc64305f126ae04b919682e3025c0b84175812e05d24d3c005264926960a5935a92ff03ac4bf497980da46424b9c005191123ce0028c8691630014642483b800a3202408c00518f91ce60028c788e3b001463646e7800a31a2372c00518cd1b560028c628d43001462b468f800a314a096c00518b502ee0028c748103020405d812d211d13063728230825b411c2d28fb1025a08be0bc8f36825b04b40a79150825b064c6df87388177020409684c1017640e4792822f225a41f4086c06b0326053c09c40bb81764064837810d20ed0ed629a837e821b023c14182df038a08d437387cf0df2396c10f80e11e02095415240bb817640d478e85a502f23e7a05dc5a503260a0c035809101763d948158e4b1de600e403281c501c2087c12a82310dd21b9c3de87cf0d1e1b5437c874d24da0a8c09d810d062a04e4017871c817702442d28193050601ac16f883b038a08d437487bd017604e409d814f102102ee141809105be071411a86e70f9e1a8437487bd0daa1a3c33e8065030e00bc07788a301c2087c05d92f1085a156c45881790072005403d83b507960f2479f48b18ab610b47698037002a01ec1da83cb07923ef2451ce2102f2382a41dcf13102b05e47ca45a5832601ac0a3928a898302042609039222644b483e806b0326053c09c801b02020c042d244c18102130440a9076905714fc0194815902a053c88b48158326360439cc06b0272006c38b44c1825a0204260881520de406403587391ef2052c8434815a0de40640e2806501220a0c035818705be08d437486e70f7a1f3c34786d50d421ce47bc80f70272068472d80e1043e02ec978855b214a10d484d91bf2146425401e83d300f51ce61418091038a0b7c11a86e70f9e1a8437487bd0daa1a3c33e818700ca03cc72d80e1043e00e405d92f1002a01ec216855b06be0ecc1e583c9213513060488283025a020426081c50e7204ec0a7814710221ef4374823505be4102408c68f1d363eb43a6c0e126211ce60c9806b0272006c08083010b4a064c68087168e3b071403280910dd21b9c3de87cf0cfa1a3c36a86a1002a01ec97880bb07660f2c2ad842d0792414238bc0e5012a02a40d886f70cff0c1c13945a581ca025416f80ab015206cc0d884eb060e195c2f385a514f9130609680811cf640ac260814f21ed13060c980e500d604e426081930cfd130600d8d690982088438b44c1803603846b480e50982070438bd0af0def039404a80ab015206cc375c2712345130600d82df01220a0c04a82350dce1f3c05486f909811b460358193029a04e2117c0f702f23e9a096c081045e04b480c86d1210d) (q (ReplayFast.packedGroup 6 0x1f483e46eb806207e21f7c0f5170d01f681c8d99032a03941a886eb0e2e3fc47d3813d007201f410e83ef21811f369918747a3d2005203ec18501ea1d1c5c0807c8e8f1f3402b87468f9b039405584250e8f451c1e9913a8d4710f422f42338d5620ec040823321ca360474386a31f3e41dc38bc1950e2d1a8e83b903501e61bac7f58185027a1a8a375c35101ca06546e742338d561a9407382330436087c73680550642015463f883b01521ace13886568643039c21380aa8467039c1198320898300c41d5423382761a9435582331c9640642608155204e1f3402a8c7486430204119832120311aae02580e3239d1a96375902a8bc31c4c2f044c98dd60204119821b043e1a942648d271a4a396c8319087009e1acc0ab86308993087c3558b7b09920d440aa82d08d571aac79881791f591aae51e88a28d4b087c10d86a50e8e396a352c6a50d551c6e09d81b08d57086c264897f21911a961a8821f04362f8c0ac8e6d01ca065441d8c7f07df318c63842338dd6071411980e107de1a943558f008da7139c61a46a581da1a92355c25518b11a961f7823301c21bac0e2827f01021a94355813b02aa3cc435fc255006e2052355c1c5032a1aac35f46a587de08cc375871b02761b4c09d814f0f9a095476986a51dc51f360e2827f0f9a08c42ad86e9264e311238dc6eb038a08cc04081950d560fbc35f46ab81c209fc04882550d551b4e0e2827f1e623eb412a874d256608c21f7c23301c21bac36983ef0e363de462f8251188d1f8617086888e37050c85143ef8da608cc37580810e36421c260906300aa038413f89a51fa6061407a83ef04a2039c4d28fd3015a03d40c28425212a00f45c343ef838a0fba3edc4ed0cad1c6e36982330982418c02a86eb038a09fc7bc874d0d164cf459c82308da708cc37580810da631e409d819501c200146d787db0fc2432238cd1e103f51bde1b683c88da7065407086f70e32318c369871b248e0944626834301ca00146d78c708e371bdc369871900aa03940e2827f1f5a31b43a646d38e32015407281c504fe055463e86d324fa4c2434982310e3609446254c7d81ca071413f93050ab63114636c68b267a31d41184c4581c21d3403f871b1f820f448df8fbc8e33130486484c102aa053c7c386a51fb91bde0ca8be30dee1c6238dc0e10e9a01dc01e8fb68def01540028daf0ded1c665f190c90983038413f825318890c860ca8c6c84671bac0e2809101020c8409d871b04663c0412a80df0e321302119c13b0466037c35fcc3b1e6108ce09d81c5012208cc70582550d7d08ce09d80e90466013c953471b864231f438d8e5a98fb0c84040871b1d3631e60728195027631b61a881b08db331a419c46bf89820d0c1688e9a8643020435f80df06423c0470580df147a3cc2190c6bf01661bac1908e5b0db21d1e4bf90628db3071413f825304621ba484392db1606055c0a88f790db23f4a190c0db0dd602041908c6d00aa1d1c63ac25101511d1e04086eb064231b405980db038a09fc11886e925b61d1c74d4c71a38e06da3a3cc7f107606541a887171c4203cc3a38c63238e06e2636cc7f107606540e28c6d1c421c5c74d4c6d84fe39b412982310dd24b6c05980f31d3630ec3a3c14f264638e2190c081032a036c025832123da054c055844f03650c8619087470dd531a6311866c8e8f071413f82310dd24b6c0598b03029a05647d68ff50db303cc99146bf8dd6071404880810e8e1b647808e5b04aa13041a186b318d21afa62dc0f702711b660e2827f0db2382c12a82310dd24b6c45185a51c7230de0c280f526451b665bd82330d3e1b640a68f3104aa071413f8c368db31a7c0748195038a02440d883430db21302119c1c50466316261bc2310dd24b6c62d47478dd602043a38c371cb62c0c634c157210d30de0e28091032a0394923825109820d0c0d8815302aa3a6a3a3c6eb038a1d1c72d832118b11f6e0e2827f04a630da3a3c6eb0e8e1f6a633c36d07b60eb2631c05501ca09c405447db81ca317c12882530fb639b262fc1c518b309fc61b474786421d1a529d1e30a9d1d1e37581c504fe08c437492db0e8e012c7d680f314a631647fa4c5b9f5a3fd40798c59830a4c8a375c6eb20dd315e2ab83ac98a71d942654c4f87b615c24edc4270cad18c63e789db0236155407e86010c620b5a626c27f01220a8c26086fb00064c9c03b4c4b884a02b2624c36d0759311e0298b08988b070401d881584624acc03b43ef87de08c2375c0810dd63c4c87b8c3b02aa205261dc351032a03b40d84c37a5c208c261ac64b17171ca41a34b7f89d606da1b9c37306e21802375c0811ad635a45bf8e7b1716088485790f706a201540728195015202ac37581b6971743dc5bf8e7b01c202040ca8d6b1ad22e2c7ca871782aa1c5a5c5cbe3029e2e2c7f24be386a203940ca81b09773188c5d7c5050cd92e2e01c80f3030a04f45c3c07717031a2c357932296ff1d1c87b4081800e02025bdc0e916e7054c02692a696b71f4c3bf851496ab03b422f41338dae47a40994b5181ee2d2e0a5811a96730944584c0e701511f8602a86f68fbb050c892471780a61c5a3edc0550151130613f84c0898b023426246b580ca1ad2105c0650415199e31b86668ae301bc2b8468380ce1a0a3ecc0912699140621c85008faf) (ReplayFast.packedGroup 6 0x3722045c12702d2136c30a82ad013602540458099012e08bc1728f6120663bc43868711007e1c0c3b68dc720260b3445a87f11176476c1438463095a2dec72384cd1182037403c843109f64992342c02702d2375c08688b2863b031c01381671a16212c09c80c9063a06b4293885109e20d0434281691bae025c0b486d111ce0c7c80946d182d2136c23184ad099a1dbc38987c508b22342342c89102d2375c256845911190c7601381671a16212c04a809710aa043418e889713850c764368615055a05a409386850637025c01386d1021a031c68581390276026c04a808b06160c7c18d831d116612a425987f311ce188c33884971c8a41047778f5f207e00e406e8079085e499242ac16710aa212a430c89702d2375a42ac86d02d2342c42a88609baf025c80d4dd3858e18a46e7c6870f9521ce0b4868585ca1a143864855812e12a480d4167818e009c42581390192052c2d2816706160d0442888651b9e11a42429089108a180c31e82ad10da136c0b484b305ca21543898399073a192c42d85af10e5373e013801902452146282852682cf21940b3884486af2dec4604167818e009c4258139029605a41ab85a502cd0d5e06380270272052c1ab8019060e048c2348485012e026481880951dde00640148839013e096442d9023074207ea1abc5a5004e031c09c814b06ae21140b3c16710a1373601b80790d360afa46dc8db095223a244bc8910952225a45dc8b5095222ea6e4cdc9095222d418688909b9322ec18688969b8f1854156830d245d3716183835c9a4b349423d4dc18caa0d72459c095012e270a454c7870f4e17542a548a78c3e18ca3f7c1791e050c4e81e8f2b02f23eaa0b3d081061a229c6e081670fde026c04a808b06260c5c4598b7b11523be48438179098e3dc48458149092e3954844908501ba12cc1b2842f2539370604b901093873ebc82181791e6502b602b80ac937327344e18385137136fe24f84a1088a46f26dec5ad045a1f4498f82e283bf077c0f086009b771d9c3bd85169b730744109467580ca06fc33a4db588660d942b183be9b63024c21887809b5f066c17b92449b53185c3324da5832e03626d1c1d3048d1f7e3ef87be9b3f46943154d9b88de12541bc8600859701ac165454f8a5a153a6cccd7901b2025c8fb4d9785b2365630f8d869b233e842c98fc49b173b540a08ebc9b1304f40a18ff29b0f0b4431942cb80de1272161c2c30ba60b2a6c1c281050a3e626c0c4c707e535fe02c81209afb164c1fa4d7b8b26170a6bcc099052a03626bac5a1240135ce23c84ba9ae30d8c33c868c9adf1c8c1a34d6b80c64a526b4c255038a4d2a6b3c05d0aae07e2052c307014a09da6b2c27f0382094c1184d6181ae0314109801d0109349e2208d269aab066c17b8d51852a0cda364c2f713fd05fe273809f082e1b240bf4d4f863e18b48cd92289a9b46643314d47840643c26a2c52b0a9535063c887849a731dfc3f44d3389d2195a697c4e90909049607c9244823f049400d811e9a5b0a5419f4d2b859e18ca693c37507910ebe3c4879e874f0e9c00f83ae9a4b1d743e94d2389ea135428b4d218eae1e1c2a485db08f5347618882e69a2b0e842454d1188d21222687c7b90f42166a685c469090d34161d085589a03090417f4cfd8a66167a67dc30b05f533e636587d299ef48443144cf189ea133a677c75d0f9218a2675c6110c5133a614a833c99cb1f043144ce38ef61df43ab87c308fa17443144ce18a6e14d40194cdf860a195a658c4d71961336e9a1834699b31f0c3164cd78f421ee266ac30b068d334e98f86c299a309042d04ccf83a60922666d3350c5133262708cc3811e02340be4cbb8ed21f0c3144cb9887e32d622e80d8996714b42cd4cb188c61342655c29505ee4a3a364c7510d911cf6032873d25f249f497e800b041132a604a80e501b1329e00d81f29943015c0554c9d80b207e264dcc9d030a326a64ecc9d1f8e06348254c9d8316061c0c78fcc8fbb03b43ee4c9b8312061c7fd42578772095c03d4c97832e03b42b04c958a72167a644c0df0816010c2624c87990a45041e99138990b0f3c1e8913c845f411c1178fb099033d1c2b18f3e98ff012c0554c7d804205c263cc19924dd31c6311866e8257062c15e812a8d7f038410f8287038a1afa636c1630271318e01d807a905715044154c5f8a86180262cc0d303610dde1bc83770c0113fe3b984fe989b10f41e44c4b87ce0222622c46909092f8e23184ca970f06fc9bb9285040d2e06035819f01b12dee31185050ce12d4602c8b509673068409c4a3da45a0d12451c4d50f6d101603584048cef1ba496d8676902b035c22f47dd8a4606da38bc1a3066d1c1e19580d88c6311a4383423386c20eda03ec07d225a01f4119911689930dcc1d643ef8a66169a119c07d09924102040d18d0872462a03ec08100fa08cc876907d20723c9451e8e9101ba00dc0bc8fa7134a3fc40c2863107de05048a3463182aa36646cd821d2182016431846ab8612471a352c0eb239d1a5e276848684671a9403e8081046640d47799019038a095406f8a3d1c96087c62c42338d4a01f404084c91e3a41dc51e8e8704661a5c7f589a50fba3e7a119ca3d1d0e087c1a880df04663fac0a782d0846700dc03b868b0d5e30da03ec0810d5620ec11990ed1d22))))) (q (q (q (ReplayFast.packedGroup 6 0x3452813c6110cc5408e010801702350fce1b283f2a033061494b4c7d819a31f2809c6230fe9401e7098dfb9bf605e471e50058026000c12b48c18b6223027fdc4d50ccd3f36345929f076d3a9675290b1044243ba752c21d1c5f087c86148e18b0a214a447c06f00da01a473c87ffa15a0884875457f8afe1ffc30f87f510b92076037806b09411ffe2c28853094e21a22bfc57f027616143ff48198436087474947ff80da01a400b80230b0207e43ff8e7d216200ec75290ef221a08840708285119201da3ffc0170046187c2c081f90af620743ff821d10311ffe0348e6f043e1ffa40ec06f103a20a41028e2f111e23848a04e2f80de01a475d85631d65238600b802303f201bc070888f21b63a949bb88c9a6ea0a92447c821004a005c1e7856322fa1fd41d6457f8afe1fda40cc06d00d239f400b80230b023a4c0fc821b1cdd1ffe00b80230b0207e4861457f8b0215fc06680bf0372187c0348017004607e43ff888f20ca397410e8818912b087c0a18f82911f22542c2888e918738bc09f8e18912b187c3fa47ff802e00843ff88c311291ffe03690708aff187c453806d00d601a40108017059e15fc3ff8e7d1fce1fdc09e8f9711871fd409047ff8042005c3fa8121112a201c40184a70b0a1ffa44ac06d00d601a444a8e2d02863d3a44ac06d00d2050409f8e168aff187c45382cf1f9a15fc3fac06f00d611a4250457f8fea15fc44788071006129c3ff488f911e12bc25588c8911f237425a88c28feb1fd47fd889509562384101888e912b225410188f89ff7209c25588249f9b229c1658fcd00d2034406685111cba0d449104fcd914e3f34167806f00d6008400b861f094211a40908f5b1ff615ec3fa4ffb80d6362410f88189f9b0b3c06680bf00de01ac01080170af61fd409e861f094211a409081b31ef51fd63fa8fcd0ff53fd60358ff100d239527f8cf71027a3f3a099c13304193fae06680bf036535366a687789fcb1dfc91e4fdd862e1ebc1a28fd38e521faa7e6c20310153f261968fc786060d62771cee30fed3ef603a8e549f6301bc8424faf843e087485d4fad80260efa7d3c017004607e27cfc2810d691a0e34182089f0f06140c3922e9ee748b41a34f65860a0bea7b0c361079a0eda7acc1bf1e8f0a3c1044f398096038c0414f37a3ce0f22798c5731b713cae92092c09e4b0fd42e087750e9505b6263816c9e3303940544f1381c60212780cf010db53c2611886ef1e031c7c2e04efb99b618ba779c5390ba6174464a85a107d208ac265921f05c53bbe3dc87a10b291dae3d0876a9ddb249c0888abc9dd3009400b845908a60eaa771c11110b93a9643781eb10313a463e087870a913a1e26d863b055a05a490c4e7b8c860c0c32b4e5b8c4219b26fbc5af1bed392e02680869c8f0e1c71cc52d0a9137de1c285489beb06546bc4df1870e34826f6c5331bd308ec2d04de78b66027c6f1c7b90ea2105a6f0c4d509ea132a6edc5b103d60a741344dd9862e0d1a6ebc0570161374e8ac8e9f079e457a6e4ce7321e60f3c87a4dbda1c643dc2c990fc99af037401b84c4989f13c428c48f78c3614bc34448e78616236e310866e91a3097478c48c183d615423d8c7b1117f1d7423d48bb8f4e1f043174839861619ba166c2cd107122e630a88b58c064cea41cc89f107122ce04a8019013200a40fc8278913f0c1c1ab42cd859a212a44ec4e91a15225e301831f0fa9224e0d682d690cb0d4c32b43138c16195a166c0950132025c16688650626025404b825904a63bb2166c251003200a40f982cd10cb05a4432489188c611f2444c60908d2342c30f8d1109421934627486187da166a189ceeb04ba40ba166c0950132025c774901f04aa4082045c0c7004e04e40458889059a0b3c44242cd8192031c425808b10c20c4c1a08623114e227447882ad09b605a417287110eda0b342e884cd111b13c433642cd9096218404588a7113a0ab416688f0863700dc03b4313804e031c09c831b06261694840488990c2022c01380c70272032419b831b114e221218dc14f02960c6a430c08b10960c2c44488612442227418688be9113212c06380270272022c185887d113a0c7c63889048e1f1e84387487d859e229a0b3c7b90f161522045c0c7004e022c0b3830b027221f42c8c6550b22053c1ac487d9096059c1858c7110c121ce3d0859690c3218444f831111112186186831f1181215600c802903f11fce66b859686af025404c827682cf212c04587f302ce134c09386030c7a1e9c32587010e260b940b483571125211631e87a68fe7022c32a809501321fc413b88390b5a21f23f8c09b0132168a189c095012e0c4a1abc615058d0c7631e8dbc8637025404b835720250b36093887282cf0ab4422408b818e009c4258139024e03240b38d0b0116224c15682cd06360c2c1a0831d11b61b4630a8dd2863b06b4428431b818e009c4498d0b02720c7418f88f716f623a446d86d10636375a368c09501320b7c78f81791f410c7604a831d06ae06b446d86859f6605e479c43579ee605e477d431d812e412446d81ad20250b364258893024e371c45c422f8e161c02045c0c7004e059c685884b0192025c18e8337011622240b4822f16f6227c1889013021a40f2117c0c7017a06dc430408b804e031c09c813b0d0a022c186831f06ae) (ReplayFast.packedGroup 6 0x3f6a71bc0bf002e10940554c7b80de01ac7ed90cf01e204aa28dc8e5046a146c0e448118a460b2a28dc06f0a3631ec1a8835300de01a440880cd017e01b403591c7036604ec64380e11c6e0f4c7fe91031ad245a271bc0e100de01b40359001220e45b46b4c21f05023e4263dc06f00d22044036806b190e146c6b49001220e04f4078874d0d161abc095916d23a2471c29182ef230a31ec8294d6980de01b4035814307a63ff488180f10e9a1a2c35791d100de01ac7fe806d220604ac8b480691022471c29182ef22ee413463dc189264531d60c58f6e96ff033405f8b7e91cb01bc83d81c900de01ac7e880f100da41b4085823520560334010874d05021a2c99e86af025642344728eff205e36bc922907505b635a2472c1c9046a01bc085902b00da41b43a686930dfa0a0410f80e1017e005c63a48d980de0084140828d050e44cc6d791109143276c788488f9f3a01bc4478327843a42fa11ac06900de072411a8e9885e302440e28678846b01bc0348eb300d201bc0358e370796033405f8025002e04fc4508473094e11e42568ea907523e2c11a84eb036e06cc16788fa846b01a40378c7b1022195c034806f00d638dc078806d1cf203340108f6d26461ac435b93090bca49f446c8e49248a0bbc16d82f11d463a1414682bd064e071411a820d0b6a3ad246cc06900de009400b83a902f2109470448a180d201bc0668021114205c472448a180d201bc08588e51c1231ec40880bf002e02ac05484271b0623640b48cdf11413e2e034806f1cb12396034806f18fa05e472448dd91ba12cc47242ef819a00841774f6d80d201bc0358e37019a00840c581851d463924177c2ef24893c6e2fd848a9dd30a041438e7e9d2f18942524e5f84ba028272bc4fd0eee1ae20fbc55703ed387e116919291f320b474c83d322a920b61e883cd1d2d07260e4882989e20b2a000c0e1043e0a043c08d6b0d16000403b48138cae0d4c293451b9bba0f4c6e541c98392146c72b881307a20f3c4168829212d22460e286b49053072428d8e5710260f44416907f0392146c72b881307a220b4036882920e120b62918e5f22c920a672b8813043e387c1e883cb004a005c1d585771052158c853482391f2374240fc2872609204e72b806f1026146c0e488910a464272409c51b0392395c44885231f62395c1e9851b03922244291851f07963e8c409881f1dd21604169481f8a4601bc849481380de424c2298005019e01bc01188f91eda3ba47c58e7b23e63e742a98247103e204c41185a1013e20b41168f1a9f4701bc83d4f9f9f3a0384037806d215a3c4401d825d057e1a6c03b4f9d843e223a7ccc22b232522461e5806f230a45741e991771122397c2934f9183162d7a3efc7df2605397e0aa90229caf146c1658e1f0a4601b40348e511f22148c03780691cae39641e58017004a0eac291857710ea01a42b18e5e9f2b158c7574e578a46395a7c9c3cd1d1d395e0348e5700d201bc1e68e589f23148c0348e5c9f1702fc00b80aa9f0b4ce41044f7d84363e7a712c4691a5d387e229851a91f3009400b860d0c160eb2448c025002e108c24183a8907b496c373483189ae2242413c3cf00da44144138c848d7f13b4622451b8a3621a20e4c06f03923efc35f806f0a463dda35fc51b039201a40378e1f00da3e4c4138fa4839307241e883cf079620c441e80690d421afa413c21f104d20c60e483d11f86148c7bd41c980d238940e488310afd072628d80691c4a072447c806b00d2148c0ad48f980d201b470b806f00d6389c2b188f90c4a15d42fd84a0839307244188807097223ea418c0690a46384a0e4c0691c45071e0e481c70d01146e034851310623df471185130a353df6289857f01a20334037806b0966129c472849d1eaf404c28846bb8a5a16a42a5451b906215fc7ab80690a361df43e186bb028a3df474e81551cb93df68ca880c9ec717ec2f784a0906320c41e88fe51ec53de629585489edf0a345af4f6d8aae32727b1c57f110120c62bf88311eaf12cc44048318afe01bc03691072282087c4184d918c4a1fd26c1c4ed1a1520c67f28830907b009400b860d0c160eb466246bf81a202fc22f840700da005c01186bf1f223eec7d180e1043e20f46c88fb70836107432b8e7b1d9e0c148e88d8304ba07cc7c24d9180da3e442b1828f086e01ac7ab80d1017e117c20380cf019a017c010802301260d9479285890b263e74124825124ce06140b88f62907b01b47c88fbb0ac60a3c21b8407019e008c41e8fb706ca3c942c48593049e3e7241ec06d1f223e8c10f80e11f760a3c20380cf0046106c20e86571d9e3dbc1238f9d04aa4c1434e82be8d7f101c20c84250846195c7bc883d1f823de406780231ede091c7b68feb02763ea476a8d910d7e3e827b7c0cd017e094418381b71ede360e070821f05020a9437c8699057e3b0241ec0cd017e01b4035805f00423e347a78f951d8a03846c1842f006e20f41288307098a49140db8185201d20f60368f991f2a033c01182470b463e2c12a859310793de606680bf00da0c1418181b71ed63db67be8f790ac60a3c21b80cf00460d9479285890b2609247b64fe58c5e3f943e44c57804a005c62b4c7598ea0a927d3c5571f4d40be80b81791dfd40ae037806b1fa204f47bb42f585ea0ada68ac46909da)) (q (ReplayFast.packedGroup 6 0x9ea7f2c4f50fbd028630580a09fc71d943bc4fdb803e07e27dfccb1243a18aa7ddc3050472026c2248afb004a00bc7dd841b0c8647cc2f584570e0e3d927ddc2f702e206441ac4fb78c12195a7d8d2110a390ebe1d7859a8b3b14bc2da859c9f4f074c2ac4fa599b618b27d1c1f10ab13e7e301860715853e760c880d89f2b16d42bb8ad49f23017413d4f8b8f4e3df63e093029edb0f7424e4d0f8c72343a7abc7c119d53d1e25384a917e53d0e30f860090a700144294f3583f209ea792c6051d313c8e0ec8293049d3c4e0c881b69cbf2b4c7228e5f15ad3bfe9a286649dc32af45608e451cbf181472f4e998c72397e2d48e5e9d2329f457687c514cd397e2968d0e9c9318dc3088ccc9c8f184430a8a6a9c8b18f431c8a7c9c6f0b4c6d94e35894e12a45524e318c6e18e45764dfb895212ac4964de788663c926d8c4e71bcd36be25b8efa9a9f18646a74c6d834231b20bfc5b302fd153e2d4854e8083010472f416d831205b2683c5a91c8d33c626a8cf08fb30a243ec4501831e14023eac6030fa9340e26a91d699ff076c10a4cf5833a05c2679c3170f5d1f7607380aa853f065c3ee40e381c60a7a15fc0dd057d1eb618187ac98f7023c32080931a06480467f809119ea4d4c6798d070bea17b463d4d898c86190406780cd004a034457d863f0682001a407c19d101d017e14a805e8097012c7894c85833a26aa190c053064126c614989b098ff14bc2cd46838ac61a0a63ec5db09a131ee2b1857510ed23d631b863b11e9315e2f982f8970f1f0c3154b7f83a24b024dbc1eb0b62351247dc1eb0b6208946a287870db92396016801b03f1237607b801b005e23661d68d830755226e0e88214905b03843414829a50a01da1ddc3610775209e07380ae8d074014341482580b2048a2a7c3890a9d1a16342904890472474256892c8fdf1fbc80d481187120e1c4db480f820e4912098d2890261201e0718c7e8fff013407b8149023904960ce81248fdb136c91c47558a7a00ca3a6c341067e0c0c8fb469d83360bdc93743278ffe087c19346758a7e0fec2cf45c5803e046a2bfc24104e50bc68f981b085df16bc2a441f78c2614ac748862a839314ac31587c10f0e1ecc32285488377158c7a3400581a202fc036806b079607240fb800503760f4401c83cf1fce3ffc71b8ee51fe6037410f82ef08be101c80585631f4e3f7c72f869d1eb10bbe035800503ee07240dd83d1105240242918fd4837701ac034810b1c760f3471a81bb059601ac03485231c51071e26b846308f504ae0df8f7c8143106c32b405f85da273a011c1f30ab1001600281c9014204f40fb83cf00720f44078810b00da01ac034805f0256056c3f68829004622742828803101e201430384630c6e135c23d87550eca132c266842f06ca061499186b10d7219e439f83bf0c2e071c838402383ee0f441e7917b236238dc011412b90220012011c1f7039200e41e8806d22163d248c59149011a0d943a6868b0cea3e9c86f400583ee04ac05081c9027a008c085806b00d215fc406815b05de15fc1e583d1079e208c00280d1017e117c32b806d16fe108c1a8910522d60af444d42ef819a02fc177412b879607dc05083d1079e208c0e4813d000a008c08580d1019a02fc035806908be04ac403882702b6108c32b82ef86a606da095c1c9014204f40fb83cf07a203c403682ef190a44148be874d050210dc2b1868b0d5e1d1428d812b0fbe1712177c1f701420f4431787c90efe0f2c06880bf08be072408584231a1601b462b8ea5104a08d626e851c83770f2c06880cd00de01ac0128017093a08d47ab83a88143072405081f7021606ec40883cb01a202fc22f82359b0615fc46e84a7095a23ea0ddc13f021601ac034815b037638dc63e80691bf506ee1e6810b00da01a46888e77100612b4406857b1f2a202a050c0691cba01a40368e7d004602841a88ea7057a2102050c0bf102206ea011c1c900d2008c050813d027e3a72050c1f700d601a471883d11fed008e034823503ee008c4168e9c80470724034806b046a38c4078806d1ce631bc1b481f71c6e381401f88d9080e10642118e9b085e0d9401186b10256239474a81851c8a0bbc32b402380da01a473980cf00be008c200869905e20fd474085890492094405080df1d15239611a8069039201ac4478e3091b3072408583cb01a202fc01280171b6108d646c80690392042c035823491b307dc1e89088911f03c4991451b831a4c8a0fbc1c900d607dc4728069021608d60af88111fd507de11a81c902160f2c06880bf00d6009400b851b03ee36246d8806f1c6e3c8c06e806d21d6101c447868d26ee3e9c85f488f81ba01bc0358fef00da43ac01c80210d3202847d38179111e42fc81b825911b244445c38daf057a44ca0fbc51b11ca072411a8e3703ee0f2c08580d1017e009400b8c7b1b63117c44e83a898f731ec7d3888e98f7106420380f1027a038401c806f019a01dc345868d0d5e1a647d38f9f050204ac63d8f351b620d443ee4c7b80de008c05081791cbe094412a8c7b204a1b2485a4db180de017c7a18f3f031a36c20fbc0e1007201bc1e5806d00d6005c0118fe32002087c0a180770d1a1a4c34c86fd1c6e3b8472484070142094412e81f71fb53926035806f00da3f8c1408025002e0eac2ab82a504ba) (q (ReplayFast.packedGroup 6 0x3072819d03322fd4726309933a9b3f484c67547d78b52367c71c40a18d1231a420a8ab9157613541f48ac509ea1f5c8e780a113d616b48e451cf87d22aa42d591c98aee467455f47d7882a2aec55c84d50fad46768bf92791825466e2d887a6917f0e1c71c88bf0f19464632a817123ed0096012809b0ce60ccc8c2c33524a945ce1968672882b31a420a5155a3c638e281fd2c10ae93e9e29b8fa69ddf129c1c3847a8d1310ec3444e998f121c9272fc05d0759304e2da86170cc52bee2318d248b9312a45ec44158b922bec20a468988a60cea20ac4150b92139430383e9159a38c45768adf13ea45542d887d10eca402c2298ad68b93139405091cc882b139420a91cd014217248e786390c0e0fa48cd45c98b5a46748d5441589ca0fa420a8303239a02842e48c130a5a18e43038e991dde1edc3e8822b0f121d9468386890c2240fc2be91c91536397c8fb503f8c0e18e43db87c323211a2630387d10eca2b445358463196218543448165055647da609c415239a139405085c90c72181c1f487b70fa21f0c3b2879b23a215dc2c18c1319d645fc8c24c1395d22a9c256923a8b930fa42d691ab13f2182c73d84eb22e627bc3b484a9207d105631c84e50c0e0fa48e785a9082a1edc3c48d070b924564609857d08a62a728e4c60705561ea4231857d153545ce4f6900b13dd45662be8aa68b93139431c86070b923bba20ac5a90a8a18e4272860707d20cec20180d701aa00bc8e9822b23920c148b98eef0f6e27a48ac8414a3a7139479251c982e247228e7c63909ca181c1f491cd0142473c3e8876515f647465648ae32016114c56951cfa3562bee011843b15f5473621d833aa3930cfc17e515589ca38c48aa44158c7247242da8ab1082a2b728e4c639156e2b8c20ac4e30829470e3c887bea36714ac30991a6a35716a42d689f0a353184c53251a589522b528cfc729268d46762c089f6a06b160457746bd8c0e1af2692c6071a491af626e9034828b1d7c35e8144a32346742549190a33b48ec3168a64a3373bbc3db8789233615f430390af1a0e46740f58986a33b27dc2c289e6a337465c8cd85b515ce16146838aa0a3372ba44db8998a32f4b344fc45c98b5217248c8c45315b616d456a45c98c0e13943db87c309521724609c4e50c0e304a8c6c61b0c0a4cea526c4e514991d4e31c88b4882b0e242d586070fa61edc74c87530f12105412c854ea3171ee43d0917e944f16a45135185895a2a82011c031003e008a8bfc52f0b6a16528bdc5ad0b5627a28bbc38905dd45ce1c4852d0c72181c8aec7b70f120bba8acc7890afa341c54b4c1389523922209c7d30ea6104a526c4e7155128a652685b10b5e28a2526ca4d0b66304a513c5ad0b56289a133c6f304cd455630389f515be2acc2d9838906fb027c3e987530829008e1be836f00450ea62ac85830751222e002888aa2a301540554b9b89ce2e6a602c4e7180944ee18b8c34a26b16ac2d48aaea26709dc88dc0550fb9445e2da8c7ca227160c52c50ff8d9a0c1417f816502fa027413b50ed8b5616a460a50e59a423d5a868c5b51ddd433e309862a83ef16bc0fb50138b56404a81cd03915d943261ba844107fd315e62b86708faf2ae455e8a8714ba2aec5618ac1158a13d42d483170fad4306182864304e609dc22484210d662bec2f5802f05fe42de17c819b02e142be31c852d0b5242b68f1854a81430284182841d04ed42962d48e489ddf18e429685a91ddd426629890958c4a1802847c4ed083210ec242846b15f5337e3218cdea117169424e506f8c7e41ba83ec6310b0d4146276846920a14136276904ca0ef33dc28b506f8c461802831c3071f6d1e7e3cf87891c71414e301860515c1414620c8484919f0014467504d87421212825c3171f493ffe06a81389f7f03ac0424ee1805e007c09045c9a4762ba2012c0250b913a462378032996716a46594e5f82ca32c263ec619062e19922e4c0d115f509ae312849a846f18942ba40a1814209ac11b45c798fa171c2e4859b1a1f1dac2684c7d8fa2343c3b28c7c875f18842ba426b8c163c8c900840704a2160c82580c301a6035c13e829502e62bec017801f06fa0dbc09180850ab209b4135841b0cae04b435088f325ee1c74347931d25b20ef401f84c4846f08ac1f48ee10c0e08dc72f83af1d3229e45648ae302d232c43b787130f8a298a1d7ca7d159a0ebc0b4876f0e263a421d7ca7d075e2b3272fc6071c8a396c72f8e9914f22b845648add02d2118c297861319621da43d482ad14c5397e53e8aeb159a2b940b486131f7d0ebe0b48cb0846f3ff430483e904563b84303904b0186034c06b8237052a2bec2c2801f06de114c20d841d0af6397c0fc934123e60ebc7ff504b849e00c47f5c44915f50ebe0db8feb1d320ebc53c8ac915ba0c4427a85b522e5410609a8032a07f1f0c675503d833203fc0b85039862e299a81ac4a919993e2e31b8f8aa06718445c3879ea0631f0c317502b82ca3d921d7cae3158a0ebc55350258c3e126a809c52f1a1d028622480a0a017118c6f0500580660ad4800c4710c013ffe5448a91151a2a2c5418a95151e13d41c385b522fd3ff630e866c875f16a429683af1a0d3fae5668ad715be2bb455184f5070e4262050c3050c86028411e8afb003e07e47f54fef85e619c27f5c305083a) (ReplayFast.packedGroup 6 0x5a42664cdb99b618aa284c5090cd911f626d8463022211f491187eca6270cc419780d8a62313d43d7530f80a2021a4d8c5a1136215d2986c095013610aa985c4a1260f4b2c24f53058be217cc0844afb89ae2bea498c311126148fe91f84dd09c62f02597c43b08bd2c9e5938b2ea603100c00352c9832249125ddd2c917754bee19d8006875314dc1d452f5862e2952979d2730a214bc655d81c7158d49860a7849ca23349848055115930e12cc4c74ff19fe2395205bc71d016e1a3a248c5b309c612425c1c63b0c7a2e0a85cc39708d6122a859c5d32451400631290009e4f025c04c91f691a3443c46890b29e3f446489782551e650dbe04d836e9e173c2c88a8f2704b2430a785cf0b04a6097478f4f0b9e16095485c49fb862e0c444fd52ef86220b92752cea507ad20f638e8007107a1b52976c30d14d50ffe01183fea4e7030493952eb853a08a205bd281016e095437352e983a609320ccc19901fe04e240ac0c310294b9e0cd9244994f00b465352e5a2123adc10f914686df0dbc01952e188760ff2745ce8b16ce12b45bb4e8b89523a2a96fc4f10fbd4b66201853506de15621d4c01d00620ea296acf7b1faa04f472e504182b601ac82052d384e60d64968c295049d4b3e61189f6907b19040fe883c9f5f164c118437b86f60ff2593cb2709663eba965c44507914b265c6830d169949d618883469f5f2c3458884a916313bfe9658fb296174b245854af186222bc25d5cbab1cce3ebc8544e8b89662d8a61ec1a309390cf606180c10679308e53f822d15d52fb650d84a9142d2fae5118a49094e28da5d8c0d507912eae5d58e8a96bb10fc22f49499292251425b8bcc929312c4254894880030194000451d89be1472585cb5d063e2c2a4b1cbeb12c649d461044118b5610425d5c221043639ca5c9cc3d17da308a59fc3111dfe0b9a597cb3f165d2e3e5c78b971756129c5d84b8f971e12b42548b92987b2ff461884a718792fb625684a917d92bf663e8afd0cc94b2e9658ff8a59b0c44171493d861a24f2965c13d1d4d3a2e8738faf1d152d4e15b837296032d4c18f8b00a5930c5c57ec31115f94b1e38187e4a57b03ec07e860086ff11bc1bf520f8406483a95dc10109414ade1888982a56718ac9819210a55f295c18f8a6c8e0f0ca4383490fa55e12b4258890ea55f285c25c891092b3256425684b1129925665e984b912b14aae1c39154a54f128459c849aa54714b46fb529d956e136456852998186030419f4d99889a11746cc51d78712475a94bc5051cb53cf679e90d6a4cb49943e852959fa61992944c9b72512376a8ebc387179123061c288c088ab0e2422a4fff866619ba22ac387177d111e22a844701b11dae9348ffe8b2b16543b584ce8eab18e426c91d68a771894300853b0ea94a4e1c9848aa523177c26640a18f821efc3b3919901421332378c6f10e454a3e286866c946b16c42d48a3498a7314c3c2528d827a3fca6a6cd4d0a2d4a2e2968596a2ab18e48aa52898dea1e3a943c1eb120d4a162538387038d21ce3dc852d10e54a0e1018566a4f749849235279870e2a5a3a1c78d0e860f5a93bc0e9011122fe25388be945318746c34a27944e28a2857c605215d153e31c860723c6153a090c053024149d625a8bd4a4e7035422f5271853a463a937c4af153949b61859220a4d711bc8374e498c063922934c443067549963b284cca4c31da43ac81c6a4bf0fb4267925d89e23ff2696d1f71a5a0bea7eec29d1fb9198e3d387e30cc5310e31b8639188519a63d387e30cd1496e31c87a6a49f1f1c3cb85668ea313c4338441188c60fb4253838308f610443a8875aa49313c472d52098706071a8bdd17b241227d2923c4630f55468623191a0a4871744692523f977a137c5e64beb97d6258a91cc4a9095a12c44a452318c2a184c595521da402126a5f5c4ab095e2faa611cc2309662f5a59fcb3f094e2c625c7cb8f17490d1614e83449c6b38d45528ad9094e2b0a71ad21d1c6a12cc54c521d953a12b455d4b8f89662e3a593cb27095a2c424b1c963129e129c4ad5219856a0be290ac611242318543098b46a41718ec31c8acca41316cc559520385f60bf404c82b4a3fb025c04c82fca3cf11a483742b585660ad40194fffa4020cec7ff84a49fd73fac21551df865a19ba8ebc7d10eca46828e9c60b0c860acc29b8600a3a347840f94afb8c762bea8e7c36f080540962349024804b00948e6519d8c6e18442d788b482f713840bd453d8a7a18028bfd1f705f60a5412448bb8c0622ea89ac4e109b62b1a868c60d09da39ea666c603199943062fe82f8a14b0dbc828c05b07553066308861318313eee2708ad8804b41440124cfb89ce13846074c0d89c230325cec4e109ce2e72606c4e718191e7e27084e7155910562738aae814348dc0b28cfa804b105456080a10b020092248c29d09210096050857b082a1e7c55c84db08762af455f80250c0a0fa48688ac48f3f02842c080a1082a15ec7fe83e90b0a2b1455e8aa9226a2afc54c917f070a1e7a050c41507d202848b990a50c1639ec8e68fbb09d615dc8604fa79f4e0922860cab9158a27ac55d8abf0b5a473a7ddcfbb218142968e680a122e610541f48ab91f3e2b0c5628abd0b52114c55d84d509ea467455f857d153212cc85251cf89ea467260ec4db09c2)))) (q (q (ReplayFast.packedGroup 6 0x161c6d68dab10520f1c633936300ba2eaa34ec237032648d423bc477046e178c2f48523093d11de11b80a1029e06b4304860d177211dc23c8a871586344c9de8ac488ef36ac1f1860b0c1a114c1d342378142042c328847702c6056c11b8527264a31da11bc2370d3a33b4304860d1c6a0794050810b08ee056c03581630bc6194c2f482d307ba04dc24d843f06b209cc13d80e71af133b6305860919da12a4684cae1132e07ac4fb4ced8c16324e4c78ad303d627ba34ec23708f20284085847702c6056c30586090c1a4c9434e81f51a86324c1f18e349927194429383e3092e324a34ec0a1021611dc0ad81630ca24c9434e852718ef125c328852708b2324a375c05d0dd60eb234ec0a1021611dc0ad93250c12058c169823700d6183471a8d090d3a40f467693690bd2178c24d84f10c122b6418587df15b6143407393128d3b042c0ad860902c60b4c23c8653095231dc67683590d3a09da63bc609132e182c63b83e31a8601540fc8d9303a2346263bc3e318ed346610f8d62846f08dc689c60d14b908de050810b08ee058c0ad8237024e178c304860d0bd20b4c561849b0c2a13c431587bf0dfe344c32983589a2718343048ac30c2a0c2c3ef82c7158a0ab41968a72846f08dc6844d0d8d0e1e62684c6090c1a0f7471a4c93834201ac30585e70bc6194c3048587197215d414b835905a508de050810b08ee056c3288527034201ac0b1860b0bce194c304849705a64c9422c858706b208dc14b8cb898974e1403c4477814211dc23c860b0bc618342f48d191a3e05440288c67094111de050860b0bc618242f484771a32054425083e10096161c2b98d0d19260794329860d1a2609ec12e821b12e111de23b80a088eb182c02781f903a607d4329847488ef182c2f185e91a3234240a881f5009e07e40e984a10ca60f8423ac04b04ed028630480a105ae3462050c1c901410b760f589ea839303a462540a18142050c637860905ad028605086091259028630585eb0ca6182430689211bf6249c492847908ea11dc2568bb9123a24bc9e2861109e2248c2be892926061f7c0e487c101421d9c48c82dd09994f162f185e907ba126a7acc281041120a62ad934d0ae6015c02e8db71ab2329469d8f5901ba20a29e1c42519414f060c5888ea77f14ac0b353bd862e336a9b3c1a70a0e149a8aac5a922a9336e30a8cda8cf719ec40e85e30bd24d9c06c53bb8c124ee63068e34a76f0144624534d8c161834624467b8bc617a40cb867aa64b17ac3299324903b178c2f4881ca64b3c9c0454d0f808e4d322ccc3c7093916562ca83ed0b32176c68745958b560fb426c8594a507186c9415193a64a464a9dac1eb0d754ece19683549a43348467253b18aea490496153af847a0bfa260c01d09814eb6311850f0ce14eae18f86152666373c98150e58706138c2d790e4a753110c64a533384064cca41ec64f04e620f29d3c9f314f608b457253a5830a38a29d1c06101c209fc39a502789ea409a629c65504ed2d2e2348d0b16961212177c4d708c614b41c482ef07da314a9d0c89d09d2016c242539b863e0ab41714cf584820bf417c810519e947ee29c85a0976f4e6c77c4b5984ba037c8fd4b07976e2d6418f8b068d0710dc341532b8c36080c9954fd39fa637629cfc0ed0a4d4e7630384e50f4d33b6676817919253bf680a81791df94e6e0bc9010a73307ac570539794c607ac4f0538780764e1a9cac3d1217d4e4e10f86d6a72300b408d538f80560eaa9c6d1e119392d2e07b805b16954e2e0ef89fe85474dd415153898ade18029c3c22100ed04b6160812ca70b1a443b084ba806f00dc03c538180364e029c1c2ad05c907ee02e8033072e07ea9c0c02f07552d4e018802f16a54dfe0d091b6a6fb076414992c0801b003400986b4a6f710e428a537980c60194164474785924ddc031874691930384464807a83f701740fd5377858a0b240c59322828b051423f53738c4619b49b8c44307f9244e2ff85f3093d24469b8891309522442524ca37149212ac48a5371896e12c4517536f8876167a3f3c7970fcd4db623884a0a6d7180c2738f8aa51714b43c587a12516152a9b4c30706b148768ee921ca43f487c26648738c0a21ca620c06b240603fc019482d850220b260dcc410b5e306a9b3cc97087a126a95fc191012e03b495f404986c6012400a4d3580c234d29b2d2410429205e04c809504ea205a9b1c57323794d860c6888ea6bf10d47b0456181d601a40d18560a6b3026414980d8a6ab10bc1b283b683c3092c12381e10b3d4d4607f8cf4a69f064c0a781b2869f0d3c32b534d86c20f3423c838aa697039c21d841d0156007c1fe53458a6616823a8c30b0ea14d06070807aa67f14e46684205840a159a99bc3e90b3d20260fb8808a6670ab4162532f8c46034606880cd0a220b2a909c4b3242648ea996c4dd095241da7fac2d71fe935066a08568a6570ab418682c4a65316a43c3879d1a8a4a2e94581e5264b08ac13953219e361562860ccd10482430298cc5ff09414a2e2d4928aa62f18fc1894c1d89ca307271cc5a91c7115fe182857e8083037c0204b838c6e2e0a47bc63911ed072630281c8904704444114895843a225236bc6d70d2201dc0018208a033023c80c519b8c0a466a69cc5151a7248a2454c60511514c5626c87b6a447) (ReplayFast.packedGroup 6 0x2e60ec80b91d990766097810300263af415e8ec526fa2bda05cc0b91bf210b40978021026603ac0e4cd7915ed02e600981c91b1602e20e4c12f0ae62be476240b9816a02e4097855b00263af40d380ef264647a436b8c8e83773b346bc8ec6825f00bc095c43d0881040e21e801b07ba040c7df8df882073b2412d802f07ba0f242ad8013034e362c08191e92726323a081c0131d7a03bc6c5812e81ff00b410a40139db23b240098ec50202040c01692670429004e4ff825b00263b5c21c81d90392019407f8ebf011e069c97e92f923f249f40958ed10ac63eb40dd412b839203fc75f808f034e04ac06b8103020200bc6488c8d039617061e585708397072c69a855b007a30f2009cf6504b607640e4806501fe3afc04781a725fa125c7688b070025072609580ff1d7e069c0598189030e3b5c7608ecd03920a5c76c8df91d923b1410f84971da22c1c341412b804e0084099812b07f20362220c3dd07910fe60768ec087730f742b8412ba4723b141dc816d02563b1c21692391d8a03fc75f81a7087a10fc7688ed91dae158c0c4889082db3f644b58df8825704ac5828eca825710b491c8ec500ca03fc75f808f034e47e43ba8ed902da11042218ed10ac604ac0168025049d05b607f8ebf011e069c21692391d8a019439a86c101de00b476983f9049e0b6c0b6843f1dad0fe67698ed9085a023c0d380650d520dac8fc87750b1233f41fc84c71dae111476885630b810fe6216802f00360fe41fb836506c6101c76892b51d9d3d9608080ff087210dc76b92071da109261278f650491499e6468c910c4a4e220d3c1a704fa48e601692c0a2ff19b42f7859e9f5f087c9a0428985123b141dcc9ff1d910a2601e8361086e0f342ad83b90e7e1a5497c80671d92038411080791d86362c9568ecd26fa2c141448ec69edf0a2c7d74c8f8ae63b12645c28d001130f68de8ece826704cc0ec49a982a20222099c1331d9a0654760420d88723b620d3cec505023b22099c133041a069c7628af9034e3b140c18f6f12d70384764490983be093a12dc0e103b1076e070938683b33f646fc41a79fb237e410680d325823b040ca8ecd03223afc61e8c8b191e076c0e881d91d863b1c18082df1212069c4d484e103021b34325825b04ea25aa61ecc3d1fb307247604f09886e3b62099c1331d7930f606992c103a23b0c6fc82211d912ed60cf8c3c841b362c099c1931d81003e1bb83c88013062c03182bd00124bf496b9339001e0832004c009001604ca57bced9086e10cc7688ed323f648024b6c27504a608844b6427f84fe094c152471f82723af237ccaf723690c661f085731ac20f22144c09105124bf20e4c1c902b23b2a153c59304fe02446b282530dde4c2438f86f926ae35ec18c82a6970b0a2c7844891812222425afcd551d7d27fe10d821f1d8625fc6fc40138ac610dc97c93390772004c0dd46c98832473a095c5890b81017e14080650d6a47e40959267037a07143ba8ec304a23b1c2e0805f0d9227fc2c482f322fd2d5e75e84971dad2d1e75e8d8b16bd2c1e1e88ed4960b3b04086814f01fe3afc0c38c3b1d992be610f8ec895ef007c35249638ac60d8421b83be92af4a3c06c494992c6252491c84b90966255a516c5b10b5e28b2508cb0717120c345a34a05968a2ed41868b8493f727ec582831f16ad27ee18b831115ed2506583831706222be249ec9fb140a0c345084939926224f44a04931926224e25ddd0891caa05047e74b0b96162eea7a6c52b0ad13b7e0a081431e990bfe18282fe9db73b6c12c82531dbd3b6e76d82551fb129262548a8a9223244452453df826e057a9eec90d022227aa5dbcbb71ee14f6e15c93cfa79e36ca192c60b06494f6600f83c8996f35240508cb6a7af1ac498487d8a7ab02846d94dcd81ba37329e9c05b02454f4602981229c6f182471b53cf814232f2663c0a1198d4f3664180a118a94d3602b934c9af70a2c6bd42ff85fe066c17c53cb8a4a2d529e4c1a70a4d24ce0ce8172926324c449953c781ce109c5ae4b7d88f20f344a24af1862e2bc2598cb3116fa0c345d653b98b5e28529c2c01d00620eb284ac4e509ce300a3aac5ab0ea93bae2349094915b08b404d80950132025c04f8f1d1dd60fb40b488ac8fdf1fbc7bd532589da0e849864fd39fa633ca94ac39d188940be0db8160a01b096412a8f82882f027c20b4f6989c230d277acef5201a05e47b44ef782f23bda7d1d02f1eed3c6e04a80991bf737ec78d8dfd04a6380a78dc25504b23992064c0c9018e0b3419b4e7f8ab60efa731c099012e380618182fc9bf73804731825d1cfd358e018802f056d350e27683a11e36341268cc6390b56139c3d3453d8c7e188429e4b7789c213945bb4d1389c22e925bac4db09ca2dd2676c63f0cad31de2998cd087df026404d83ee90530e947d1469d8a6e07bc682469b86224a5493a447789c21e9a1e3c32d0a1a0b3498942a38d360afa11bcac307122ad2050c2370142178c2f483dd094108de30484772771028611b80a10276053c0a68c6f00720f1c11b80a1029e11dc151847927760f8c6d542a3814208dc34e81a9029e053463780390276182c30693250cf60a8c0fa8d3b13160b7616e8abc854709f41a1865304a20d546c6829701c2356403c821f05450f1e637860b0c1218341e583d107a6)) (q (ReplayFast.packedGroup 6 0xe2454c481193721d141c189bc8e8b20444dc473d957e0444494471f8c4219c205ac7370d1a0edc05a80788e1f052c4d293ad02711b6e186831f17311b5e1ee86a28d9310245ad46c18862360235ac061043e0a049624677838a19dc3ec41b7832a06dc06183368bab1edc2ea85488d5303f47484683a6663434941465d8b2e1c3c17145c599f21fb22e1c0530fb9170607c819102e1130e072849380a602aa220c5d119990fe627a8d4c8783135427a8dbb09990df62548ccc86bf0d7c1be8e53043a419a1bec221043639421afd05d1c9e087c82d42a785ee203a149c04f010d0a2631e8ccc84ff068c46d426789da3eda12dc5a910e5095e564898d13da26dc5654219861a336a107c6410cad08362ea91a6841708ac17142079772081a104c65526cd081e3088ad083a3173445d41cb805e17120e4c111157106ee21d841d0675069e04d84431b4904ce234904c825f16cc1be412b8b66027c2738266825308b49cd4103862e0d1207fc2410b4d01ee09d811f1fe1017e07c8170801b24c449c8317063e24ea005c3631af9002615e820680070fe403d8ed1087a01bc7ec8df91d920034762821f04b604cc001812b1af23b1c02f855b237e3b3c01e80090e924c9c99c807701fe1972004c12900f63b4421e805f0ab60f241af80091da63b64099806f000604ac6bc8ec70b26040c00583f5080e1a8c0978ed7031205c475f412f8a463b0202fc0091da63b6403d8ed1087a04cc0378003025635e47638593001a3b140818ec905023f646fc821f1e02207a001c0091da6024c03d8ed1087a040c0378ec9001a3b141408fd91bf2087c12d813300be224400181ba80bf3b240068ec50502096c0048ed301263f646fc810300f63b4421e821f0396156c02f8ed48007040c764800d1d8a0a047ec8df9043e096c030800b02661ad41058003057a4b140d38ebc82573b340c5818f16ad04a603d8208801301ec768812900f63b442ad83c1001a04cc03d8ed100de4b747648ed902560a647668375013610f40818ec50502096c0058c91191a47bc0048ebd0926125c0ef8671006600d40958ecd00f63b440818ec904b60034762828100123af424b8ed70cc2063c7ec8df9043e01840978835258904be0058133034d04ae03d8ed1087a01bc7ec8df91d920034762821f026635e476383dd1a4e156c220881f1d9e4aa401e868b025e3eba081c07b1da2040c76c84331da604a61ee8d26820704cc03d8ed100de10b4764800d1d8a0a0412d8fd91bf2087c094810303923b32094c07b1da2125c1068ed681ff002c099813b02521c7a03dcfd91bf22c1c764800d1d8a0a047ec8df9043e096c3418ed8801b00341498ec71db23b2412d8fd91bf204ac1e581d11d8601ec76583dd07c63b4476a8ecf051203fa03dc27d1db20a4c76382971d9a01ec1e580d704b63f646fc800b041e0864345807f1d963b042618d8a8433024412d8fd91bf2018409987450f02170c0c78ec10cb23b5c2918510841f3b6421b820987ba3b4203dcfd91bf2096c1e5809100c2002c2c485931da61b24767803d00f61a2c7658ec109863af40c58781086e3b4422890c883a300ec110807b0d261bf413f412b801a0a4c7638ed91d9204ac7688573189a349c1bc8ed30b4e164c44d8ec71fb237e4761827504420822095c12b03a246c476941d1801a0a4c7638ed9025610dc14b8ecd1d92096c7ec8df900c207441538ec283a307446b3412b9fb237e476783cf025600341498ec71d92226c4b68ec28257003476c843705263b2412d8fd91bf2156c2b7820f04323b4c2208ecf007a0d841e7812b04ad11068fd86c884333b647638fd91bf20fa42c985a7025626fc1e78ecf1ace3b0c13a820984a625ea095cfd91bf208847618ecb1ace3b3c1448ed4801b01b47648fd91bf204cc96e8ed302563b44006822116fe3b0a095c06d026610f406c802b0ae604aa006c06d02660fa40068ed7087e4d6406c8ec71db2164c2d1882e801b3f646fc8b07085e024c764825b1fb237e476c8285001a086469a855b007636e4761400d9fb237e40058133031e06347668ebd001a04e4345813b00fd076603780d900560f220d3c13b027105b60428d6127b104be1e98ed482073af40c58b4681ff3b54142825b07a2226c76289ff0d0502e61ee8d27189a0de42cf405f87a20f4c76891bf1d9d004e2998558801b4cf414b80131d8e164c0068ed11e623b0c6b28ec8802710cc4bc929f0ab615cc02f8ed0801b0a5c1b2929f267a10cc2c98ec91aca3b0c73f8db88017002c7688f09001a3b5c0098021004e325c760401381723b140058ed100263af40d3816d1db2158c0048ecd052a3b2476389ff103e1b6c39f8db512c63b4c8d88ece817303fc05c8ebf020e0414933400d801a3b14009800b09e202e475f8107005a3a5c10a400d9d923b6412d80131d7a06340058ed1034e158c4ff873d001a0efa05cc01302ca4c14005936c80bf0d941df400b9fb237e4097855b0206004c75e81a7005e324464681d91d8a0af47668ecb001602cc0c6818502523b5c7608ebf088a0d4408281071aaa3b1c76481c5043e0824954868b0b8201fa005c1d91d8a3b240d3825b017204bc2ad8fd91bf2087c4488ec700263af408182bd1d9a3b6402f800b011e0d0c5af400b84b6017c154800b1f0a1bea0ecc573025d) (q (ReplayFast.packedGroup 6 0x11a48e08d2e9e630c2c77d4f0995a211f449742f18caa194c327939f0a4e06441784f01925a04445614eef862e3bae1888a549dbb4bb45404edb94da1f1452b4ed9896e2d6a76bc63d061a30d276ac09d04e93b4e98f85d325dd3b461888ecfa1664bba766c30d2705344e2728d129d97037c2624ba98c4e161a5d3cba70b6a2ea2566c43915992c9e2c18b269d8f16a40a24d2b8c3e34ac5054ec1a65e1fd2502c0871fe127ee4fd8a049d7f17cc2f585f90bfe24226fcca6314f20c34546470f822e046401945678c2e159a146c0f70e1d002614680089af710cc6bd44dd89ba3bba6dfc60d1dd533d61828cf4907b190c41e4dbb81224e8a0bec4e102f90fce21783f29b3f13b494940b7a54a02da01bc0dd006d35f609f93609a9b01b49ac4d218c464a3a583c46927412bb607393c295d718dc89d4ae589b2497a2e3c63b0b8d22fe26e88be8a9f16bc2a74adf865e31c256bc30704f5104626b8410959b395c4474ac189d23692559c1f503f2074c6294aa381ca3282548c603159d0f661ec86a294cf016491949f582ae392a353c18f0cc21a9a4cac297042d258e1b692b49257137c1c484a91a411b2630184a908c61f4c57d876d0d92132a43cd2752686258a0a2c879061607b457581451522336c533487b8bbe0b9243cc87915da188c0f68aeb0c060f5c56b88db0ce22b94278861324162b3426a9213154641dc2548ac10c624cec55985af1a9921e632c81ed15d605145488a672072336a3d8c4dd24860df21d9c1a1141507b61eb8ad703da2acc26f85851546482c6fc43158e060b120f6cdbb028a0f5c0f681b5132a1614551892b13ea01d472e82af81d602220f6c605028a2a441eb8ad709c235f44fa860910f221ec30f85850c662a8c2bd8a6715ca265430d82030a562b7c5608387160e1184777920b0eb61d7c3ab87b10f161e5c394877b055e0ac42a692830ad20d2c1a3937b03da0ecc14d82a1062a4a6a583d36520e244140a78dbe95bf11a46c1936502aa41c24fac3d715ae187c9058acd09aa16142c0857b0c662a8c56f8ae5094e2b042348d8b156613b4647839316964c2a3a1c61b266505164fa8aed028a2b7c2c08aeb07ae2b5c2c18aa309663b043a18d9e93eb051456f857715ca16045758a67132a184c31587bf0dfe31c4185832d266629f20a2cec10c0a0f5c56b81451d8e2a8c2c28aeb09522b043188ab30b5e27d490587d1263e31c4185832d14ce2b345838a7c93eb05147638aa30b0a2bac1eb8ad709522b043188ab30b5e18147608e310f4e1f049818aec828b051457589f514ce185431183d715ae3b0433684f120ed27d61eb8ad7028a2bac5768ecb0e8713d4566414590fa26542bd8ae50a5627d4760892b0b0a2a8c03a8743156643440a28ac093eb15ec5728e451d82161455189f51b162aca4faca7d1c8a27d45608ecd1d7d27d64ca86051afa3b04133830713ea16c48f189b69d9b11f45664ecb95da3b041eb8d9f15ad34e627a8d389d9324e413d47439bee0e143a14ec787ae2b5c25984b51d7e2baa762c119073e12220a2c3870222051274cc9b71d324d1a761cc8509413b061eb84e115ad3afe43e892a9d7b17741624e9789d633b2748c4db02d2499273fc6251ca711a424d4e4f8c063e2a6dac4ad2411360629592829ac30c347d243d79772393c5758d8108b22a8c1eb8d61095a36d2727c4531566139c7188459154637e62c0857b15be362c5724dbb8b022b7a6c5c6050a5616bc8f18df69ac335846c083d71b1636d65608da5913a11a49d08527090a47fc8e04d8b959a1164551838315da071c3ab8f569b03116455183d709d213ac5608ab3159a12b41c181c70eba1f2491d8ae51cb6362a699c60d1a6535f632192b914fa05a45664d4d8b062b7a1ebcacd08a62acc22c8aa31b022b041c18d7d07ae2bac0e3875d0f9235326c5cceb15d93606306851f0a0e2274234848507020f5c575845315662b349058d7d0a46147c301805f1b6227d466f8a7d02d2406a6bec4591546114c559851f07ae2bac30184f1095a2b0428284690c1a482c5668aed090a13641c08db113ea337c53e8169257220448f98311152135968bd8ccc87af140c453861f0af60f5c56084e908d231148de8d2b969612821ebc58115be26542c28aa3159a118c26b83871a5624ac03a84af08f61d6c3a083d69a5713c430f850515da15ec572858115be14ac6958a67152233cc3f1878722ee35862298ab29aab12b48724d4d99d614145764d35860e0d52686d1bb02b52d6610d8b588de7189425045678a5e16d42b34269813e139c379826899a7471432b93c704f532463028607179d323e276848490e721cc76d8edc991b329c4124c599ac60dda61ec4a101ee4a9a5ccd37d042e0a5c17c4b7f848a078a5afc29704252d5e0b4830d0fda334c9c14b4786724202583c16927052c16295917695f3187469541a188d2342c242805b075600bc1b6849b094206840a5813895ef48b416249ff86164e0a105cc710b420c2c10549bd86064eca4dcc63d055a1eca3cac795250525b687583cd21d125ae29485a092c712dc675493983ea4d740fc482b9056169a498c4df0a2922462d492aa902348dc3f1870b0ece4a44172400b8866002a3a2c74510222722439c09d1db63f5c12e8fe8906b027412a88d0905f030c62c481f952e) (ReplayFast.packedGroup 6 0x19b45404125914e187c183865507b613c4138812507ba127c237818487b70c14453861f0caa194c327865f08d222747128da5169612841ed8b530a0646f42b8857901f60adc9c681df15da09d232fc0ef1fa603bc1828eeb060a03bc52a8a5f14ba05a423184db099a1dbc3b687130fd23b3a2b6c57712c512562a98600889f386c0a08f54888f0a7c24e4367812a09d2178c169159d0afe1a3934326050a663f68ace84e3049424e426f823e2c1c08d41ab805e007c091403b802e0084034803a830f08ac8fd40f5a5963d8a077c30715120c14536816909b6195407a818715262ee454a8ac109e203bc40841879c4a11a430f88a71a562d2c1ed836d093e15ec96541258a4e053c0c98f5681eb0c1c543800d01ea19542938305060e2a24092811f05e23d5c0c9849d030e365422c816910460b547af4187927612bc1ee8b4e824b03d432a85270ca6193c092861f114e053c24e891307ba0ddc0c2c57b1899058644d8298824b0c1c0068459150612b454940f5860a14142788307152a29b452b8a87063e2a24079c4e502d2118c90f938281df0c7c52b408182d2136c408404980ba155c633403b8246057a006c00d060a08240b9803b207604ec183809d20920a0c821901b03560a7c0aa814f02b20b2c82b849d23b2326c7b38fcb1c9a03d4447806301c2415496d809308624bf201dc00d0caa00ec29380490102053c89740818092003432a803b27920b2c9cf813b0a2612748ec80f52292451c0408ff2809300ec18283070db2012204ecbb9067102060c481248093003432a803b0a4e04ec289830704a201249a5826f04e202040c3809d01de05840799127024a3fb20b0d0df1fbe049626384311cae30da079c13b03821f64374932725b6076c61b8e3b02b23fda077d12521ba400c0e093d7186d02760a7814d22c20a0c0c38e9d00c203848b2808f098e10c415d4081a2e245bc88e8189098e10c427e87710ee64b6c6dd8c371d4e476c7fc4049801a195401d93c90596149c9cf813b0a2601248b8818901023fe424e91d9186e03d435c916f0eee131c21884fc8103053c8a94049801a195401d852702ca04ec02480df0102027407980ef1fed03ce14190190862459204ec0810caa00ec2938165013a03be2d289c2813b003432a803b27920b2c9cf849d23b203d48b0408181be0a0c0c3800d0caa00ec9e482cb0a4e4e7c09d851302aa053c0ac849d23b210f404080ef013a03cc07ad2dd1bd24802079d2e520063adc63a910881df402475c8d692215020606f8283030e35346ba8081013a05e47e1409d811e131c21882bb2032018471d4081a006020480c4049850604ec7a48f33029e05647728e0d01c2406421c8f4a8077027401d8f33001a0494291803b01ea05840b1813527a100ee04e85230a061414283808f024a003409d804900c203cc7818f7b269609bc13893d115da428c83c906520fe03bc84b81c1007635c40ed40f380e20c14183810b01e600e40ad806b092e022c19c808f213a42440c38f0300c24d2c137827115da039c06c827d214641e4832907f212e0d8c21781c101c24a6a024c00d0a46027402481851cba05447ea41858216148c006812702b6061407ac807089e012a024c13b057e30dc8f4804901ea055c706826f04e23a240e08e6e81eb000c13782711f4207047c44049857e03d4031808f0092055c1b340499c1a4d2c1388aed1d6e39bc0248eaa86cf023c0b287ef269609c45768fc11f1201247dc409d8a4604940068251013a422215fc2bf0296055c71d42bf9eb60544711409d813a148c0b287ef0276052c0ab8fd51cba30dc35891e90d321a4415f8037080e0f2c19e909708160f3c85184a321390cf690693d2830b05943f74125801a0c14183865504a22b04291812516964222092ce25113a2b045dc8523024a22740ab8ac10a464222092c4690caa194c3278161024a0cf40c2431b81ba0c6a19ec46900de12548df836d06ce045c09d8339088e1c3c92081df0679111e01482b6867b3f5484890790cee41c2092c1252035061669582d2801b3d9432c800d160e227408d80f701f2061419e901a830b003444e8b07023603dc8118f650cb20c1c128833d03090d9e2348dbf0ada1bca19ed1b91a5d061644e8b07023603dc0138e250caa194c32785270a0e46c41b38aed067a12548df92bd0a62258c203844704fa3f548518e5d1e06018c0c28f8519ad0cf62348d2b05aa422216fc1c912450036182800d0a0e05cc08f8f650cb20c1c16f833d19d206c43f7934b0b463dec32f901b02d207244af9079214e164c85142df801a141c7b2865905bd197e7d6891885bf0c140b9811f23721fbc9a5826f0b46406c84890a320f2429c16f859314f9003608f8f65060a0c1c32a82f10a4e3d5c0c981950cbe3e2c047800d1ff21a1403180f5186e4d2c137827115da47a48b7911d21a645ac0e08048801b0c1c1828f6505e2197c32c800c9f17415c824866120b1197e32a85271eae065408f8f8b20ae41247b3865f0cc204447d6869b150d3e2e32a85271eae065408f8fb302d207247c54fb39f5a3e2e7c58fb29f5b04445394f8b9f8619847e24f858866429a7b2c3051eca141c282817315a22a040b4852320353d9618283070caa0bc42938f57032a4eb454a8ad1150205a476e90489eaf4e7c0d885269a5f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4034001417b82f6138467c46cb8d9630542d98a4e8d9716c42d78a2a8d3314ac6fb4685a09a17ec682467781be35aa255caf7068d0d260b4834888fb12ac23e465f8cbe1c249378aba8cbf247449284a71241137631d863d14e906de0b48ecc824b0c3451e932a801b195434c812503420c1c18281b705ca003432f8a7714ea29cc2c28a6f094e118c2c08a7909ba1d7c3ab87290ef619da32fc699060e0c140db82e502d22b2c52f898d061a3dcc99541a18b0a16040d042e5951205a453641b7824a1a640068305060e0b9432a84f10d0a187c2c281070db244d43888581114e1ba436584a72036181c0db865f209205144488df88cbf197c93091d91a4e167a388c65509e21a142c286d90e222464491891d124213d42538ffd1e111a1630f84690d091c460da86550c3e161427881070db2160480d81a10e1312d42558a988db32a2c53b86d915a91bce2578aba8db329844c785cb9d9a08bc99542e5824a161434c800d060a0c1c32a82e50b96160456481a1153e2af425383c08b970c1c182800d0d32049417285850c3e19542a281a10b96041c82b86cb094e1ba2083c17502e640f4083802f01aa0f2425245cb8d3204941838305001a0b9409285850caa1a642a281a10c3e003418283070ca6193c2e586d92596358c6cd46d98c3e1b642508c850d961ba42538387209d1ba65398a870692297236cc8a718f2197c80a901720360f34365ca6f15060d2452c45cb860a194c3278b53074e101c34c8305060e094496583ad0036016c053805102ea0a7c7738e3d20363d742e581431b99197e0a781b48b97405c71e83d12035068630f8469188a34ac5058b4b0b960682172c6550b0a187c89a8a8b14ee2b1c54e8ad50c7a16045698d8b155a0b942348c451a56282c5a585cb87264c1a172cabb08c613343b787130cbd0a663029154824b003409283050caa2b645678a7f02d20b942e586c50ece0a64923810b1a162b0a2e5c125001a44d456c82e50ef61462172c307001a13c40928acf15b213d457786230ce20c2c549913505ca35ba2c7c1331c690b961828a7f02d21c2c3b382e505ce172c2ef822b108a13441f4858e8d330494006857b15b22b3c34c84f109ea396c5774699824a15ec1828a7f159e05a41838a93001a2b6434c86c79ade1a6e385876705ca177c3d5469994fe2a4c185831111b62bba342ca0b1696127a2bcc3e919290d26186834887b7188c1b6928f0791010602092e325fd0f5e1b692ca83032bc45b84125824a180c0068305060e1954329864f226a0f6c2bc8a7714da211c53a884b0c760f5c53984691a16045c24283810d0a12cc5378631252a0e445388a790e1e16bc0fb864b14f61b34312818114ce077c76a46858d0a3e9452a46858616295418b862d15021f2431186710efe13ee278923c87af12a427d8ce3247a348c3af84f115021ca431183d68cbf3b345304579801a15e45638169060e2a2c32f86850f82489c53046858e164e0c530465f861a29822bcc3070af22a2410c8a5e8af3003489a8307024a05a43f686c70d861b3436587c30eca4c7c3c187270af2146427884f5152a295c31189ff0ce115e60b49275068e0c2c186865f09e215e232fc67314d515e62bc84cc87b7003489a8307024a0c141ed89191246249448d816902f61b3436587830e4e49d41a3892f096f0c2c3118c4f0ce10f6e183800d060a197c53b8a6d14ea12dc1ed87250efa19de1a3923d1a460c2c278867315010f6e182800d0cbe29dc25b87c30c5a0f6a32fc00d060e049432f8a8b158e2d5c530458f8b1e168c0a2465f801a44d41838125096e19dc54488790cbe2b4233bc4b70fda40c436344fb895220c21e0d2471fc648f20e4c0e902ed0496092867714ba297c183800d14ae29840e481690952118c1e08a6b0c4644d427d467782161954685465f8c4613ea2e2c019271d15e62e8862a8ae3432c897821b21f113ee31787c90efe3bec3a8851689f30c2c638440d8efa1f0c8ca43db860a29521ebccd50ce107261828a55024b0034182812507ae07242548a7683930c1c182812514da00340e48a7687af195418281250216342c53942098a5e4a0a0e4c62d20961f24540877f0c46223491e4125801a0c1c10c810b0caa04946858a49150d04961838219151205a4092408189ea0202092c6150c521f0438593830f8a0c2c6388a9481df13c4634400d860a0c1c128800d01de04941eb83db0ae208245dc810b113a0c340e48ad102d20d26384938283930c342898d6f0e164e0c15686151f0e05a40e4869b1fa62b346e34209821622747cf830d17720ce45c18f01041205cc5778acf10fe2b0c30c811309b605a407984790f8a13ec27c90450e261c2c8d88aed0fd6192c39190471de22bf41a4840d01be0a14262457187ae0f6c5dc81250ae22bbc56781690f8a1c4436582988ae30f5c077821907b70c140778bb9024a0f5c54093bd14fd0f5e0778305001a049452a8bb914d62ee45c183d7021622745348a5d095a116452c43d78622297c53484db02d21fb430186110d8617148cc8765263e19941728d1d0b1a177c11583d709a206161f485a2824b187c0928185175e29aa0c2c12501de0c141838185061a02745bd8ad1133205a49c1870d0e064cac2bd8ae8830b049418281850a0a2a02138c3d104490616092861f060a) (ReplayFast.packedGroup 6 0x18b428484fb0a53396c58a450980f62f9c9248e9087832f94077c16901de0f0218ecf4717c904761928a6f023a2a7c54d8e35000a324418e85a9028a1fc4265850908ae106c2d1859f22fe08ec2f78957034619ba284c5a9028a003410744cb800a1fc42f185e70cde19b42d0936f03460a5492a424f849e115614a866e881313c491d8e5b17b90ebe64a858686fb16c42d48a20864b114c08e431d88c601ec552939d1d221f04278923b1cb62a82170c22b0b410b2e4dc8547038d0af633684f11d21047608e8a9683c3001465c416b852a18fc0f082bd2715047654c816b19222a7c165811d0bb22f7a08ec3890b5e138c323811d0af62fd2165c4e3041629bc17082cb15350b861c485af1ef22a82165c4631ffa13c43c28765244503362d180cd0b4105ae648816b177a2efc2318bc316c201ec2c38e5b09e2082c5e385a91d21082e0028e5b11b6068c310863f0a7232548fd93a909460af41fe8d79075e26c49d8801f064a194c69e416b99220b2c170820b0b0e188472d88db065e0bbc18e8bcb17c22c3c30a816b252e2f6218ec00511b60cbc18584d906fa2f4c4628b0d055a34844e1831d142e0c1c0738ad7254209da1bec37d0c42142458b861502d6166a177c539192a4ea425182ef07f90df65fd852d08c60e2403d8e390a121e143078681055a2c62105cc9117b62f3c5f984d908c6082c5f883ed06fa2fbc72d87ad09e22c4c2658cd90ed10df62318bf30a5e184c3d68b1313723392105cbdb0416188429c8e5b192a236c9b884a3065e0bbe018903e84172fbc5f98b130c2a0ab45e787ad08c6324403d923b0f821c2c3d9852904150b861708bdb17962f842d7845500f62ee45ec84a90f610b861658c9100f613641be85af08120b845e98bd507da1f4c3b687f517a2396c27884cb0ba222d2170c2e11cb613c42d782ef1cb613c426c807b17f61b242cdd29717d10b866488463071216bc26c807b0ff60fb429682ef1c7213c43c2878b0cda1d943cd860f2342166c17086ce8ff701ec9df8bf488130df42d784d90596324403d840917aa192c38987f517a2396c64a88db23f613c41f4830b045601b42ef82e28feb01ec8e444098812396c46d91fb03463542204c37d192210223f0c5ef0cdd10261c485af09b201ec3db878922ee3de42e78bf702d62ee45f3437d89b20b2c648807b179e2fcc5ca846306fa2fc42d583ed0eaa46bc2788e5b17de184c29787e120250df65f9846309b21eb41be8bef1cb6325446d84f107d20c2c2658ef319750df626c861308120df23d6cf470f59102623184d924761f0438587570ece071c20484cb09e219b42f785a11f322c4a1bec07b06fa1eb65dc8be485972da45b78b6516c60e242d782cb15f5191e92e82ee8bb30e2427191548a13223417742cb97723a2a15ec5f1106219b208ec07b277d03ce2fe85a081a302c46eb8055002501ee31b807b154d033e5ea91d717e502fe46d82ed23f501ee31d807b17b2191c067877d096e033c392863b017e0d1c5c840cf8c7617642e687c30e0618ac5f092210af60c2c4dd8bdd244a2c3a03dc62300f63ffc28480050c76231c03d866f066a32d2066c53f26e102fe31191df00f718f4537406f89b64992036c63b235901ae1c98c8e802f0bdc0b94005802e001447040699cee158c754401790a61164997801709a621a43fa888110ba210401dc4a91f6218b200bc01708b23b02010c21b18c9005e165845901a213c422c80cf1b1201ac0348021002e01bc036881d0076048c432815a80db033405f81b300da0c2c03d88030ffa1fec079880480f7008400b811d1fe901b60108017023a01b4035806905ae3b8c03d8f531f1e0af47d5406f819a00840b88623019e01bc03593190f5921d67c68e19043a3e0a437d28d1f51215e716821b1c5520360a181411ea1202e30591c690133b7c714813f1c2520062d588b4819f033c42947f78c764c52059c0b300f11c6e3a88fa482d716bc49540cf82d6033a0fbc5af0a564572067c853019e1c6c3fb81f7101a200c42b84e90c6238946c8929510020e04404880a90af1c6c3fb81f71d82200a0fbc1f7019a02fc0358069205d07de445803b10a613a494a8631188a36444378857070207dc43a488b819e22023fbc71b0fee11cc01d484d861a0d1a15ec2bd0ff500ee035803a8e3701ac0348bbb019a02fc38d482194fa431a067c84d019e03342c291cb067e222c2bd8821062e233a410c00500da23346a38820911716144454af79d1a3e4c7494acda18e42a453ec5632199299e867852b249d29261108e7c947b09148fb499f8c2618544cf4a2b852a3afa4ffc2ad14c1270e9898c7092bf0c349998dcf219d24ee02680849237164c8964097812e3e72448c65306b921fe3af8bea90f327ac4f384a713dd212e1298f04908f003413d483188860dea005c4070015208e18282f8891711b424548118e1e12221c6c479008e0e323f6c04f03f11f6e2bd81a0885310a4650454180aa07e2143c6370c7a2e32118c1c5050e08c21f0d3a51c790c662a0823f0b4105b6182824104ed04c61f083190ae600c40b680c3042500260c582bd026200223eccbc518060e1c60847ab8c1a1f6a3c1c32d0ee70c0c17c47719a4e168a07ac0f523b11d7e25684a914351c460f589f88e1319b407583e716b91ba631b8d8a8db3)) (q (ReplayFast.packedGroup 6 0x4ae450d83070f5507fe3638a590cea01f40ff831f25be2b020ffcb69103a13a430686031efa01ec8cd87a7140e16a4183820f16d903be1c08e2480fb19d452c807d01de07fc18f82bd179a02045e542bd89522a720ffc0ef07822a7a077cb6916c60c3415e407d8cea296430a8ceb0f821efc38586ff14de0c7c1568d4f0f6a1b4416287c5273605940b480ef09fa01f427284e1179901f60e2822b03fe049c21c84f10c2a01ec144919b0b5e16a41188b850dde156c1b583f700fa349c24e44fd8e1621943e240ef99d61f04385939b0f8a05a415687bf0dfe185418f82c51a9e1ed421c86d1031a144c54f861500f603bc144919b0b5208c427e87770ddd1b4e183820e8597118c16546c7817e033433a82bf150519d605f8aa68abb13a429343c188a60f045de85af26d50f0622984e51c9e16bc1e087c50e1a1f0c91343c182d22efa186c4e51c9e16bc186437d8b524a2a186c45316c1068627a8ffa830305a426d87d1263e1f12077c4e509b62f2a066c0cd15fe033436d8b4e819b06041868af1163502fe05f81a1019a0cb491040cd819a0f0405f861d034207d416680ef0c1a18fc2bd846909164d941be80c1130e05cc52c8a6f1536279c0b48783203e407410193a6819b0f0405f861d03420b3407780cd0a7b19bc197833108ae1f821e0c1a1059a02fc30e80ef0c1a18fc18383c108d2122c06189090cfe12de13b91e10a810f0631f83070af6187457c860d1ffa02e466988e508d24a9a1bec1df04990c96302816683430c9407780bf0af6068432a887b17722a7c541860500f60df454e416b82d619ba192c0ef017e0c942bd83c11506181430e807b152e16bc41c86d2878313b40d0437da4da3da2192c0bf1ffa13c430e866f06162e545dc8be516d22f6c0b486c6817f02fc55242eb8a1619ca05fc0ef00de02fc196860d1cf6134c18188db10f601ec45c860300f6472458a40bf953e0bac2d889e700de2a7c175863f01de0c1c3d580bf06490bae54d8a6f153e180c03d816909b629643e8931f27060c2c46d918d15410336306863f0c4611a4638866d27160332117c22f05c502fe105858680df2a94541806f10d2192443d830505d616c41e0837d08a6286c25b80bf143d12de86787c90f961dfc39484b7068d0bae037886910f60c1432a80ef0aba1834465894b143a16cc2d68bc317e219d42348c711a160bac2c3853d0e1d21ee077863f0f5621ec1e08509064921ee077863f0f562f0c2d985ab143a14245f848699772180c434807b0c262a7427088b490d301ec54e8881154101be54180ef0c7e2a7c037887b10d20f0243dc5af0c7e217454b406f90f620ac301807b0f4e1f04867888b00f601ba445c07b16ce2dac440c8e71ed121ee43d887f88a6210243dc07b0c061e9c3e090cf14de01be54d806f154121a618487aa90cb05a45ed485d801a1eaa2aecaa5177220ac5dc80ef153e2a0c31f88650c46003442e87ab0ab92196311885d0b62286c638830b1b5d2176301807b0f4e30d43e0830b219e236c3388be709e23b620b5c16b0199214e23684869083136c2738bbe9057138454e481d89b62d923fdc4e709c22f020d8c0c501aa06c2286c50d01b11e0e0f58a9e819303243b44529a5ce4eb492244a596a60eaa0bdc19f094903be0bd80ef065a4884077817b065a13ee46d8586891734843fd42ed8cde17cc3c141eda6a212820bdca9915062ee424584fb05da32440778a9f0af62a744c38d2109ca187403d8aa11536118c52c8e9910f214a40f685a922aa3da447b847906160aac815817a902307ac4db829d0c8f1e3c371918e89f70bb42458bb91a4203bc30e8c91153e13ec2d481ed0a533ffc3f8866f066a115c06c44fb89ca01ec3d3877b153a13ec7fe42ed9772122c0778a9f0c8e1874304866f0a523ff417680cc900b13bc7db4647952e2a6c32381448a5313bc107448b977238d42944005800a122a04bc005012d200e00288108e1f001438747fd800a20aa0d3c005034d1aa600286a88a77001429d47fb800a270a3fac00525b91f860028956878f00141e347b3800a33823d8c005200907ee00281fa8f5b001490c4769800a4c4a383c005257d0dbe002836e8d9f001438346c9800a366215ac00505691a0600292028bc300146fa45d9800a35e22e4c0051951166e0028c9681b3001406c4033800a00ca236c00508d914a6552800501de188c7ff8d21177232442cd8a9f09ca14a42d481450fe24614337459b992248fc54f85290abb16bc54b452980f61edc3d387c30ef618b491d852909e248f458845478f3a1e4a284c24119a203342f7866c88fb044448e44418a7e49aa204c55d137d0f062d893b8864b16bc2d48bc6863b110469240ef953229bc077831d19222a7c2bd8a9b17720f04231832515410f06588847d10fa24d218eca9901de29bc2bd8a9b1506118c648807b153e05a452c8aa10a560c72192c52b0c364974743431d855a186c2f08ecc857b3a2c5b7411d800a227c26591f508ae112420d93130fc2167a037c4db0fa24c7c0b48e5b11b613c4185887b00dd03be54c8c9114de0c9408e80ef10fe0c742d882bd0b922f8215ec4630c4601ec15e40ef983a324403d80ef17b62f8450c8bd90b6211dc3e0840916b503be64883c10a1216c40778a1a8a132a94231807b0f6e1f4c3e1877f2476) (q (ReplayFast.packedGroup 6 0x4cac4c746718c2a18ac3e4877f0e35145e09986150c561f2c3948517068e3764598451789f2336a01dc2190c5a0bfc01d851708a619c434d85ad277a27e2338c1330c2a18ac3e4877f0c72188c60e88b50b5a1c6c4f745178266114c30a862b0f961ca431c85830a2e307445a85ad1bb228e228bc62b0f961ca43e4877f0c72188c60e88b50b5a1d7c3a88a2e807718b410c86430c16185417f862b0f7e466400691a30076145c56d8f9518f9145e3058643001a468c3118a031ffe21b441c403b8c5a0bfc10c85170fae192401d42798132025413c45178c16190c00691a302662aec3eb86490266185431587cb0e522d2c3058643001a468c09986150c561f2c39487c90efe189c3118347061619c427885831c6a145a3ebc60b0c8600348d1869b8266271210cc62d0432114c30a86390d36307436388b48d37185431587c10c061afc1c087d713e208f456942198c5a114c34d862d04320bfa38dc4a90e3648f210cc6150c72225c60e88b50b52086453c48978c2a18ac3e587290d7e0e043eb884d14f11a6e31684530c5a0bfc30a862b0f961ca444b85a90d360034459862314063ffc41c4897912e271660e8b56912f18342768cde8d373764571458d912e16349cd42ff8c5a114c17f862d026618e430a8d13138a2a5431588b50f821efc3b391990d362c3c2bb8a12961f162c545900b15111a6e5d18ba50d36409a4e2c1330c4e18542bb89c5142618a42c18b8e94271f1c3cb8a8f041226124e2c6231a2619b42788a870c72185431588b50f82162c3b38be315111a6e5d68577174d18b64e2862d0c7218543018a130c561f043df91990d362c3c5dc8b6109ca15dc5b64b618c722d82587c6150c561efc8cc8bb9158213c4679917b253a22e234dc6150c561f0431c86030d362c3c5264a13938a284c31c8b6f11712db668c8c09222e300a5b4c52f0b6a4a0a4e2c9c50c5a02745b68b6917724ef455b4b6d8c2a18ac3e086031a322aa2587c7871c4a0e0471c8b0e813b38948e7809c938b2dec4e286390c2a2db445a4b7b8c5a389417f8397080602725b7c4e715090276274860d001a34cc66f809d000d18b631c879f117216ac55686390c5a1e7c45c85ab09662dbc2c18a9696df18e430a862b0f821e7c45c85a90c062c3a5b3c3811d4918b65b7862d0f921dfc5b38aad155648f427a8efb09f22ada5b8caa302c52da631c8b6896df2e7431c8615199a2db62d58a8496d719549904b698b56138c45c4b678c2a18ac3e086031a312d9674d8e9f0b263a025b0d17b1171017e1828f2700be1c3a583c30500bd0bfe30a862b0f8218e43018a8d0b521e9c26d8a88847b18e4583405f856608f48fb82ff00bd2d6e1c0829896b31f5c3088a6a96af18543a94b4f8b06249a5a5cdd9158903be07787d6967b16a45314b338a6236fa012d1dd00492cae2758cde963b205410b4b1b84062a3a1e2c3c50b0d2c5e27088ba962b18e445d4b11930a07ac4f24a279c4a0e0471c8a26942716b42d58a12961f3464557450d8a1e14324fec5ad0b5627f2124c24906012c1e2d68476840b14bc2dc820482df009c0b748658a62219203ec62700f9032619680c892bf184c4af420d8b9a0832515c2f314552bfe2358d9e95fb0a045ac47f38c721fca2eac6050ba91a0e30d86828f63190c3d84afb89c243fa1d9c61f07651ad607086b4825f139c09743f989aa0fe2322c30725a5096e31c825a841b1914106459589b2165257cd281271519ee076867a95e347f4620482d843e20b253ec75f17d522fe2d488be8a9f138c2a747ada3fa1eb251ac4db15551d7e5f6875f096628ba4aec4ad09722572518c3871639289e26d8b32944322e459d4a1fa73a2ca250ec4db17fd286e53084a914b928662728c04942f06b40b14a118a1e31a2434cad309522af2340c30710d219fa0b7c305005e006c3d68681047205bc06c49419282284250aca0302e1281e7b58ef7201d1ed627287b494070cd49d64a018c2a46a2172c2e51db5277e8d28abe93af2cf42548b2a93a300bc23792a6938f13842738b20938b13945cd49c389ce13844e346a788721a9a4dfc9bf140216a450149bf8b5a16c45a14181860606024ddca35146216b461349b189ca139c58e49ad81ca09da4abc957142a16ac51049578b5a16cc5e3494ba4364e6a49ac0e704ed24ae0738aed191e02aa484c70f1a1523de1f6822d013e3c72473c4e709b62c7a2ebc60b1d2d0c7618e85d708f523864ef89d7135a02044e848cf860a23364348272919733347249210869b0d3432b48c788ba11345c048c583461442446c9790b41222e2d58144910316cc4f3487ba4e648d2434d15104ed219629a80f49073115c22480d8903b485c95e47c58b560fb48c54751a47a1d441a347b589ce30023c1c59b26d1135e26b84e313891d5606080c50a211c361838ec8890f1834300864d090d1b6e0b487548da3112c22d80d8874713b41d18487090a0e4c38743a389da11ac236870f074612322a0c2730a8209da363d1ab02891a6e51387a68a77184426a84f520ed13f658383ab1c490fde0d180d884d316cc13443c18c6e492a186c30521810af6237853a83ff13942738bbc83031b3c3d64081863e4c4427a81690d361f8a03ec6c714b219d403e81ff14de2a7c54d831f0c0601ec0b48081030216bc2d485b11782) (ReplayFast.packedGroup 6 0x512144caad0fee2b1a068c0e901a20a242d98bcc84c7004c5048b6681a318bc3e3874102fe45ec0098a0901a20e041318ea513cd098e2bb85b31562296c10190b104c63c52144c9e7096627ba0bfcbaf01d215dc4cf89c3131e2efc4c384b31c9e0a244cc8bd3130503a62c184e9175e03a418383130c8217d496c8559000e09cc92c829519420faa074c60b09d22ebc73d80e9174a0b3444e810b0232045c3d9855907022ee48bd85d71c9e2a0455b89f915a205a40bf40e99c4a2ebc31382d701d2375c5dc8ba522f6175c727892f13322a9c4fc84b914a503a698780891c9603a45b5835c97a70cb46384bcf9c8e22d25e6caad09662a5a5e3caa109662b525e2cac709662a6a18dc16905cd0a8e151831a978711c431192bb20dd22ee03d87fb11752dfe1598b7e9783071c4c64bbf931216cc4b44baf80762e965d28012975b17345c34ba784ba3d025bfca0916fd25764ae8bd7096225425d2d1b119f92e1625681c692df16bc2d8896e84030c7c98187bf0dfe1f0438587d50fbe10e4308858927560ab49cd82c5045608048fd8b850b663042523c9770b6627221b9c3731739290e52385a914852e8e04a88191e16205a4b0c96107da25524e5c9cb013e25f2378c3271cf2086c74743458da2161a132c2650de20d125ced1e118bd1c063d387012655275e4eb88ba973743b460d459582d216525cac61b040635044db424f8c7e077c1274b91865e236a4ebc9d711692e3e0618295119a109c13b4b8d89ce136c6054b8383d62cba0fbc38903ed2c06638832f06621b42529c81926fa3c2a0eec21526fa07742d048f195be368a38bcc210712303a22ac4550e2d033e58080ce91af181452948af852e31c238bc7170cdd22b648188af107e235c45688f096f73bf47ba4b5f96be19ba0fec1fd0cdd2dde9a5859e96df16842d1853f07f91aa601986a901ee127a38bc7170cd928666238fea8c5b18b430990948c5b180c66686291432139431687c094a31b647c04a2d945a29425b6c5cf165d275e309861513ad05ae0b5866c96cb16bc3254a51982e16cc5284b618c0a4efa58ccb9717fa2bac58c4b5997f62f241f68be096af49d4391870b1f324d1219fc1991a5a067c17d419b85f20cfc17c819b23ed2d2e439813d1bf52d16276820e96432d2c5a28b20969745a475083d122d52d161e983cd1d452cee72a8b3b21052cf62378f428ccb30bc61685b518610c5630c8665062a1f92331c6370cc52cc61c28b28876f10dc1db4b01967a2d146144af396622c04188831715e52d161c1838718292cf61c28387180d2cee1e79084965f18148564b2783324d6c17d4b219d4e0f3c8b64b1387f6169a1bbc377094113f6712836d09f921364268dbc961f155c2c34a27944e127a524cb5d0939281e90092a7005e48723b5c76b005e100a4eeca07200d1a7634e89dc948b0db48f742bd8c8214e415e4a398d9e4b42518cfa3200e0f3c77e8a30857b400415e8032946b349c67e4a319eea0f3c7bb4a2f8c8214e46df49159c2a086c70b490f921e28dc2578914944f035462d4a21805e0eb250fd1cf143b001c952925922a1284e29b8558940f3bd410e8a0694134df49a249fd991e4c9423649d389da10aa4e3c4e923e523e687c81411fc119c647c8670938b39e41e68e76934328c45914819934220647178e6e934343bc52490b0927b016c1d6486f927a087c437493d9f2e04f47f34077850201da48dc41b165d239e21183a691c323844d04897865e1f82426c84d043e2d92426d10f123644c23afc75f1cf901de070821f05524dd403b47d783d639a23afd105079e441a3a8c0c301a606ca38dc3d307a2321c11090d48d3b272c1f689d28ce319c48ab469b81ae4c6a338ce9d079e456a2a4c6070f721e2c1c385490bb63492002cd43264a0e8427690b91fd60154002869d161118b668c8a1c8baf139c51a45d589b62b42206c4e509b62ae204ec4e5158901be259840d0a3900ee0a2806f013a00ec2ea8453136117560378453007601bc31685d6813b00ec2ea806f0266239c2eb809d13f917562ea864900de18e401d867117722d1498187c10f0e289c50f467180de114c01d806f0baa26c45dc8e2507022d622eac03b00de114c2ea45d79c9e175a2eac5d50c06496c3e093030baf2ee4535406f80de00ec2708a6080df00ec530806f0bae00ec3138b2700de00ec31787c90efe08d452e45d780de00ec50d867080df01bc099806f007619c42eb8b3b05320e0435f45d78966175c2d486311625175e2eb8631017d19c601d8639167a22ea037c03b138e00ec037867114c212cc8894671807618e445d862d8b56296a037c03b138e00ec31c85d5117618b403785d79c9e29aa037c6030c721edc3e1862b0c26189c2eb806e8c5b18e430185d50f721e2c2598a2125462c822ebc57d14c917562d485ab164500ee01d81448a2f18ac3e087c30f0e1752165c75705950bfe31e88b8846b12a411a42199a860e8434e81f1000900ee30a82ff0c561f2c394862d043204cc01d851708a6175c34d8671127a336a338c6150c561efc37f86230aee19c45068a45265625d234dc84d1411175e30a862b0f821c2c31c85ad1c3e2ddc45c45178c5a0bfc10c803b0a2e175c30a862b0f961ca41a38dd91db9175e00686230bae15dc30a862b0f7e1bfc3388a7715aa)))) (q (q (ReplayFast.packedGroup 6 0x80401d44f98f6a2d9c38885cf006a303427c47b597721ed401a85cf082a0cf23dac7b5006a173c32085b313e221a60068d328f6b2dac58985cf006a1ed45b6814510d22c525b5c5cf006a1ed45b58b1316db173c01a888a962700d42e78b670f6a1c4427ccb13067a13e41a3471196ce16cc2e7803514c627c430a800d0c561f0438591930e212dae7278bb915c52d9e10080350b9e2a3259ec00d06112c4e30187230e4a2eb43d34af59e6219ba542c45924f122ee04f8dda8b9f175c54285cf040200ec52d86150c561f0457a857f13d2105c45d4af58e16080457a4a8589ce16bc2e78167070a14040f58e4f040200ec01a862705a619d454288b90c7a15f40ee8d5b04062c4c4f94a85840200ec01a93970afe295431e88b50afa280238fc22b2599173e4c484e70b5e260445c863b13191736278830b0e3d145e5428a5b19b60c2c18b8c71156d059e30185170b9e17340b34b138afe29ea57aca8514b629c40db8aaa9117222c5574a538c7a2cba523c63b15a128b61c28bd093fb26dc48649c789ce2ac24d8c6730a460d6a4cfc52b172925be3048b3c8c370e844fe42058c360812467c60d168914fe29f8b1280d711ac03548c18c6e30d23e2c6390f8920c606088ce8d4f0a4435347778fe214f2079c2f301e51d4e1e78dd089f7090467a8c5685ff18348f3420184020bfc56b889f01ce122a233c89f08ba113422c876909f50bfe100803508ce1d4c3cf877706de260c17f89808eef119c100879f0eee1d4c20b8831117707ac280483193c2185445a85010c7a07ac4f1477788ce08043a98035181a27c45578a6314f216cc17f47538c4e19161968e630606122c4de82d703520d62233cbb90401061611581848403080401a8ae3156e119c27385af0c8a2a042bf8e310b5e139c5e746458c7a2f3a077ce4701dd0df63068752847f0c84244420188ce080411f8645028a4c0c3e0879d0f0e1f1c183867f06fa08ac2da8cb30eee2ab45558ab10a7615f45e64777a5460fb454d857d159519162bf823f0f3e467452d8aad15560204538423f860e19fc56b8807047e18343a98d33028a4d4c38e86d50dca16a410d936b131108fe56b88070cfe4c0c3e08787060e00d4313937d047e051471c845d0156116400e874517560b5c0d683590c8a0a5419586c985e61b2211fca4d0cfe08ac98187c10e1600d42bf823f14b64e6c538423fa6061f0430185af047e355422c807c840300d41008aae8ea719044e3420188ce00d44c88a6326d600d42d5814504021c462bf8a788a0308345b688b488cf00d4280846713321c441068ab713f228b430184e723c63514460915915d1119e280846726061f0431b85d72335119e4f485af08cd140601a8ae3006a27c430886370a02105445a474f9cce0f3c8634747895a37c22b3c79f1c9d14062d98aae88cf393c27389e8882f16c42d789e887530cac19486d086df25bc523433d9c9e2b8a18ec46910050ba623f81c705bd0b26418859e84970c9c3788e6a83cf47c45aa41cf8c7618f457a417f95be092a074c2ad05d103462998b7e806b034401a8a5d02fe00d42bb80d1175e189c55f8aa9039e2b5c2c18e35157203a40a28bb90b560fb48198ac4839f034401a8aa9149a15dc91889eb0b662e943a9814482ff073c0688035149a2aa40a285ab02fd073e2bb80d1006a0ea410a8baf00260a246eb898b157e2aa445d89ea806b00d40e784ad2225073e01a8a5b039e05142d580d1136205fa0e7c577006a29943098a5b01a226c45d780130b060e041448a5913c212b42d986290f821d3c20b40358aee03441d48215175e189c30a831d0c561f043e387bf0f921d5c3cb877f067a294c01a917b133e051201ac6ff149a15dc1d48215002614cc2c18381241a0a2423f847b038e2efc5b585db0bbe1194233820325060b242cf934506de08ac01a8051039e04ec09e82d71ce5073e37f82c526ee1ae43bb85010ace27a442c874703ce073a2b3c5b3126227ba19ec615063a18ac3df86ff0f821d5c0688a4d0aee2ebc2b380130b060e0419e8289177e2204256847f08f6177c5b582030592049c0888b6696d727cc2d98ab096cf2dac2d98b67123d2dae9ee8b67835a3432440c881152d159e18e857701a20ea410a8baf22f605142b3899f95ae16ac403881913110c760688a4d0c2a267c52986290f821d5c5b3801307020c725b3c0d1133e294c526817e94a7189c2c18e34933f2e944cf49c39c9e2a9a4cfc6150ace18a43e087570b06267c4c4898707062f024cfcbb9175e034452683a90ace15dc10a899f15ae201c40c499f904e392455b89f915d222ee04f82031e29159e0a28577095a160c4c38aa104062ee455393032386159a144caed15ad098e1859368847f211453940d18b0603420bfcb15028903a62998b7681a305fc5d780d101d208fc5308a590966098a11fc0e902fe2ebc06883070c4e185431587c10f3a0a245e6857715ae227c33f8bc7009608ac9be8bab178a080c16b86e5062608fc0a283eb8b560fb463f423f8a66004c11f8829072e2a8c2419040851305fc5d780d104c72b5c33f804b26fa20620bfc0e9222a263c4c4862f0f921dfc28e40d181d205fc0688577178e184c3cf8603219e22d43e1807b09660a220bfc0d101d222ec074879f01a205fc301862f0f821f1c3a0826324b6) (ReplayFast.packedGroup 6 0x44a401e8281079e087c46449cf85ae0b4c0d4936882db29340b6880ba49a4b820b6ca4d0b0229cc169858302ee0da4638858122a210ec22f868902da4d146f689cf1616202c8404a738b06473418393690c8210ec4058b54949b4b648d88012948f07c40f7803286030ad41804a4392fe46ec2ac47838f064da251fc0e522a128ee5fb8bfd0b6a2fea517c6010aaa2392516c1bf15fa086c7ac4a2196222a3250dd1372202087c753482d80ae09ea3e2c56310590b2e3308eae81ff34042fe80fe843307bc27682cb0e1e086238fc5dd0e3e25aa26cc4d90f89283e2608d66941b030c060833687ab1f043b383d493d7360c65049e9982e2c8c18b8b9e912b050c44a81411e9d202640492d493ab3a2489183cf2241099614e82648de31c6c37883cd1d19273684b909d079e3972227ceff089e050c09f8e32938f4df413a49bf803628824d6c6050c0e27324a5cb0304f511b623684888de31bc485f492b932a488245ccf2f1c0a0f3c796474f8e9e4312449d2051b8110d687a843521f51fce04d80991066213448147d98a4606ca134ca23053a09a23dacb7b0fde0f347d145c98b9209ea3c1c3070e8d1dde29b81ef0ab11d4e2fd882908d91d1e4d688cc8b2f47840ef4595959e27dc55a8a7f028a308c2ca45478a8e165a376c52f0fe51b663038abc8da713c424e46c79a4a176c1924675931a07ac4f645d580061b6412e8f9a8a7f4a1c48644fb83962bfa265c3871551115630284e303ed105e34b83ab0911103631b8b2e87f7015458443898a8a1f641c48a2c83bf077c13943939612274a1b3c29902890d16075817685cb006401583ad26190b2e276853f07260fec136842a857f19bc33681a3107108c68578144841b02641b340a78be217ec05341d180a20eb20dbc7531bb9066e0188fda82cf07d410040a788aa168204ec5b1170501f603e803b0c4e151404e80a70fe2059c18284fb267e0cd4199834482cf083403e803b014e027426580f2823b1bb411840f3801a31c4508820f171e0cda053c09d00fa1514053803b04820c143da803a814f391c31587cb0e521f0438580a701e62b4454081b714d503ce93a92f5057d029e1728a94814b09040cd409d841a01f401d86270a8a027405288cf061241f446d80f3145d02961068451014e02743138545017e029453e862f0f821d5c4f5841713d9029660e86270b62029471a81d0814f2ee404e40a58b6218ac20687c12336059c31d83871571027672380a5013a27e2052c07d1c8e1d1c31587cb0e521f0405380a513c1029e31b9135233502966ec89e4813b18ac3e085d5148e466a03ec0a7014a02742d4863900fa08342a2811d0c2a18c4530867509662c5a08ec09d014e16a431c80efa26a22d2053cbb9014a03bc04e40a58e8e02742d48639183a22e450d8b1714c102760a2809d0c1a1b1c10684ed0da502763638145041a01f444f811d013a391c5358ac508a62b6c254862b0f821d5c1658a81048205b429f80a515a2029c20b818108962a9a165c605108a0b2c56846c7841a05143a386c70e83188c3bb46c780fa2b6c72389f9148e13842d888b489bb115c24542e189ba1e9a03ed3030f821e1c03e86bb03ca16a41708307041a181456b8453014e1b1c3d585f712551b1e98187c10c6e252a03ec07d0289145e69a889326d10b8603e820d0e8e1b1c2a285170e820b8472785a9137e290c51f831f1fc91b1e86886c726061f0431b860512951b1e2a286c68e834c0c3e0870b0c6e18142d88477028a04a45304517a6061f0431b86050a2e283c50685a908ed145e98187c10c6e18142d8847714ed0f5699b8de085c3136c2708a3a80fb1d1c10686410a2e14e48fd8c9508ae15f49be89c7060e4cfc3d5891b0cae178c2ba83b10a8a01f498187c70e82189c3c18e3505c20f541c38a72938f145c29c820d0afa1d1c98187c10eae18dc89a919b13ce27844f6841705c227ac86889e2929730743d345178a2e1d1c10683070c821eac3c1894b13aa14ec4e38aba93ab189c2288e34938f4c0c3e08757082e14ec2288a9c92971514565898d275629d442dc2410f6b0c642a047839436298429d8a5e8a2f1d1c98187c10c6e181428b91350f4d145e2d8874726061f243bf820d13c227bc28b90d113d612a469189ec8e8f114c10642e1a6061f0438582e12735145e4f989692756278a106c5450419119e69a8dc5113e06543a886d0882f0e1c5c243a9805e05c2131c6370c762752106c7b50a2e1ed420b879f14b618542e781e5041a18ac3e087870e16466c35d89e9028a0ea48fd8c95267e08ac21d8a710afa0ab45aa826305c50ea63da84170f3e173c0f2820d14b6185431587c1233627a418387870d760514385885b07522adc88d816d04ee29c4115823b055a0b8c18587830ce50ea62338ab110b6296c4c493ab14e20ea41864467955a2f3429d8aaa882f252c20b87b50b9e119c3e0857d16262a5c52687471551252e20b89c688cf189c9818ab708ce07d220bc7b514b618542e781e50c4e16a420b8145150a2ac48fd933f08ce08ac5388ab7129618aa542d0cf0a5616a40a2841706fa2aa43e08787150a15324e3c5cf03ca46cc4e38500962707d41be830709d234cc2fb8a1f09091ed627385af0b9e079428045cf89f200d42e78aae8b4f0fa411585a68e23080c56e44f989f2)) (q (ReplayFast.packedGroup 6 0x1c7487c4083a1fa0a44145840521e101460258f0c806f00dc9a58f0c806f41a40288e7304de43e404190f507a200dc34887610d1a1cbc345929f00d63e3c8d890f308f20d847b083bb097a0e3421b85d481070fa4028809721f6065c1de81a70886026c0358375010640a490089ab02e205cc9a8801b020a090c0af81810211020e03581791f1d01460358f8f1ab201441ba83df236a193c90085390e0e020c2d082432591020e693809b005a006c08282bd2401014602891b121e5014687a90f907ce01447f0806b1f1e09bc6ab8d5b06c20f3406e80fb1ec210dc87e4051a1f201ac7c7826f077a0534041805121e634445be40fb88f200fc39b873b0e5e1d841c584bb09be103c91540dd9afa47ac9af40979ce6037487b90f900d63e3c739803904de0ef421d80fb012e117c1e580790d164a7c1f183bd21f243cc9af86d721e9025e21d806b1f1e00e413783bd1ab2357420e841b08323c3487983d300f21a2c0bc87150d5e41a48148d7d012e3c4c7f0827d06860d3c63c90f105b6063c191866121f903ee73980ad0a2643e40358f8f007209bc87983d308f2312a056ce7301f642a413783bd08a6439c5d590fd01c20a140ed86930dfa4bfc1528f0d04a202b207dc3e300d60ef402e8557089a114c07d83a70b8a130442940fb8846117c27483a680d7048c03582b91c4a03ec7f080f7024643cc87c87ff1ce60f4c1cc42b981f63f8409190f321f201ac289826f0d221d8471287ff1ce60f4c25f812301f63f840358e2501ee209407ec4530b9d03ee15c90f51ab235741f8802f01f603f421e83b887e3048c87990f9077a0fc41e583d308f90fc683485c1205243e4035851304de0ef461b86b923d21d8c34884bb08e60e645b98e72873309bc1cc42b980d60ae40918e2485730ae4229806a85730ef42498f0d076201ac2518fe105720fc421a44a3a1f2048c87983cd00d609bc3ff8e73006e1a2c94f935f21f60fc62919068857343e409190f3079a01ac289826f04661cec8f48761186e12fc81485cf01f22092091c2b921ea43e48dd8e7307a246ec7398aed1e1a016c13780370d161a44357876107e211cc09180f701f220bc7f043f1a1f201ac289826f09750ae60358453237e016c2b6406b80d60ef415c841d09250ae615c8e7307ce128a15cc2b91e190ede87390fd050a4bfa15cc73321e6128c1ee90f506c20f2c13780370d164a7c1db90fc80d70ef43a582b91ce643dc25183cb04de0f7487a868f00a601ac1f8874ba1ee128c1e5826f1fc20f7487a93550e7647a461b90290b831704834473387c6128a347c68f1e191c6603e8aa4894701ac4538e3521f111f649d8e7287b311f42c34399806e4f44786437b8aa64af2035c3bd00d60dec3518b5d211641a21bdc39906f643dc1e590f306c611cc1378c4506423c34021840b07161cb4399929f0d2a4d5401b90f507be39ca1bdd0f900d60ef421d845f07320dec251848506423c3487a83cb21e609bc1f38e7321fa00dc21b868b253e3d821ccc3e300d60ef41ec90f521f2016c1379273102a1fd487b87dd1e1a1c740428e7280d70ef46ac8d5d080e01ac3a590f5087a1afc212839900b612041d08f0d23de1eac0068719010a23ce854826f1ce6439c5d5883b84ba0a8a3a5c74b20d120be61b90288e9743e413786bf084a0e6420c8f0d21ee47b4739871d87a21a3e1b2842f1f9a00da137c3bd027641a43478e7311f2064c0d9868f1ce623e487c81431f1e04ec07b826e8d1f0f9c34746e7823e046c07e84848d1f04ec1de80888c9f05e4814447d8aae2eaa202c2f721c50ef60769068842328342ec41b188fa2a62084c1b1105e025c2028108827b04f4151412d816e001a08ec64d0c82190c2038251023a3c8c10881ef0aae09b4968842b13360fa4900897f134e4bdc39c812d0e3a1a3c4b9843700860ef476542118c9e17d42ac842504f5047632782730c9e09dc2ab863f080e0944542927f12fe46e40038739025a1b9c41d88f304220d8c36092530dca1d2c2c9811c950b25fc31a4a7d88c622fa539c5d10341299e10792fb0cad0bae19a82ea94a3190c41c89db128308e413b416f82de03640b882391c0120f626a8d388ddf4cdc80546d989361274238810c8d4f160405f416d8c06160c2bb816d12ae4cd21fbc43f07ed1a0630286d88bab184c533436b969607162ea8a50837700749c840bb84021a72005c01f0062190c320863f1f7e29cc37280bb000e20ec19c925925a21b9c41e81c50336493412886e712e63dbc2ab86ef0e720dac005868081771b94032864f0bea17b431f86410c860fa490089a703761a3c046871d016e25cc2ba931d0176158c4a086a706b246e44794a738c7e19049a9821525864b04373855b0176001c38e843b01a602441f491cd263a25cc4d3845300ce144435388f28f5f068c2ec42c58c320b1496387ae939f273c69a4a4d863e1d0a32ec31f0cb9075e18182410cfe15040eb8cd092bb399485f83d12185204e5aa93cb0a46204c33848c99bfa380c10d8dfe901738944ae416d8c564c0c3098bf8819b29344058581019a29cc16940cd82da34d401d8a4d18e2160c2bb8d271a6a09442ab858312fe0c344648671019905b6526855718e215dc2c18d270b0205b406283fd0676008c12889cf1a6a25fc1868b0b11934534878914f1d2a) (q (ReplayFast.packedGroup 6 0x114c06692690c16006404a80bd0b060214063800d025a4712063c4530b02006401481f3006a221205bc0b70196031c05e80190052114c066860b0b0214142bb851f0192069c0f980348193240448285b5120502de22980cd24d2182c22e8577089a147c0d68e7b016e048c116803525d203240b0c50702da182c2c1845d089a114c06692690a3e02dc2bb8123038200d42ab897f03c239ec974816083c3329c28f84f106160d347128c8d142e31b45dd87df0ce2254205bc60b0bea001c52181a3016e069c41340c98a1603240b0c16103c108b62bb851f0b022b9c0b680cd10a207260a285b515dd06b628f816d10a216042bb80cd00762b9c169851f089a11742c184530c1628ec28381e1034e07040d6829712f20854533801d005a00c459e8171060106b605780150ac644ac79781ad139605dc10d8820838307340d7d24d189906b63388f2f07b2272a0d3c00d14ce17644664183804647720b6c4530a4a07042c181c9019a05b40d79151045a0c4c1a981a7019a05b42c181c1039206bc8a8822d024649343058e7b25d20c4c1a985570aee060c22683c9035a204c4ab88411c9e28944058f1e845b4734096418382da182c2c181c10b0249340d791510392155c2bb844d04d231340968813154905b6121852308ba11340e085830392155c2bb858103ca0334116826f249a3134145816d05a619c20b6c58300f6060c420816c85170bac339925106660b4c01d87f301b109be30582430382160c0e4822d04d204b43554269889a03341ff422d848608cc1164243a2360702119c0cd0d1108b630581c10b060724096800d238d07fe2c1818303fe05b20e0c5810381073662691bf039903c67cf80f115cd076e29785ab0a8e15920e6c3790ab107062918c690381070e29a855881e32ad457780f1159d07060668453006a15dc5738689156a2bbc567814509b20fb42da8dea837b44c486682211d3d069e31f860b136214941a740cd88a603320c1c1831381064627385b30f6d060e03d8bc914462e5c04f829d193e09a2066c5330aee2234226845d268a33f405c80cd176a17620c0c60b213105f69cb898082bf044452e414d82d248f40be8cb109e613dc1a3834b061e098464441238c1647ca08ac30304720ca417e410988c60f52078c4d9028903762c480b50462003429f40b589c2114c49240b39242248c53e8924802302cc496807d124e15dc0088929122e241c16b8203002e085c4ca80c301a60d6c4d881b2802302cc496807d124e15dc494891705aa00ec2c18a351412241c10180108167245c3fc857b1252241c4958203002e0b44910845708921da2056c203002d025e622892081071604493406b89d63eda033c2931295018e1e991bf2179014671f901d043e4082023c2170c423caa022c5ad045a0ab432e40379616420200bc01507ba004200ac0151ce6005c879803707a643e201bc01721e600540089069006e43dc0358f8f04de43e46888479128a057c24c804508163c34203863317aa28fc27c404584de01ac00b8d111f1e43cc87c8479128a00540af813527be00dc87b804521f60d8c739803907161cb439586c102e240a2022c01721e60054739801100d63e3c1378497091e057c87c848908f20f4c4a24017802a00441de8017015a1a8a00bc3bd00224f0c786843d20d201ac2038017009223cc00ad1bb0029005e6c1889d16a9005600883df20d201ac7c780151fc2053479c8f0d207a193a00ad0f921e600441ef83bd02ee42a4028806b1f1e03c40318479006e43dc1b18047012609bc02280170029011601b90f706c6102c0358f8f08f2011c022838f01e209bc0f481150d5a1bf41db404580d63e3c0788479008e09bc3988017839a0452008c01121ea41a401b90f700d63e3c13780170a26148c29290f921f601140a68e730e3a0f44786935515da1cec87987611ae5011601b90f700d63e3c0cc8d0b2052131c16f4017a0d2004401b90f721ea0d940358f8f04de0ef48ea8e73007243e438e83d11e1a4d5405a8aed0e761cbc87987611a1e11e420384bd22a213e2008c0971fc200dc87b90f5002e1ac420083f3002243ec263902920d206440c6806b1f1e03c401b90f7085e024c137817321f203748798aed0106439c33b8f0c802343d401b90f706ca10bc7f0809702460efc00b86b108020fd429783f30d6e17949aa83cb016601ac7c780f100ce024c1de8d571ab643f46de85b90abe162c2da81772152011433c81c302120044814410980ce00dc87b809300d63e3c0788365008a19e40de9069032e10bc20083f50b120424878818b053e0d0c19182db02e5042617b92d0802f00dc87b90f51fc2025c091935507960d9421780b300d63e3c0788067012609bc1de888f0a3630dc9e0818321f640a487881772152011408483f50e9219f40e0801721c5042601b8d590b120422091c06b1f1e03c401b90f706ca10bc1378d590e6e1cec20091e907ea146c61b93c10b1243ec81490f1021336f41538cab05ee19ac12740b39fc243d401b90f700d63e3c1378e73007204240599354821339cc87a83d121f1025e0358f8f1fc200dc87b90f5085e09bc203809721e6102c78688071ce63724023823301671cec39f91e90d2a02cc4474097880e43d483483bd15da3c3404b8e7307ca127407dc52316b9025e01b90f704de) (ReplayFast.packedGroup 6 0x374095862715aa4d144bc80ad94c2263c16980ac81bb04ac56a861313de051431c80f0819b2b6c31b812b15aa184c4f780cd15a616c407740cd825627bc06680dc81e316b407740dd95162b54309898f0c56467c3e540cd95b604ac56a898f019a29dc9d58a60819b037407885330b0604ac0098a35111a263c54e81e50c82182c3138adb15aa184c4f783031cf6298406684d304061eac3158e4f0dc22b1c55d8e350f821f1c13084630eae4cc423d8225079e2282095c57701ff01f456940f193de44d407f40dd93de2b6c31380dd028a16b4078839b0742307471a8e4881ff05142d68e4f15b503c64f780dd028a16b42b38ada81bb0e044f78adb0c6e180c29980f1155a00d40f280dc81e30e0456d86110c4e0e6c1d08e3519de4bc206ec12b0b4e04ba066caad13de2b6c30886370c062e1c0c840c9824a29da05bc533003e0e9441493450026368c2cf80d707f902d61828239119902ce1828940812f358c22040839a0a00d2008c0830022247c04b8927019224b42bd8585125203c448e4097923e01e44928581125a160c037891c802b0b444958014810724bc05b8921019a025c4938079124a05d4041892d016a184431485330212248a041c083012f03244968453012e02ca066c0b7125e247c066858102da058449440cd816e248449680c9124e01e449281a7123a46543e4877f046902de066891f034e02da066c92f03b624b40d380dc816f101c05b892500f213a449380c9076624b205bc92f02ea247420380cd124e02dc2c0892c816f184467b80b681bb0324493891d035a01e4492853b124502de49884f5124502ce2c281450b0202cc49340b5924a051405a8927002224bc0ba892d0c2218a43df91990aee24a42da9027124502d6008892f034e05d406480dd125a02cc2348c8f04ce4c3c45840b38166247204bc0c9125a02dc4928175034e247431b809709a613b4491892109ea0e1c174927b120e44643ad816502d20fa43c5891901fe27f204bc52b019224b4304820f001a24342d880b5064a15241c0809682eb069c48e81ad125a160449381bd0cbe05d40edc4ed0fb506f622981a7123a06b4496857b1252160448f816109d20eca0d6c0c90966249c03c8924834f161449680c9169d05d649280cd923e137c2a28637019a05b649380c90af624b20b0c927019224b42c2891d1242138c37440c98c4e0322078c5af0d321e2430287f7124503366c58928819301f449640b78af624a2057c593028901e6066814508a603c403c80c90aee160c0668bb9015e18e405b8639006a079446585ab0c5e1f043e387572662058205bc6490c5902be22980f1006a02bc0b680cd089a117405b85270caa069c0ba8fc70075069e014801906ae07ca0bac6cf007502de057816d0a4e195422980f1006a446c22e8bb900f20ec406480b70b0603340d3817503de4b44466417589a600d42ab8ca7191a05d451889571385069e057816d0a4e134c5dc845301e200d42ab8079019215dc05b85830c72069c40083b1152e12b41e683d1164230241658eac834f180c2e886110c26306410386db171105864c48aab1552296c0e38ab104062a5c1e7822481e303342c0857701920584229865901e106262da8b690fce31f20b0cbb9206904b630b81158b6a076a03cc0790b0615dc69380c90b0202dc057845302da0334305845d089a07346268555006200bc00f846f015604b40b08189104a056c81e81370932076430081c105a6045415b4189904a058a0b0c5271a4e04b42378ee102c2180416b889b093237047f88017007624dc573820312150586770891305ae048a03cc0af08a6033403c842d0676058203cc5810aee01e42c180af08a6033434481a7031244fc5ac869d035a25e41938557190d06b68a291432222164c61c84c7037a40da0c4c1a700c205b405b81ad019a1a2403c85770b0202bc229909b213e4284049869d03120a14110821f23f24184836877524a225e484690750cc235ea0ded03d093906b60d68e5880f302bc0b681a70466058403c81ad81c241ea0b0c161086210e48c14161a30210cc8c44079835a114c01a8233037a069c0b680af02c2155c849803d00f2062484f41bd811a024c88d8f3e80f304ec35a8079051e45120c4c16d0312063480b903d1fa101e6030813b0f021ad43458c8700f106b60b68453006a15dc44d906c834f02dc0b68e5882c303242bb8581016e160c057845302da033434481a7006a155c88d81ad037a3ac47598ea91c12058420584ad12a506f684d81610ce2427424e83d3207a2d4477e8fb4835b06b425c89cc835b426c84e84b112b22f2c1f68bbc834f069c0d68eb11d663ad45ac84af177219920d6d09b16b201d434e41a792b6253c4aa80c712160e0c758913f044245d42ab90d882c3251c4a683ed128503260b680af0ab9031e4b08964816f25fc0578a430bde15dc2c181cd0bf6126a057c0c70a0a02bc0b0851f019a114c27880b70b020324057860b1cf61652057c453019a03242bb85051c62160405b845d015e069c0d681e50aae38940ff84590b0207041698dd2835b02dc0648453019a49a42bb858108b2069c01a81cd05a63a7c8af916322ce06f41e884091569069e22e8453015e05b495886f90d4a290c7b18151009a048e81e8bb681931174281850708a6182c28f81a6818f))))) (q (q (q (ReplayFast.packedGroup 6 0x36c45382cf00a205020a1c471005e006c1388d1080a3066400881610036021c40c814300a205e44644161821a04e4060808906bd010e2ff81011ac6010c95341418216187c45382cf01be4f747858873027e004206fc4691a2212841eb849e81b7042c45382cf12f233fc10a889b042e007401680310186034c06b808701b604e40b0888927ba0dac0084003914e0b3c001892b12f233fc10a89951136085c00e802d03761dcc06180d3010e04e406d8161038a004422789e113c60c7c4fc40db8152003413940038c3e229c16786090006081415786a101b6037c0c592a7094204040a0418b80aa229c167861f040a11c40c58353060e02a40608139035d062e45382cf031604342dd83588317229c167861f040a1a84304849d00222024072818a81bf229c167861f040a0abc11640db914e0b3c30f8205055e1a84304822d01be072c117849d093617fc06d422f914e187c167820504660a0c653822e8507187c2aa8557114e0b3c4e88609001a0d5c3bb81f104ee0d6452387b1052a068c5e183408467229c16788e5045f2ce40d741cb8c3e229c167860903161b620d7c8090021062e1a9852081b7182430f88a7059e0814350814108e204342dd8359060e036a0a0ca2f254d037e102822d0d42030406f813908e2040451740df845e0042001c61f114e0b3c065828f0005032e0e5811f07924b2c2348a268007187c00188a70196037c0178c4c81bf229c167810d0b764da2065c2cf0d4218240658139021a16ec06a83c91f8e3162065cca70459010e5d8813880071a840658d110282019445382cf0c120a444048351089e08b41198283043e388c708818b0006015478c8a3f0d6613ac32f40039a4e388470e800301be010c20581af04a213142198e268523229c1678010851731342c0819a8197187c45382cf0c1246f41b680cb01aa111414586a1052204e424f8469009208b2148c471093e040424a88dc851706ec02d86a88283187c45382cf05160abc00882051c2e3e5c0a08f6b1e9e064c36c80ed0fb10816102811e85170a2c147c089010e03149ec428b8022313401781cb1c2e3e5c0a08f6b021a3d3a138c4870aa6105a103c2071031013e13d804f156509be886914b0436087c870869f1d7509a64728d7e84cf195424241f783ee4e02121c75f138a0f4c1e89102846b08d48c3917d079e3aea11ac23522f20f447574235879a0f4c75a42338466230c7494233901a21ba117d2b101da2022103c22d112a081c09f8856845b21d448a8221043e3dfa028c0511c86086c7204207912a230a102c4691879003e690800e8403086c73441ff990e2bda0fbc02d004e0e8c4df41e7812a0e8c40341e189da13ec00283a1143106f6373848c835b13a43ed41a789aa13d43344191896a1bca088c111131505d61c284ca82db2eec008416980b6072c08d837b20a1041608282f482c3226c4e340fb81da03ea095c60503ed041e04c8ba281ff11bc1bb40f19266041a077c3cb121d002e320800b2601036e2c081f481930acc2a040ad81ba00540338ad9019204ec4c78a6100fa0b5c569857715aa080c05640c980ce2b64095806715b203242c180fe81932494064898f00ce2b6456a801500fa2b4c06e820103de07c45308203015a036c54e886d0aae03bc9b489cf02aa056423686d71c6a1d7a077c01500ce2b6410080dd15aa263c1839133061629840338ad9002a037411580ef065a090456d81450b6a1f52077ca7713fe08bc3a140c980ce2b6406e80c9023a03fa064c0dd002a0c1c49287ab01922b4c30580671c6a2b6456a8613131e21b453080db040618a43df86ff01de4da44e781a50916440456d831f14a229da077c30706161d0c53b832b14a10326033807d15b1019e00a81610af6161406e8015060e04ec06d80670191036e44d89790cfd032606e80150af6161454e898f00ea2b545308203015a03249b4813b0c120c1c3728e7d0cae197c27681e681930d444ca8e50815b34d44ca8016802b005456a857715a601f407840158ab62a2c00a8adb015a2b6495987cb0e52032493a8a768193037401d8c7701fd02b60568abb1516005456d8a61062e161454e80dd0c2e156c433886b0b022b4c4c7852b070e0624101814501b629dc06489ff0b961a0c14d82a1058a3e1c0b485bd0575036e2bf824103ca066c72f889b0a9a1dc43c791030dc609c488240ad94c22a2c2c28a9d002a2b6c31b80dd0b022b4c4c78189028a190400687db04ce134c6c58aac814b0c140524015815a18fc00a80dd001a21b430e8fb7001a19bc5c782be802b02b430e80dd155a005433785850b020c2c54e8ad30a5637dc3c2931f1a422b1c5b7850904560c6c53b4015815a03bc53081450a5e2ab4056861d0ab62a2c43683cb02da2b4c6fb87850eca1bfc3c88205131e0824101932b0b6e005453b92211ffa04ec7ff830b0a1a2b1c16180db20322b920b6c581015b2b642ad803b03ba02b20b2c5ab10c104be31f885c8193032454540dd819a2b642c08ad3025e2b540b28a8b01ba29820b2c12f019a2b642c28581131e2a745698ad513de05b40b288fa82db04bc4c78ad5040629820b2c07502c321f4492412f819a03c62bd8ad881df161454e40dd93de263c14e854513de263c6498647136d033607f80cd10da0374077934517a61374478803481df) (ReplayFast.packedGroup 6 0x1f45e440c79a36195a05bc2d31a2200dc23480a3113a02dc063887b006e34449c08171176d031e06a80c7026e06640c982d9176d031e24e8a45093d02de029889d0eaa00dc5ae40a38b860254029803708d2227405182d91a2203e40fb84c100ae1d54019836d04d6161a051c89d100e00dc0518b711a21028e40381b5014602dc062c719153d02de59d80e70d45028e0da88072702328406081390285021e62c83c880a71834029808701e6025e3068053010e025c02f8037001a348446783fd192a028c05b8586814718340298087012e014c00680a30916233c18c8d2107fa33f40fc8d3c814700640c5408780a600343068b450a12014a02fc053001a233c690805f04822dba02fc0530c1a000c07940538c460034234860d00a6017c127863f0b0212dc139405f8c4619bc0298581010e017c6884087801a00dc31f87ab141e2bb4423405f88d218fc029862323960a34250805f160e021c2c08c9c810f003413c8273063a28ac1bc896e80bf000c514405388d2188c31f800d00a600ec3d5805f0c1a0b5c043405f825e028a029c88500a6040402f81170c460034234813f018a036424f850f018e143206cc623001a04dc09a8033018e143406c83c30935031e1998239018d031602981170202017c09f80f50746031419d80ff001a3cd207fc05f027e04d40198623001a1ecc1cb816104ee0bfc24b8fee81eb014c08b810100be04fc1d186230c7e00dc234860d094203fc1b682b50f620eac0c080f481ff11a402986230202017c08b863f0c1a12144018c5301fe0bcc337413f801a007c7c8831c825f188c0069173065a47f47ff850d03523f2208bc0530202017c08b8095003e015c18e411780a6040404a805f07461f7202fc623006e11a400e803123a60acc02f84168203014c311863f001a11a43068597022e040404a83a3025e170c688412f812a0e8c0f386230c7e18345a9805715461c3c82041178c4611a4306824e8203003413b40a38c4611a4306824f23ea028c62940f993d63442051c63f001a1eac40380950c4611a43068747119a09cc05191e10a8203e409a811702b503e63068033056e1ecc935405385ae014a063c7ad07520bf2029c63f001a014c3d5862308d21834043c9bd049e1d1c6e240539772188c01b846905b206d40298199020204bc04380f90ed6281406341018036021e50a852880a72ee40da82d92022021c02980b5010e00645dc81b505b2188c5018fff0fc2028c5db40b585e229fa043c60d08d22ee43118037001a021c2768cec810f06d416c876b018e421c5ac80871f7a1a7201bc57d006d02a60f288d6806f00dc0e580a90362003469982d708cd02969ae827a806f00340d88d33039602a416c816d073e0e441ce8631001a18344598037036a029401d8ae0814b029428480f2814b040415a80a5018602d2080c9fb168d00de31881cb00fa05b41ce800d116602a416c9053073e0e440d884690c1a06d484481df09063dc40d780370c4603cc503824f018e09cc09f91e106e63f3c0808032835f06d467d800d056a08143118509035e41ba102c2d9067e3f3c09f8955127e24dc4b385af15d5077e00681b10c1a195a01bc339006d072e05480031b2905b62c18d1102da02a43e740c785b206d401d80c7210d05b600686311a2202a413d88070926130c0608c5b02da365c00182d702d902a61f18583188a11a4762800d047e02a20c5c02907de062a0e2c033056a4eba0d8c631001a11a432085ed0bea17e43268487188a473c00392590362124c13d41b18c82287a0d7c543173a077a0c5c1f904f1014e02c8053108d05e600d802d0729058629a837e82bf084c6dc8a1282873fc40084141828a16b44f3411193be2bd4547410d8a560272072ccbd197e195a065cf171c1e087c794405181960812001c0030b0a229c30f82cf00a208142bd80ca80a3043430f88a7059e004402881110282035a028c10d15da229c4c380e50c3e0b3c00886a10282014406b898b095e1fbc07681ca81af11a495380d7094105062bd91be821b229c4c382cf002234444c58111095e3ee41c3810b8b022642072c8a7059e4ac2001c57b0005036e41683ac81532acc13d405183323b0c24e404392f233fc4ca8772805f25e467f89951045000e2c288a7059e000c08580db005e0a4c02180511a221cf40d880e504060a2c12140518aae017438681f4808700bc08580550086155c0cd88d88087229c01782cf0526036c0858d110e7a039410186e501ce01548a880a9084e418a017c02f0216187c45382cf00a2010c6858d110852030409c80d78202050a021c05101b6229c167802f00861cf406b80e582be245a06bc8a7059e2c0c10186e506be0034072810d269e006c03580aa80a3229c167802f1606036c08580508087229c167802f1606036c085804300a3081c008404386be3c6400d810c805f2b5c06d810b114e0b3c028802f0022081c044808724ee030c00e8247114e0b3c02880db1f8e0bdc157810b13b900be02880db0c3e229c1678609008600bc08685bb1f8d00be30488a7059e187c06d805100860c0c0cc810b005a006c017808715e20d444ee40438216010c0a0802d003600bc2388143048e093404393dd0362035c320881907921804125853307a20f3477688dd0fad05060cc810d0272030404489dc80a3)) (q (ReplayFast.packedGroup 6 0x39347e5902d000240ea01fc0cb1f863ae48a4910b007e06d208ac11511c2263427a8d030ef246646098992822b045427a812d14361984137412d8966129c60f41158a321df43bc87c3233246545738c130289023e30583070cae05842c1813300f2023c1208cfd24ae246a047c161052a04cc185860b060e195c0bf855502f61ddc2bb89790b0208ac03c8583015a227c9508a2b065620e48e684ef0ea61804307818301da371416b831d011e0ec408a89871332265c4c684b31079045608a862b0f821f1c3df879d0f2e4664096814503962da49888aca83972b4457483eb156d04b652c84b314d614ec58f8b35025a2cda08acae703962d245a681151649072e10181c920e5060e351808f063a0b5c449417f82f601e4183860b15ae15642fd85f50cae276c190848909dd05ee2ab828882d3012c56b4161860e19fc13b911b060e09dc305811d13b5057e4c38a591c6a072c50d4133913e122c02980790c1647d422b84ee824719048e68a1c81e305144f985ad01e2051431c8a01116903c603c84e101b9035e31d88a28177143c0bd93ac81632c6c52b40478046006c01d8581110a011c0588397038502c631184690aee160c02385811a42006c1e480b1187a1c3c50991d309062cf498b40b18b0634842bb83c90266006c234862305a6344406f849b1bae0a7c091404788d2188c31f860b23c2329c0af81fb1a21006e23480470036154c1ce85770b022c3c04183db07420e9405880230c7e182c05d86230c8a03c46859365115a037c24581a91b8205444ee8fa3200e1fbc1e889868177006c1ce8577008e0f6c31180d6808f006c1ce83a10c7e182c023862302d1011e011801b074216042a9839d0aee2c3c041860b090639ec1cb8481115a05fc1d280b1239e2b7c57383db0c7e1c3c8dd804703c617cc337834d07b2005c05d89cb1901057e02c8204811f11ac1da401b80462b7c7d3801b065a0bb200dc01b059a160403c8adf0aee057c011860b0c46122c634846908ae160c0c18709104e07040b082050ab200d404742058c7e4742047c5370aaa0c7416b8aa51756272c45c401b859a160456f80231f4e006c2f7866d0306122c22b88270aaa00d4047401b803a006c0fcc2b705fd008e67e802307de4d143118c7126e60a5415f41e789662aea0efc4b301b9072e553831f14dd005600a87cc836b005435a4001802a00020d8c0151ad506be00a8734831701e42c341799b8a1784228874682eb05d440f41178706268204dc0030136196408b85450af62a244f681f50cea095c4c6878f053a1b8c0bc822880c7018c9ca400f8c3a18fc304800e82f301c4861806312b9050e13f8e5a8137050c229861d013605e433781a31ff9060684789d28137151404a809b0fe223a445988ef0caa13845ad842a82f3050c0b7c8390c7e18249108295001a276c13b41439772050a027c04b009d021e690863f275a280c0438bb48287014c0a1416d9772050e31f800d100904e60018d86822f2b4408b8139017e161456741398b061a9c5f041179536160c080c07d159103fe0fa85ce81f318c455c40f584aa097485a40e991a220d412c90ba819b02943f64093a3fa05ba048cab5013e27da047c145156a2b3c53f88f713ed02363a8859a802b00543e0808d244e210a00ac0150d8a023404780790125023e0468cc90199005604886c5011e0d0c0748cc9002903a60478343011a189c05b408f811e03d4046408f811e03a404640f580fa023c44c86150c560232074c577219e21da047c84f011e0234049c07d10e102463b380e8811f02443e087670c1639ec2698079015a023c0498863099e13d42789173110d00960118024812302443e040e9811e024c07c40918e16023c048884301d22122046c10101ea20dc44185811036023408b8877251221c207ac0f509b6218a07ac88301ea187404780930cda13c407f876f099e218a07fc6cd198503e64318cb110bd03d644388830286019c03c886301ea220c47a8609011e024c07c80ff001a083c27488df19621dbc366813881ff136c049808d0c0a16bc20940f9801a220c07f806b10b103d647a808f0126024407a87a50f461c4c3b6817900f203e426d85c71e4a16ac22988d281f3220c30480f9011e024c04888b711d6347479288a509a6337a07ac88302da03d40bcc08f012623b426d8cb1099e238c2788ac081eb024c04880f482db220c04980910ede1db4389807901ea220c30480ff01f2023c04888bd11da23fc68e84db0c0a22ac3e983050b5e468c46a4143910e023c0498cc90d861d946788862827f18145b24139999221c4097c0790159045e2bd8882820303e442740ff858231ea07cc003110503d62ce857b10ed03ce6908c7114222dbc284821081b318344a48db2818f0cc444b40b780f2114c051c0b701461694063803701e6111a063c0370146389443d40a385a602dc0518053006e345c06390a51c4a03d454f87fb01b201f42d78b1881eb00dc8528e250136003421d845f01d62cec052827b06ea349c02c8179006503ce1b69050818f421c0518ef9016e014c01b800d018e421427e86a3253203ac13d90811caa01644b19083081627a403e8bc907a64222063d08701463be405b8037001a031c68d8868818f0ec40638e4b029203ac52440c787621834063848321062cec20580d9953e) (q (ReplayFast.packedGroup 6 0x7b203bc4370f8901860248ddd198e26946d6405b80b6008402485e30bd202ec2be8b5f005222bc368405b8042116401e80490bc617a402d40598c16182403d404987ba0082020c2d31b4d0086010806b00920f4c305860d0082114c1d3803d0a46347a024c03d0082148c62e4041a7760086641803d0c1618340208445009236746e883a7269a0db437b8497080e32b449e8e5f19ce332c010813d1a9101266ce8041007a194430586530c1a012420382e508a6125c0308d27083a156c2b98cad1ada087c5168d4903ea24e412880590546202409d808c80c300f40208049092e339c6f9828508ae101c070860b0c1237941b18587086600f4222855b0ae6379c6b68593191636143d78dc2809300f407d8d28808301ac305860d00920e9c02040498c16183432882e5007a178c2f484530092016e9bf84a0809300f421f85e3023a38da01ec5e30bd200f424d4041836e0f4c1e88dca807b031402493c500d6016c07786510c16183401e851308a6149c1d3804107a6178c2f4849f014202bc662404181c201842f185e91be60a1421c849f029e30ec6e1818f0cc213fc0d7403d818a03bc9e2804100b610f401e860b0c120f1201ec06b0bc6182430685e90792127c2b9803d07a62524050814b198900f63048dd11ada00f416b82d302760d0c03b4041818a4f14328860b0c1a0e9c21291bf06da101c172893d1cbe008465b93bb195a010413e867b1a5103169e2806b0c1618346ce80c5074e114c9dd40218ae60082024cdef1b424f1403580ef0c1618341e983d11baa377c1d38425087a01249b1840708a632bc6a58021024102be306814b023d016e9e2806b015e03bc328860b0c1218346d9852707a60f4406c8dab1b5a016c0b140af81de04540728d8d0c1618346d9811100d60f4c1e88dab1b5a0e9c21e8049080e114c05793631a762eac090c191107504460c980ed08b206e40a393ce81cb04440728459112203b43298355033e06ca088c60b0c12183403580e501b2114c1d381211b650396328865302224f54072413d84ba04f2090c3d31b5503be2f185e9093e05046418c6b0ca6182430680a118aa03dc0908d7f18a209ec630825d122203bc22c806a828331bc0a593cc8257357c10f8d8e822b178c2f4849e8223052c0a38890804304440108c61043e34c2010c221004104466358d37043a354a062cc6b07a6364a057cdab084a329203dcb0b00fa27ea02dc05b189101ae0358141154101b618884f50c9601b40d081a70e260fa42e982e3192a02ba035c07b00d6051203dc07b130e1e4c0b08b6914b101ee0628581153e1814035815f00f60442035c16100d60454541406b80d602b454d84f51fa62962035c0c502e6160454f864102be01ec006806b1a662a5c0958a9882e703142c0815f00f62a7c4c3810d13cd058606286a7154d05062bd80c4822b000c062caa5018a01f454f40c580f220ac08a8aa5018a01ec52c8615028222d208ac719011e2a7a062c1150189057e43f882a822b045404789e6822b2a94011811514b2185403c85330c5602b454c8aa702122a6a08ac25100462964299811500f215dc4c38a83154e20ac5508e4f275622048688a6e822b020c0f28a590aee261c08a8aa082233b1c3d340bf81d2006c01180bf1772188c33684f10222184c03e80ad265a2af205fc0bf004603a205fc01b00fa2ee42be80bf026602b45318abd151a18547d285cd265905361598a3c826712b40f3412f8c060b82074c01b0075008e0478022818f2344074884b1e41006e00d8001018d006e5e9801b0c460b3429e40f1828a03c410489e0824716b40a2401b818e01e4063803517a623c49a2801b0aee39143cf917b13ad006e00d80c7818e2f4c1668b0081b7397c06d40c79752048c46d832d059a396c5c886210b9e0bbc0b392a1060e24d406341239752236c19682cd0c4214f208ec66f08ae1da208ad2712692433a065c18d0361023e091806f98ee023c2c1800100f201bc9a28c71047649cc19b406f8b0201bc0008a9314fe2bbc5ab8a6880df00040978577011e160c03792b30f961ca43e4877f01962a0c54a84b30a762a22065c0cb24ea2a9a065c4b30a3a49d455b406f94e201bc537408f8b02000408e857711360b4c00b80cb026600042bb808f151e2994565834914f5023e08e80010aee226c2c082d3002e023c058c0b11309023e0008583023a07c40f78133022a160403c86130c561f04056814d0f961ca43e4877f0aae0fbc2bb889b05a6005c032815f011e086427681bc811f073c05687670eae1b143018c1d0f4e295452e808f14bd057e1018d611305053625484b30c362a1c4c38b0d12be2d8a08ac11d000215dc44d858105a60452099cc77024704742bb889b0b0200041698017019700ec0654015831a005208ec123023a182c00689db108d048e2c0800105a601e42bb8583163a048c096c04b108d048e2c180350b0215dc09183d9132d048e2bb8777042a160400082d3006a045600b80cb95ce02ae4cb820314d1023e0a681c6807f007405580a4800305fc000811d024500060bf897f02c209b40f8817b0eee15dc4bc81330b0201e42c180ad060e227c305865709a6023c69a9369139e0b5c9a791b9034a055448d813b08da33f42778449012605cc0af8c9b022a2e4c568899925ca09bc219803f098e) (ReplayFast.packedGroup 6 0x1f401e86270b9e112c22d911b0d9e02cc9b48d350da2069416b41418b1a211209ec07d11150016002858300fa2642099c583000904c6277808882570c1442d41298c760052090c1950b91047e27a801480c715f403f40499772019c00184a7150e160455e857b1772047c60e81f5079621e42d8829d11521b740318048823f324c25382dc823b014c00688b302de05b208bc6230e822f4c0704115890224f2088d0c51cd204441574113a3760abc862811182b2417a087c10f1cd104264fc899914d62a544088ae8820f268408b8b3082030404083810904a6043e86a83d121ad042688f83d113a9041e08083d3079e275412990da8203040407e82531d120f3474241019cd2094c74140f983fe03e40808e6904ba381a080c0fd04ba38341e68e0881fb39ac1e68e6e81f303e41e983cf174e436a07ccf3d07a2435412e8f3a81eb07fc0148099012a4b0c08380f1102e3c6c1e883d301ea3cea078c2431032092c378871b079a0802004c0091039021e004808681df002425240e580123162070c00902d5037600491f481b300248d140d78012083a062c0092761030e0048af88183002426440bf80124af205dc00919bd02be00491f28143002473d409380124782044c0090cad020e00e801f0a8500d618381a9034a1b3c049400580fe15dc03f8035011e001405f806b00f204cc30192150c521f043e38797015a0514041823d232e03c2041c23d12d100d603f808f010601fc2bb8035002628d400280bf002a079403580790266280431487c726621f0c504860301ba035c044899915d227e45358203044a088c1e7826107f63c42044c07f000a00540358079026615dc50086290a66042403f8005002a01ac03c81330a762aea041c07f0aee001400a806b00f204cc50086290f821d5c0e38abb0a7602fc562403580d601fc03c8005026615dc05f8a010c521f043ab8381002a071c562807f000a01ac03c81330aee280431487c90efe0e043e08757002a071c6918aba800b01fc04480050a66020c01a924d01374b8467e403580fe001429980830aae1afa002c07f011200d404d83a1000a498c0c0409b80fe022403c806b03be01fc04480470aee485404d403580fe0224023857700f2030c0608457038203b401a8ca70aae333c3aa8e5302e200ec2f885f30e9a099c1ac409b9c62175c6b24089811e01fe03e803d807a00e4531403d80d6002403e8a6300fe006c571899126061f04385808902ce27c42758e7b14f204a401e81448113006c03e8ae326061f043ab87c3002a0224229808d8c062abc44587f68113005403e845306fa2abc6da8abc80ff006c57180ad096601de29d801480c3075c53c403da75600f456e405b896a01aa01ed3030f821c2c0c3939a802b005403c8ac9002a018401e80770c0a2b3c04d8a5f15a20c5c22985d7118100f602d803d0b622b2201ec03d13d9016e01e858100ee005452085b100b500f60048077002a022401e8c330b5216bc61c807f181502262c08009002a2b242d485af028a2aac03fc641001a468a03dc38700d501de03b807b0b9e07942eb8aab0b5e140203dc453002901de00a80791591016e03c8c32807b01e400ac03d00b6005409d8d94802b016c03b805b0b022b2404d8ad10c6e44d400a8ab90af62b2c6c581db1555005602d85811592026c52f8ad1015a018400a898c80ef16140354061807a2a2202dc03d151202b402d8ace804b023c01281e10742001408c839280b700f401d91351522040452f808f004627b45688aeb209616cc25984a9155603e4035404180122caa01ec00900062b3c03e8ac9000227b452f805b157201e4056801b15a218dc30a80610b061af42d681450a6612a431487c7266201ac89a898d0aee2b2c50493ab040629d41818e7b007a01dc00981e503e61b84112805504c201047874077883e167a030c079015a2ae42549135000227b400d8ad100c22aaa02dc079226a02b400089ed00362b4402d8aab00c212cc2c1806a80c316cc724405b80362b44868857714ea2b2c9d5898c80b316c47b4404983d64baa00ac4a70c3213941c383171fa6376439187250f0e1d5c381847f08f6043c08985db0bbe11942a682c726f207a400a404189664c0c3df86ff0f8e1e5c30883cf20ee15ac2b486611d7900f60168245056642dc0a6403980fa2a3401d8039017e00f427680090c461fc46768c71057e0ccc59e403d807202fc02980fe80734ef4010c07d15c5002601083e7001200844fa803d196e194c010804b007a09ec020860b0c12342407e93ba801301ac0208021001236b41e691bb1b55002601080eb009201ac01c843d1b5625fc6c68d3b004204c400b821b037e04ec30585e70bc6194c304860d0bd24f6c9e78cdd093e054c00488911b4e068c2ec85a104e635dc01d8253149e0e1c51b40498042392c9e74041804203ac1f38021011236cc0ac8d28807b11d401040398042182c30693b68043008422c803d00720084304843f08b6010416983c7118901066378d8d0bc601242f48021094200e402d83cb00c236dc03b801680730164304804100b2363c02d8d5f050231cc070812b00420f2c305860d06860aa437d93271f5e318c03f80391a7e04ec1348cc080b331c42f5807b0ca60bec02485e30c1217a402c835906aa0b5c0a784a080f700f402485e30bd2)))) (q (q (ReplayFast.packedGroup 6 0x12440c402392e225ec4ba88bf12ed007e003801f132a31c200fc01f000e060c0a080ab002e1374169401f8266007c011808f008e160c0358145177202b40668411002900d6003802183060b4c02e401f800e060c00290530b5e007c0c08001007e008407480ff024618f43804021800201f40108ed70071007e00285af000e060c2958bb9015a03fc26f8a52800f236c00f8577000e0cb401a857b000a060408b8145002a14b435d87850f3604cc0bf8164806b001c2bd8000800f15dc00f88db006a15ec00d820b003e15dc01a857b007e396c5dc857d16ba039c0038004807f2ee40a34035806a15ec0a0403ba16a3c1c12a90be806b15f401a801f11b6396c5dc803b102a158201dc57b0302007c0fa88db1cb603ec733806b0c4218fc0308bab00ea15bc2b98011018a1d3c1b8811502b900d62bd82d2803f007c46d8143177218fc22484570af615dc2ec800523f6051431c85a90a5a00d43d58277183a060459740358af615dc00281430892236c22b85d923f605142968639177200d441c813d10aa02cc1068015011a135404e40358af6050c22488db08ae176400f857d065e0b4c01a8177018e09d403b40358af6236c19782d3052e050c22484570bb215dc00f800d03ea031c5d58062803f236c0a180950af6038c41c841d065e0a5c14a8c9505a6051442680608037007c01a801b031a00d4000808f0145007e00f91fb03060004169899500b900d6182801f04e600ec00d830b0002079401f80f3028a023c0b98639000200d201fc03b003e006c01f808f0132001404b85af0265026631b807e812f00147cf91fb030614ac0f28c1d11ae192c0b68cd10bfa2bea01fc01b0002079401d830b028a023c0a98173006b00147cf8c1d006a153c01f403b88a200ec02ac08f000900ee0358015003e006c02a814523f6060c295803b019a15fc0f2854d0f1a1d7494280ac80ab006c185858900a900fe01f8aba80bb02ac00b401f8482051431c801b0616000400f806b00ba023c002905302e614b40a38035070a0c9202ec01b003e01ac120830b00ab00540a68001028a18e4047818d000a414c2d487b70eb202b48298005250a00fe7b48a86806b30d4097401f88a215f40c18241011e414c0028295013208ac00d8147003e0cd4368401f828a16a40c386ec8037007c00d8305017601e4139803511ca464201ac3050191007e00d830501762e3c364401b860a01e400286431a660104418824108b2033c0a2816b0531001e42381e5046100060038453000e002c02a8001019e0e9c00d93691a6a1e0c29280af04be1ce200dc007060e227c226845d119a0a542f088c7003600fc51c401b860e001c22e88cd089a00d4005805500360b5c0c5815b192a06ac9704007800e0154005830700020e9c00d80cf0e7204c2003c05500360c1c000801f000e2b5c0cd805d08360ebc02a801b0002001c56b81e500163074118800480bb035c7f5400788920c1c20e842701ba02241608007002a23143de401f80160154183800101b6007c576870c80770e1c066401b860e000400d8168806b34d42f08dc480170c1c0058d3300aa145c952804b06d20d4431a400b860e227c000800b01ce03b456b80a50e1a37140cd805d063a0b5a005c00100aa0c1c0058097006a43445ae86a31cfe161a01ac0150d36495c462845f0f560b04952927f00961ef2005cd3526d20c1c16b815500161eac2fb8696801734d49b4805505ae05540d48035060e00043c1800b26fa02242c3803b15ae10a424485f10bf61b5c2ba403b800200ec40a8c95254100d669a936900aa227c00080a121a20b5c2c381a9006a16445ae859880ab063c0a280550476065406a93690326065c7b640d583222b5c0c7814508b6015411d819501aa0c1c06b889f02f22e0409083e70642056c16b41918322227c5804195913e1b420c8c037031e051402a824102ce11440f28001000a15f40c1852b060e035c269813302f616bc46b405588b6063c0a2830701ae227c000827704e6233402a842111ca1ff20c7c45108b6063c44f848a831f0c1c22d88cd045611640a3857d0002001412d81830b12061a0c6c08f028a00142768c45029a2d6a002c00515c102ae00280aa8123001404840b5800a02d20c3c0050391060e0028ae683030014684417f800a4b3a0bdc005046d05ce0028b9a82db001438b416b800a2e32067c005019d059e002828682c700143654161800a2c2a0afc0052731054e0028c42829b00147dd4147800a33ea0a0c005110904f600288fc8267001455a412f800a2e82091c005152503fe0028a7e81d3001453440cd800a2b0a059c00510650236002883e80ff0014577407d800a26ba03bc00513ed018e002897c80c300144cb4039800a26d2010c0051345006e02580cc800b01f4002813314c62b8c00d8038800b04cc010807700c6001403e8add14c600e49d5806080ef04cc03186270b0e04cc0fa84510b9d018e2bb80628077066c97040218266008407f803b0c6201fa01ec4db002900ee074803b00ee139401e407780fa2af201ec07d067900ee010807d024627c2010c0e90042051401d803d08a64c0c3e0807d082a04f4097403d80764c0c3e1807d0082023400a403b815a4c0c3e0870b00fa180c270803b007a01dc2548037165205045bc403b80fa00f4228803b113e) (q (ReplayFast.packedGroup 6 0x4792029c58500aa3444029861f0af6037c09b8007113a46fc8db902480ab187c09c87db035a11a400385850c3e13b4505814b093e128422292f280a7000c1688a0a80330064030810d00ed002e00580a2809b0c9c0248818806b18dc3e887650ddd006e00d804d026600d403b803d000e01e403f80050c6e04fc37a88bb00c101362298035806a18dc003807e806b006c03b80ad003e11dc391803480970f3c035404987a201aa020c07300d500fe1e9806a807301d4035402b879a01aa011c4a700d5006e00380198046006400d830c804701fc04790530002048c07f8023015a0c4431b801f1ed1008e0118001024601fc07f8311011e414c31b801f007a1f443b2931f016e033400a80b508c60b9c0c284d0804703fc0118145030e060c01e8015003e01fc31b8001011e414c3dc878b02460c4401580ad14e601b2015c001011e001405b80cd0afa341c03540238002048c047905300fe008c056802b01fe0c4431b801f007a1f441e080b51da500ae047800500fe18dc00f8643060a006499f80bb008234cc0c184d30afe05ec29580a8804700540008123011e414c03f8637003e069c18b80e8803f00ac00080770b6604cc003807f0b62001403c80ad023e19242c1858f0a2a001c03f802b000201dc2d880050b6604cc0118079015a1dec3b38cfd002a007c1f490d120160332015c00700fe048c01580770b6216cc002813300f2160c056811f0b1e48f43bf8727006b4d1c030402b804600ac09985af00de0012015c4530246001c03f80ad023e3f4c074401f802a03fc05a801f000201dc2d8800500f202b404080e8803f03fc091801f0ede009e3949274803f007c011c1450b5a16a402a8076803f048c59e801f04564d142d1800507d216c46588cf100ee033405b80ac803f190407f83110c9218dc17387130fd6008c00f922909ea02b403c80d9000a04fc099401f8c92174432d801e80470c443248b3f1b5217440c1857909a1007e266876f0eda1c4c3f48ed08033051431c83050c86001c047807f000a414c2d4852d007a1e9c3dc877b0f420064115825b030e060c00a8165026603640c680ad1a4615f471a4019800e00048298639000a16a401e87b70a5a048c03f801b060a0be415580e90c320c5c3d48015000e01fc18286430342118c0568d330199005e8dd86a5009a3444007857b0df20f9c07580070032114c00b89930b020dbc3a289ad0006001c4c5801f13b226744d989c90c2e0c5c45384e30046199a00fc58106de007a011c9a90da5007e003826309ae2d8200bc0070b02003c2bd91bb0df20f9c4bf86a5003a00642298003042a03ac00f8a87004e187c45389a909421274011802b02ea005a015cc27185606245944027946630940f5829d071242f200fc0070b02003c2bd91bb07ce25fc95886a5003a00642298003042a012c03580270ae20564838802b040600d400f89f28057041c9cb90d6804f001c2c0800f0af61be41f3897f0d4a007400c845300060854015803513e201ac8dd8027040625b414e8a21173e0e0c855402780d6041c01340358c0e2d045258c3f1766304431b8317092100ae8dd800f0af60f9c4bf86a5003a0854035858100e20e1c00b89f303d6044200bc3e7256225fc8dd8017004f05f408940178406005c0ac906a80331be400c401f870e3cf200cc6a5009a0f9c025806b256246ec07588a71352056424e843f0a2206743da400f87ce25fc096400982160182003c009006a1604638830b002a18ec01c801f000e2ee456e860500ce27cc02c8a8e801300d42c2806b003e16040fa800718e200240148019004e00ac05e8f37010a03d42e281db0759002601a861d0cda13c42c08c710616007c01c8bb90012324c51084e1068e1c9c3bf8518801300d430e866d0b0a01ac00f858103ea001c495800918e20ccc19a803f07b6349c22292cb03b2125c0078031020a0bcc2b080ed01ce012402b805320c9015e0328dfb07c239b47348dfd1dd239c473284331911014e1e9905e809342ac73083d3216100fe0048c71066a00d42c08039000e24ac00f81f5159a0b442c2833300d61874336803f03ee05c441c83f701da039c1d387db09063bd201fc561046a043c07e82430ac60f4c86d403598e2001c01c8995006900ee1c2806a80732f4c00440238bf60b2200fc6230012007c011866f066a05bc00d4023801202ec5dc805309dd007e04783051165002600f861d0272007c2c2806b009200fc30e8581000e18fc453892b010e19b4031811d001212840a88023074e2cf42118088804716040fa80390c3a07fc91080c3020225a2004c009003e16042c2861d000e01ac31f866d00c6229c024846f101e008c0ac804b03a21ed2011c01f0b0a1874003808700d600fc2c0863f0cda018c08e80a703fa11bc23081f509e224ac02480150c762ee403e83ad00ae00e401181f50d0230747858dfb07a200ec64984a7137648aa004c01f0b0a18740038087007e160431f866d00c6047449588a71a4201245dc8157051a1284053863f0012017a03ec461091e03c40ff81010045017e0fa806b27a206ac9e983c9094203c407c84610045012601f801f0c3a1604003863f0b0a017c50584691b0e19b40ed80e10092344414684a100c7039496540498c7e07dc07784c1010607e2023c093056d00fe001801e8073) (ReplayFast.packedGroup 6 0x3e009800f003600e2007c0190086003c0038036801f002c295803b008e01ec00780330b6201542a887850f2200049418034801f001c01b801b001e0064021400f807200ec00080351b021e4c3cc8687149a00c4182812b26520512006c999256e00ea002c01900022b7400089930002010c0068001001e00442d785a9028a2ac40ee812b002629ec005800500f600746ec87230f0e1c2c38f854c803b079400bc01308a6005c02d80ac8023181431b8011062e00f461a40118002010a007c001001a264c0218001062e27cc2d8810303d60994391822b0f0e4ed40a2896b0a950036000801914c90006009801b0b6a0514005800d13020004007855b00e2196400e86eb0022087c01f401d8ab6000400781dd00e20132008c071113607d409580450022014488180492209003e2ad85b5001d00062ad85b50002003e05c81448003005c00d85b5028a00040f2800d0cb205f42ad83190afe08540228059003d000600080130ab616d400683451136196400d800f168600740058028803b01a403d800b1659003e00d81f50ab6226c18c812b1ace0114008806900160142000c0130002005c00d855b0daa39bc0078e6b042a33fc015801d1cd2002c060404180f6001200fcea30ac639d2007ce610ac639aa006c013001a16d40a2801b0072185c2ad86590076015c0208033063204ac10a8045003e00c43a1870522021e5c7a68049001e39d2020c01b0ab6094447d899f03d607d40258049001642c486b938504290036009805d0b7a16fc006813b062e017c7ee810304060a7439286df0e06089c90782c300820ac4065405f8016006c31b8991131616c403d845516c226242298c1c80bb16d402e86170012080c18b8145003627c40958a79055a12aa02ec3170b6a185c2a286050a56017402f83470e4626e40a28983025625a202fc203062e017c161852b04060c5c30b80610ad22e2c3cc4061824e0ec424e84f11fa5017e18b8f7280bb177c18b8617245e118400081270e423f4a02cc01f1dba00da01fc059007e3a4c025914080b7008c40c403f805600fc74740599d1a44e4024913c80a7001c4cc405180a201ec02940038006042202bc003016101560018b1080a7000c4fd405180062bca000c61f0001011e0018a86808b000c19c404380062a3a01dc003130900e60018a8c806f000c54a40358006295a019c00313c900c60018a6c805b1c4453140298aae1baa006c00305a20032012c5b10d8d0086000863714ca1604531845508a6296a00fc0031dde4aba002c03d000a006c55e4005803e2aec00080150c7616142bd8abf000a114c554401f803e001c562401f94ba000c543811f1fa5006e2c08000803315ec0004017802e0002001c0030001004e2c28000802300440098ea3007e45b2009c02b00963a9a008d16b1d4201248b4400d914e0002002c5af000900060058000800b00ec5b04001801a0004002400d801a048a002c00700fe18dc00580cd003e3e7c01e87b90f16004400c857d0aee00140c080128033001c0c181870306001c03f86370016033400f8f9f0032001400a80790a6600d40564011800e01fc31b801f00163e7c01e87b90f16033403b80e90c32198c008857d00c215dc0af8005002701ec2a84011800e01fc31b803d03060064002801500f213d4056400d9f3e006a005c053004a002c02986bf0702001c00090d1003e0082005c053001a002c0088005006e004c01e800502520152012c00d000a181402b402180a6059c01e800d00aa0012009c03b0265004600680530016058a006c037001a227468a85770022342c01080150caa023c02980131bae155c1cb8381000e11a40308025261617cc07481830c760184101803d003e02b4099809100fe02046f180ff17323262012c053002a227409a8137029e0544056817101d20b4c03f89dd0102010c07f4021801a005431d808f00a634540098dd7070201dc0998091194636c2008c013006e014c006889d00224c3c16b806100723a7402d80ac80273444006c00d0042155c622400d806e15dc0e68037001a1a1403c849d16ba01e40038754801b003407b8021002604646228397004a0fbc0688032804b0034009813701ee05c40298145004200340098c45072e04640a4802501ee00dc234802d0052474c0e284991bae0054201803102660fb404f8f451c16012479f403180a601da016cc45072e014c0a08908802703dc0cc935b18b6034c0dd811b074a004c12485fd0ab1009600683a100260092006c00d0aee00c2006c02d001a1694029811905ae0c249ad835a806303dc08d8053005a00340c1814b0062282402e4031800e01140c1402d80a600b40a582d6805b014c016808b01ee0e943d9803105fe16941ae833902c24202018c0210bf20c4a016cc45004300dc32a8483006200842ac81c30bfa17bc29b8531005a022c3878050805b2c9c793831c80431954010802d011e1eea010c64d0aaa011c0188b510b4a1954029889b06ba0082018c03700a62194018404788d2189459980bf008d00c624185590caa023c01887bb005b00b415981d503a642da018c4830aee15640c184ed011e001c3dd8031013601160a2852f008900de2c1857d00a6060c01b803d03020014295863102c6001c206807e80af006c0914045828a03a403b807f01fe061c02240558302))) (q (ReplayFast.packedGroup 3 0xc543f285dd0f29000e00580150006004c0038011158a01ec00c8ae90a8a003c5358203002e1e1437f932b15020c1405d802f009e239c73b401780160044003801915d214ac0098ac500f62c1471c854d156e05140f281dd002d00560058003000e00640088ae90a56004c562807b001e29ac00a8e390a9a05140f282210afe049454040158016001c00c801115d2004c5358003158a01ec2a2800f0f0a1bfc9958a81002a04ac1b34003800e004400c8002802b002c26980bb16e900462a28005001e004c00c801118fa1fac3948dd9001d00462a280050016297453286170022008405640118016297401183f90029) (q (ReplayFast.packedGroup 2 0x1c32c8003001a260c00c8993000236a401387ea800b001c001800f1302006c00c8009000a264c0088c7d0a561f8c3c38f791c721534324814503ca15fc00580031316001c31b802512d1004600580130081001e0298003800e000c00d801915b9001e00d800f0ab6000c0038ae30002298c016831718fa) (ReplayFast.packedGroup 1 0x3200140058001000e18dc00980031316008c00480ad08aa114c4c440058006264a000c005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35497 : (runProg 6 (evenMask 217) (s35497,get4 s35497 0) p35497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h109 h116 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35497 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,(R Z7274 u108 108),(R u1 Z5 1)⟩,⟨Z919,(R Z5216 u91 91),Z919,Z919⟩,⟨(R Z1921 u109 109),Z5711,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u121 Z2964 121),Z6719,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4306 u26 26) u90 90),(R (R Z7444 u16 16) u28 28),(R Z188 u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5339 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z6008,Z2171,Z2171⟩,⟨Z3323,(R Z6819 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),Z4704,(R Z7601 u108 108),(R u65 Z427 65)⟩,⟨Z1499,(R Z5433 u91 91),Z1499,Z1499⟩,⟨(R Z2427 u43 43),Z6270,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3574,(R Z6940 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R (R Z5073 u26 26) u84 84) u90 90) u91 91),Z7820,(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1712,(R Z5562 u109 109),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6470,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3763,Z7083,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4142 u84 84),(R Z7309 u88 88),(R u65 Z25 65)⟩,⟨Z982,Z5254,Z982,Z982⟩,⟨Z1959,Z5772,Z1959,Z1959⟩,⟨(R u121 Z3055 121),Z6742,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z270,Z4382,(R (R Z7473 u16 16) u119 119),Z270⟩,⟨Z1199,(R (R Z5358 u26 26) u90 90),Z1199,Z1199⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6060 u88 88),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3384,Z6848,Z3384,Z3384⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4789 u26 26) u90 90),(R Z7663 u108 108),(R Z490 u90 90)⟩,⟨Z1574,(R Z5457 u91 91),Z1574,Z1574⟩,⟨Z2484,(R Z6320 u16 16),Z2484,Z2484⟩,⟨Z3614,(R (R Z6982 u28 28) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5098 u84 84) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z5606,Z1755,Z1755⟩,⟨(R (R Z2767 u118 118) u119 119),(R Z6522 u88 88),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z3806,(R Z7114 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4254 u26 26) u90 90) u91 91),(R Z7356 u28 28),(R u1 Z41 1)⟩,⟨Z1058,(R Z5290 u109 109),Z1058,Z1058⟩,⟨(R u71 Z2016 71),Z5858,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6766,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4468,(R Z7516 u88 88),(R u71 Z320 71)⟩,⟨Z1360,(R (R Z5378 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2299,Z6134,Z2299,Z2299⟩,⟨Z3446,(R Z6886 u16 16),Z3446,Z3446⟩⟩,⟨⟨Z555,Z4837,(R (R Z7714 u88 88) u108 108),Z555⟩,⟨(R Z1605 u91 91),(R Z5494 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2551 121),Z6368,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3656,(R Z7018 u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z817 1),(R Z5136 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1799 107),Z5656,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2848 u56 56),Z6580,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3859,(R Z7159 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4276 u26 26) u90 90),(R Z7404 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1092,(R (R (R Z5320 u26 26) u90 90) u91 91),Z1092,Z1092⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨Z3231,Z6793,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z340 7),Z4570,(R (R Z7563 u108 108) u119 119),(R u7 Z340 7)⟩,⟨Z1464,(R (R Z5406 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6204,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3512,Z6910,Z3512,Z3512⟩⟩,⟨⟨(R Z597 u108 108),(R Z4881 u109 109),(R (R Z7755 u28 28) u108 108),(R Z597 u108 108)⟩,⟨(R u1 Z1663 1),Z5521,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2631,Z6416,Z2631,Z2631⟩,⟨Z3729,Z7059,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5193 u26 26) u90 90) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1854 116),(R Z5685 u109 109),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2948 57),Z6644,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3881,(R Z7217 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4026,(R Z7287 u108 108),(R u1 Z12 1)⟩,⟨Z940,Z5225,Z940,Z940⟩,⟨Z1930,Z5716,Z1930,Z1930⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6724,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4320 u91 91),(R (R (R Z7449 u16 16) u28 28) u108 108),(R Z192 u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2186 u108 108),(R Z6028 u119 119),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3341,(R Z6825 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z436,(R Z4754 u84 84),(R Z7619 u108 108),Z436⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5439 u91 91),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2435,(R Z6294 u16 16),Z2435,Z2435⟩,⟨Z3589,Z6953,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5077 u26 26) u84 84) u90 90),(R Z7831 u119 119),(R u7 Z720 7)⟩,⟨Z1729,Z5580,Z1729,Z1729⟩,⟨Z2719,Z6484,Z2719,Z2719⟩,⟨Z3778,(R Z7091 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4170 u84 84),(R Z7322 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5264,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1968,Z5777,Z1968,Z1968⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6749 u16 16),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z4396,(R Z7491 u28 28),(R Z294 u78 78)⟩,⟨(R Z1207 u56 56),(R (R Z5363 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2254,Z6076,Z2254,Z2254⟩,⟨Z3390,Z6856,Z3390,Z3390⟩⟩,⟨⟨Z499,(R (R Z4794 u26 26) u90 90),(R (R Z7688 u28 28) u88 88),Z499⟩,⟨Z1581,(R Z5467 u91 91),Z1581,Z1581⟩,⟨Z2507,(R (R Z6334 u16 16) u108 108),Z2507,Z2507⟩,⟨Z3619,(R Z6989 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z801,(R Z5108 u84 84),Z801,Z801⟩,⟨Z1760,Z5613,Z1760,Z1760⟩,⟨(R u62 Z2777 62),(R Z6536 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3823,(R (R Z7124 u88 88) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4259 u26 26) u90 90),(R Z7366 u108 108),(R u1 Z45 1)⟩,⟨Z1072,Z5296,Z1072,Z1072⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5910 u88 88),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u62 Z3191 62),Z6772,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4486,(R Z7525 u28 28),(R u71 Z325 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5391 u26 26) u90 90) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z6144,Z2313,Z2313⟩,⟨Z3455,(R Z6890 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z574,Z4842,(R (R Z7727 u88 88) u108 108),Z574⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5504 u91 91),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2581 u52 52),(R Z6386 u108 108),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3665,(R Z7031 u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z827 1),(R Z5142 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,⟨(R u57 Z2936 57),(R Z6600 u119 119),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3863,Z7182,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4286 u26 26) u90 90),(R (R Z7413 u16 16) u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5325 u26 26) u90 90) u91 91),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5984,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3235 u64 64),Z6798,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4624 u109 109),(R Z7580 u88 88),(R u71 Z365 71)⟩,⟨(R Z1472 u30 30),(R (R Z5411 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u126 Z2386 126),Z6224,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,Z6918,Z3521,Z3521⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5057 u26 26) u84 84) u90 90),Z7769,(R u14 Z609 14)⟩,⟨(R u1 Z1677 1),Z5526,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2637 u52 52),Z6426,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3737,(R Z7068 u16 16),Z3737,Z3737⟩⟩,⟨⟨Z868,(R (R Z5197 u26 26) u90 90),Z868,Z868⟩,⟨Z1871,Z5689,Z1871,Z1871⟩,⟨(R u121 Z2952 121),Z6664,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3885,(R Z7227 u88 88),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4121 u84 84),(R (R Z7297 u16 16) u28 28),(R u1 Z16 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z5234,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1945 u40 40),Z5738,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z3019 57),Z6731,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4332 u91 91),(R (R Z7457 u16 16) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5348 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2228 107),Z6032,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3355,(R Z6833 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z453 14),Z4774,(R Z7636 u88 88),(R u14 Z453 14)⟩,⟨Z1557,(R Z5447 u91 91),Z1557,Z1557⟩,⟨(R Z2451 u109 109),(R Z6304 u16 16),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3595,Z6964,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,(R Z5590 u109 109),Z1740,Z1740⟩,⟨Z2732,(R Z6500 u88 88),Z2732,Z2732⟩,⟨Z3784,Z7099,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4182 u84 84),(R Z7333 u28 28),(R u65 Z33 65)⟩,⟨Z1046,Z5271,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3106 116),(R Z6754 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z298 u78 78),Z4418,(R Z7497 u108 108),(R Z298 u78 78)⟩,⟨(R u57 Z1251 57),(R (R Z5368 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2258,Z6092,Z2258,Z2258⟩,⟨Z3424,Z6863,Z3424,Z3424⟩⟩,⟨⟨(R Z518 u43 43),(R Z4799 u91 91),(R (R (R Z7696 u28 28) u88 88) u119 119),(R Z518 u43 43)⟩,⟨Z1589,(R Z5472 u91 91),Z1589,Z1589⟩,⟨(R u121 Z2535 121),Z6350,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3637,(R Z6995 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R Z805 u78 78),(R Z5114 u84 84),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨(R u62 Z2790 62),(R Z6548 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3833,Z7139,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4264 u26 26) u90 90),Z7377,(R u65 Z65 65)⟩,⟨Z1076,Z5302,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5954,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u126 Z3205 126),(R Z6780 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4512,Z7533,(R u71 Z329 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z5396 u26 26) u90 90) u109 109),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2320,Z6172,Z2320,Z2320⟩,⟨Z3498,Z6894,Z3498,Z3498⟩⟩,⟨⟨Z580,Z4848,(R Z7735 u28 28),Z580⟩,⟨Z1638,Z5510,Z1638,Z1638⟩,⟨(R Z2586 u52 52),Z6404,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3675,(R Z7042 u88 88),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5168 u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z5667,Z1827,Z1827⟩,⟨(R u57 Z2940 57),(R Z6614 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3873,(R Z7195 u16 16),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4291 u26 26) u90 90),(R (R Z7419 u16 16) u108 108),Z141⟩,⟨Z1119,(R (R Z5329 u26 26) u90 90),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5992 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3260 u128 128),(R Z6805 u119 119),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4644 u109 109),(R Z7588 u28 28),(R u1 Z389 1)⟩,⟨Z1481,(R Z5419 u91 91),Z1481,Z1481⟩,⟨Z2401,Z6240,Z2401,Z2401⟩,⟨Z3528,Z6923,Z3528,Z3528⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5063 u84 84),(R Z7791 u108 108),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1694 65),Z5531,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2647 116),Z6440,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3753,(R (R Z7072 u16 16) u28 28),Z3753,Z3753⟩⟩,⟨⟨Z909,(R (R Z5202 u26 26) u90 90),Z909,Z909⟩,⟨Z1888,Z5694,Z1888,Z1888⟩,⟨(R u121 Z2956 121),(R Z6692 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3922,(R Z7242 u88 88),Z3922,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7301 u16 16),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z5250 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z1951 104),Z5746,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3031 57),(R Z6737 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4347 u91 91),(R Z7465 u16 16),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5353 u26 26) u90 90),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u107 Z2235 107),Z6049,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3373,(R Z6841 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z481,(R (R Z4785 u26 26) u90 90),(R (R Z7648 u28 28) u108 108),Z481⟩,⟨Z1563,(R Z5452 u91 91),Z1563,Z1563⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R Z6310 u16 16) u28 28),(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,⟨Z3609,(R Z6972 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1749,Z5597,Z1749,Z1749⟩,⟨Z2743,(R Z6510 u88 88),Z2743,Z2743⟩,⟨Z3792,(R Z7106 u119 119),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4192 u26 26) u90 90),(R Z7347 u88 88),(R u1 Z37 1)⟩,⟨Z1051,Z5276,Z1051,Z1051⟩,⟨(R u7 Z1997 7),(R Z5833 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6758,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4440 u109 109),(R Z7508 u108 108),(R u7 Z315 7)⟩,⟨Z1352,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1352,Z1352⟩,⟨Z2262,Z6124,Z2262,Z2262⟩,⟨Z3430,(R Z6878 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z540 u91 91),(R Z4812 u91 91),(R Z7705 u88 88),(R Z540 u91 91)⟩,⟨(R Z1601 u91 91),(R (R Z5487 u91 91) u109 109),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 Z2544 121),(R Z6360 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,(R Z7005 u108 108),Z3645,Z3645⟩⟩,⟨⟨Z809,(R Z5128 u84 84),Z809,Z809⟩,⟨Z1788,Z5649,Z1788,Z1788⟩,⟨Z2838,(R (R Z6568 u28 28) u119 119),Z2838,Z2838⟩,⟨Z3840,(R Z7148 u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4271 u26 26) u90 90),(R (R Z7394 u108 108) u119 119),(R u65 Z69 65)⟩,⟨Z1082,(R (R (R Z5315 u26 26) u90 90) u91 91),Z1082,Z1082⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5964,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3211,(R Z6786 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z333 71),(R Z4558 u109 109),Z7546,(R u71 Z333 71)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5401 u26 26) u90 90),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u62 Z2356 62),Z6188,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3505,(R Z6900 u119 119),Z3505,Z3505⟩⟩,⟨⟨Z589,Z4864,(R (R Z7747 u28 28) u119 119),Z589⟩,⟨(R (R Z1656 u88 88) u128 128),Z5516,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R Z2611 u118 118),(R Z6410 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3710,Z7047,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z849 65),(R Z5182 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1845 104),(R Z5680 u109 109),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2944 57),(R Z6628 u119 119),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3877,(R Z7204 u88 88),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4297 u26 26) u90 90),(R (R Z7430 u16 16) u108 108),Z163⟩,⟨(R Z1127 u118 118),(R (R Z5334 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2151,Z6000,Z2151,Z2151⟩,⟨Z3319,Z6811,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),Z4654,(R (R Z7593 u28 28) u108 108),(R u65 Z418 65)⟩,⟨Z1495,(R Z5426 u91 91),Z1495,Z1495⟩,⟨Z2415,(R Z6256 u28 28),Z2415,Z2415⟩,⟨Z3546,(R (R Z6936 u16 16) u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u14 Z657 14),(R Z5068 u84 84),(R Z7802 u119 119),(R u14 Z657 14)⟩,⟨(R u65 Z1701 65),Z5545,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2694 116),(R Z6456 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3758,(R Z7076 u16 16),Z3758,Z3758⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5207 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,Z5701,Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z6713,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z3988 u26 26) u90 90),(R Z7261 u108 108),(R (R Z3988 u26 26) u90 90),(R (R Z3988 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4010,(R Z7279 u108 108),(R u1 Z6 1)⟩,⟨Z926,(R Z5218 u91 91),Z926,Z926⟩,⟨(R Z1922 u109 109),Z5712,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6720 u88 88),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z189,(R (R Z4307 u26 26) u90 90),(R (R Z7445 u16 16) u28 28),Z189⟩,⟨(R u7 Z1137 7),(R (R Z5340 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,(R Z6014 u108 108),Z2180,Z2180⟩,⟨Z3326,Z6821,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),Z4716,Z7605,(R u65 Z428 65)⟩,⟨(R u126 Z1530 126),(R (R Z5435 u91 91) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2432 107),Z6272,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3575,(R (R Z6942 u16 16) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z705,(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z7822 u119 119),Z705⟩,⟨Z1723,(R Z5565 u109 109),Z1723,Z1723⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6472,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3764,(R Z7084 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4146 u84 84),(R Z7310 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5256,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 Z1961 104),Z5773,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6744 u108 108),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z285,(R Z4390 u109 109),(R (R Z7475 u16 16) u108 108),Z285⟩,⟨Z1203,(R (R Z5359 u26 26) u90 90),Z1203,Z1203⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6061 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3385,Z6849,Z3385,Z3385⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R (R Z4791 u26 26) u90 90) u109 109),(R Z7669 u108 108),(R (R Z491 u78 78) u90 90)⟩,⟨Z1577,(R Z5458 u91 91),Z1577,Z1577⟩,⟨(R u104 Z2489 104),(R Z6324 u16 16),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3615,(R Z6985 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5100 u84 84) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R Z5609 u109 109),Z1756,Z1756⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z6524 u88 88),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z3808,(R Z7120 u88 88),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4255 u26 26) u90 90) u91 91),(R (R Z7358 u28 28) u108 108),(R u1 Z42 1)⟩,⟨Z1064,Z5292,Z1064,Z1064⟩,⟨(R u71 Z2018 71),Z5871,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6768 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4474,(R (R Z7518 u88 88) u108 108),(R u71 Z321 71)⟩,⟨(R Z1362 u28 28),(R (R Z5380 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2304,Z6136,Z2304,Z2304⟩,⟨Z3451,Z6887,Z3451,Z3451⟩⟩,⟨⟨Z561,Z4838,(R Z7715 u88 88),Z561⟩,⟨Z1606,(R Z5495 u91 91),Z1606,Z1606⟩,⟨Z2556,Z6370,Z2556,Z2556⟩,⟨Z3658,Z7019,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z819 1),(R Z5138 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u107 Z1802 107),Z5657,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2849 u56 56),(R Z6586 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3860,(R Z7167 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4283 u26 26) u90 90) u109 109),(R Z7405 u16 16),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,(R (R (R Z5321 u26 26) u90 90) u91 91),Z1095,Z1095⟩,⟨(R u57 Z2089 57),Z5976,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3232 u64 64),Z6794,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4575,(R Z7568 u28 28),(R u71 Z361 71)⟩,⟨(R Z1469 u30 30),(R (R Z5407 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2365 62),Z6208,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3515,Z6911,Z3515,Z3515⟩⟩,⟨⟨(R Z598 u108 108),Z4887,(R (R Z7758 u28 28) u119 119),(R Z598 u108 108)⟩,⟨(R u1 Z1666 1),Z5522,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6418,Z2632,Z2632⟩,⟨Z3732,Z7060,Z3732,Z3732⟩⟩,⟨⟨Z859,(R (R Z5194 u26 26) u90 90),Z859,Z859⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5686 u109 109),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u121 Z2949 121),(R Z6652 u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3882,Z7220,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4030,(R (R Z7289 u108 108) u119 119),(R u1 Z13 1)⟩,⟨Z942,(R Z5227 u109 109),Z942,Z942⟩,⟨Z1931,(R Z5730 u109 109),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6725,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z194,(R Z4322 u91 91),(R (R Z7450 u16 16) u28 28),Z194⟩,⟨(R u7 Z1145 7),(R (R Z5345 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z6029,Z2187,Z2187⟩,⟨Z3351,(R (R Z6829 u28 28) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z4766 u84 84),(R Z7627 u108 108),Z440⟩,⟨Z1553,(R Z5441 u91 91),Z1553,Z1553⟩,⟨Z2437,(R Z6296 u16 16),Z2437,Z2437⟩,⟨Z3591,(R Z6955 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z7837 u108 108),(R u7 Z722 7)⟩,⟨Z1734,Z5583,Z1734,Z1734⟩,⟨Z2722,(R Z6492 u119 119),Z2722,Z2722⟩,⟨Z3780,Z7095,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4171 u84 84),Z7326,(R u65 Z30 65)⟩,⟨Z1023,Z5266,Z1023,Z1023⟩,⟨(R Z1975 u118 118),Z5778,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6750,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z4407,Z7493,(R Z295 u78 78)⟩,⟨Z1235,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1235,Z1235⟩,⟨Z2255,Z6080,Z2255,Z2255⟩,⟨Z3417,(R Z6859 u108 108),Z3417,Z3417⟩⟩,⟨⟨Z514,(R (R Z4795 u26 26) u90 90),(R (R Z7690 u28 28) u88 88),Z514⟩,⟨Z1582,(R Z5468 u91 91),Z1582,Z1582⟩,⟨(R u57 Z2509 57),(R (R Z6336 u16 16) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z6992 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z802,(R Z5110 u84 84),Z802,Z802⟩,⟨Z1761,Z5615,Z1761,Z1761⟩,⟨(R u62 Z2780 62),(R Z6538 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3824,(R Z7128 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4260 u26 26) u90 90),Z7367,(R u65 Z62 65)⟩,⟨Z1073,Z5298,Z1073,Z1073⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5918,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6773,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4492,(R (R Z7527 u28 28) u108 108),(R u71 Z326 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5392 u26 26) u90 90) u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2316,(R Z6154 u108 108),Z2316,Z2316⟩,⟨Z3456,(R Z6891 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z575,Z4843,(R (R (R Z7729 u88 88) u108 108) u119 119),Z575⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5505 u91 91),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u52 52),Z6390,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3668,(R (R Z7033 u108 108) u119 119),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z828 1),(R Z5146 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1818,(R Z5664 u109 109),Z1818,Z1818⟩,⟨(R u57 Z2937 57),Z6602,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3864,(R Z7184 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4287 u26 26) u90 90),(R Z7415 u16 16),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,(R (R (R Z5326 u26 26) u90 90) u91 91),Z1107,Z1107⟩,⟨(R u121 Z2117 121),(R Z5986 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3256,Z6799,Z3256,Z3256⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4627 u109 109),(R Z7581 u88 88),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1474,(R (R Z5413 u26 26) u90 90),Z1474,Z1474⟩,⟨(R u126 Z2388 126),(R Z6232 u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z6920,Z3522,Z3522⟩⟩,⟨⟨Z615,(R Z5059 u84 84),(R Z7772 u108 108),Z615⟩,⟨(R u1 Z1678 1),Z5527,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2638 u52 52),Z6428,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3738,(R Z7069 u16 16),Z3738,Z3738⟩⟩,⟨⟨Z877,(R (R Z5198 u26 26) u90 90),Z877,Z877⟩,⟨Z1873,Z5691,Z1873,Z1873⟩,⟨(R u121 Z2953 121),(R Z6669 u119 119),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3886,Z7232,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4122 u84 84),(R Z7298 u16 16),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),Z5236,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1948 u40 40),Z5739,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z3020 57),(R Z6733 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4340 u91 91) u109 109),(R Z7461 u16 16),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5350 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2230 107),(R Z6042 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3357,(R (R Z6835 u88 88) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u14 Z458 14),Z4777,(R Z7637 u88 88),(R u14 Z458 14)⟩,⟨Z1558,(R Z5448 u91 91),Z1558,Z1558⟩,⟨Z2454,(R (R Z6306 u16 16) u88 88),Z2454,Z2454⟩,⟨Z3596,Z6965,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,Z5591,Z1743,Z1743⟩,⟨Z2735,(R Z6502 u88 88),Z2735,Z2735⟩,⟨Z3786,Z7100,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4184 u84 84),Z7334,(R u65 Z34 65)⟩,⟨Z1047,Z5272,Z1047,Z1047⟩,⟨(R u7 Z1993 7),(R Z5826 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6755,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4420,(R Z7502 u28 28),(R u7 Z304 7)⟩,⟨(R u121 Z1279 121),(R (R Z5369 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2259,(R Z6100 u119 119),Z2259,Z2259⟩,⟨Z3425,(R Z6865 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z519 u43 43),(R Z4800 u91 91),(R Z7698 u88 88),(R Z519 u43 43)⟩,⟨Z1594,(R (R Z5482 u91 91) u109 109),Z1594,Z1594⟩,⟨(R u121 Z2538 121),Z6352,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3641,(R (R Z6997 u28 28) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R Z806 u78 78),(R Z5121 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1768,Z5638,Z1768,Z1768⟩,⟨(R u62 Z2792 62),(R (R Z6554 u28 28) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3835,(R Z7141 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4266 u26 26) u90 90),(R Z7379 u108 108),(R u65 Z66 65)⟩,⟨Z1077,Z5309,Z1077,Z1077⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5956,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u126 Z3206 126),(R (R Z6782 u16 16) u88 88),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4531,(R Z7535 u108 108),(R u71 Z330 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5397 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2348,(R Z6176 u16 16),Z2348,Z2348⟩,⟨Z3500,Z6895,Z3500,Z3500⟩⟩,⟨⟨Z583,Z4849,(R (R Z7737 u28 28) u108 108),Z583⟩,⟨Z1644,Z5511,Z1644,Z1644⟩,⟨(R u116 Z2589 116),(R Z6406 u88 88),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3677,(R Z7043 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5170 u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z5668,Z1833,Z1833⟩,⟨(R u57 Z2941 57),(R Z6616 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3874,(R Z7196 u16 16),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4292 u26 26) u90 90),(R (R Z7422 u16 16) u119 119),Z160⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5330 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2136,Z5994,Z2136,Z2136⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z6808 u28 28),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4645 u109 109),(R Z7589 u28 28),(R u1 Z392 1)⟩,⟨Z1484,(R Z5421 u91 91),Z1484,Z1484⟩,⟨Z2403,Z6244,Z2403,Z2403⟩,⟨Z3531,Z6926,Z3531,Z3531⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5065 u84 84) u109 109),(R Z7795 u119 119),(R (R Z649 u78 78) u109 109)⟩,⟨(R u65 Z1695 65),Z5538,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2649 116),(R Z6448 u119 119),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3754,(R Z7073 u16 16),Z3754,Z3754⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5203 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,Z5696,Z1893,Z1893⟩,⟨(R u121 Z2957 121),(R (R Z6698 u108 108) u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3934,(R (R Z7244 u88 88) u108 108),Z3934,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R Z7303 u16 16) u108 108),(R u65 Z21 65)⟩,⟨Z971,Z5251,Z971,Z971⟩,⟨(R u104 Z1952 104),Z5748,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z3033 57),Z6739,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4362 u91 91),(R Z7468 u16 16),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1187,Z1187⟩,⟨(R (R u107 Z2236 107) u108 108),Z6052,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3375,(R Z6842 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4786 u26 26) u90 90),Z7654,(R (R Z487 u78 78) u90 90)⟩,⟨Z1564,(R Z5453 u91 91),Z1564,Z1564⟩,⟨(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R Z6312 u16 16) u28 28),(R (R (R Z2479 u16 16) u40 40) u64 64),(R (R (R Z2479 u16 16) u40 40) u64 64)⟩,⟨Z3610,Z6975,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5088 u84 84) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,Z5598,Z1750,Z1750⟩,⟨Z2744,(R Z6512 u88 88),Z2744,Z2744⟩,⟨Z3801,(R Z7107 u88 88),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4197,(R (R Z7349 u88 88) u108 108),(R u1 Z38 1)⟩,⟨Z1053,(R Z5285 u109 109),Z1053,Z1053⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5834 u109 109),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6760 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4444,(R (R Z7512 u28 28) u88 88),(R u7 Z317 7)⟩,⟨Z1353,(R (R Z5375 u26 26) u90 90),Z1353,Z1353⟩,⟨(R Z2264 u43 43),(R Z6128 u88 88),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3434,(R (R Z6880 u108 108) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z546,Z4813,(R Z7706 u88 88),Z546⟩,⟨(R Z1602 u91 91),(R Z5488 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2547 121),(R Z6362 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3647,Z7009,Z3647,Z3647⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z5130 u84 84) u109 109),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1789 u43 43),Z5652,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2839,Z6572,Z2839,Z2839⟩,⟨Z3841,(R Z7151 u119 119),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4272 u26 26) u90 90),(R Z7398 u16 16),(R u65 Z70 65)⟩,⟨Z1083,(R (R (R Z5316 u26 26) u90 90) u91 91),Z1083,Z1083⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5968,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3228,(R Z6787 u16 16),Z3228,Z3228⟩⟩,⟨⟨Z334,(R Z4560 u109 109),(R Z7548 u108 108),Z334⟩,⟨Z1447,(R (R Z5402 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6192 u88 88),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3506,Z6903,Z3506,Z3506⟩⟩,⟨⟨(R Z594 u108 108),Z4866,(R (R Z7750 u28 28) u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5517,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2613,(R Z6411 u28 28),Z2613,Z2613⟩,⟨Z3712,(R Z7049 u108 108),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z851 65),(R Z5183 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1847 116),(R Z5681 u109 109),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2945 57),Z6632,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3878,Z7208,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4299 u26 26) u90 90),(R (R Z7437 u16 16) u88 88),Z164⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5335 u26 26) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2157,Z6002,Z2157,Z2157⟩,⟨Z3320,Z6812,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z421 65),Z4666,(R Z7594 u28 28),(R u65 Z421 65)⟩,⟨Z1496,(R Z5427 u91 91),Z1496,Z1496⟩,⟨Z2417,Z6260,Z2417,Z2417⟩,⟨Z3547,(R Z6937 u16 16),Z3547,Z3547⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5069 u84 84),(R Z7812 u108 108),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u65 Z1703 65),Z5547,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6460,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3759,(R (R Z7078 u16 16) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R Z915 u90 90),(R Z5208 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1903,Z5703,Z1903,Z1903⟩,⟨(R u121 Z2961 121),(R Z6716 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3990 u91 91),Z7262,(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4018 u109 109),Z7280,(R u1 Z7 1)⟩,⟨Z935,(R Z5221 u91 91),Z935,Z935⟩,⟨(R Z1923 u109 109),Z5713,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6721 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4308 u26 26) u90 90),(R (R Z7446 u16 16) u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5341 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u108 108),(R Z6016 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3333,Z6822,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),Z4732,(R Z7608 u108 108),(R u65 Z430 65)⟩,⟨(R u126 Z1535 126),(R Z5437 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2433 107),Z6284,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3577,(R Z6949 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z7827 u108 108),(R u7 Z716 7)⟩,⟨Z1724,Z5576,Z1724,Z1724⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6478 u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3775,Z7087,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4150 u84 84),Z7313,(R u65 Z27 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5257,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z1963 104),Z5774,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6745,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z289,(R Z4391 u109 109),(R Z7476 u16 16),Z289⟩,⟨(R Z1205 u56 56),(R (R Z5361 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2241 107),(R Z6062 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3386,Z6850,Z3386,Z3386⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4792 u26 26) u90 90),(R Z7674 u108 108),(R (R Z492 u78 78) u90 90)⟩,⟨Z1578,(R Z5462 u91 91),Z1578,Z1578⟩,⟨(R u104 Z2495 104),(R Z6326 u16 16),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3616,(R Z6986 u88 88),Z3616,Z3616⟩⟩,⟨⟨Z790,(R (R Z5101 u84 84) u91 91),Z790,Z790⟩,⟨Z1758,Z5610,Z1758,Z1758⟩,⟨(R Z2770 u118 118),(R (R Z6532 u88 88) u119 119),(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3809,(R Z7121 u88 88),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4256 u26 26) u90 90) u91 91),Z7362,(R u1 Z43 1)⟩,⟨Z1067,Z5293,Z1067,Z1067⟩,⟨(R u71 Z2021 71),Z5878,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z3181 62),(R Z6769 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4476,(R Z7523 u28 28),(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R (R Z5381 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,Z6138,Z2308,Z2308⟩,⟨Z3452,Z6888,Z3452,Z3452⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4839,(R (R Z7717 u88 88) u119 119),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5498 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6376,Z2560,Z2560⟩,⟨Z3661,(R Z7023 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5140 u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1805 107),Z5658,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2850 u56 56),(R Z6588 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3861,(R (R Z7169 u108 108) u119 119),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4284 u26 26) u90 90) u109 109),(R (R Z7407 u16 16) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5322 u26 26) u90 90) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2091 57),Z5978,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3233 u64 64),(R Z6795 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4582,Z7572,(R u71 Z362 71)⟩,⟨(R Z1470 u30 30),(R (R Z5408 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6212,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3517,(R Z6913 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z599,Z4899,(R (R Z7763 u28 28) u108 108),Z599⟩,⟨(R u1 Z1672 1),(R Z5524 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2634 u52 52),Z6420,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3733,Z7062,Z3733,Z3733⟩⟩,⟨⟨Z864,(R (R Z5195 u26 26) u90 90),Z864,Z864⟩,⟨(R u104 Z1857 104),Z5687,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2950 121),(R Z6658 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3883,Z7221,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4042,(R Z7293 u16 16),(R u1 Z14 1)⟩,⟨Z943,Z5228,Z943,Z943⟩,⟨Z1934,Z5732,Z1934,Z1934⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6727 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4324 u91 91),(R Z7454 u16 16),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5346 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u108 108),Z6030,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3352,(R Z6831 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z441 14),(R (R Z4768 u26 26) u90 90),(R (R Z7629 u108 108) u119 119),(R u14 Z441 14)⟩,⟨Z1554,(R Z5444 u91 91),Z1554,Z1554⟩,⟨(R u107 Z2444 107),(R Z6298 u16 16),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3593,(R Z6961 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R (R Z7839 u108 108) u119 119),(R u7 Z723 7)⟩,⟨Z1736,Z5586,Z1736,Z1736⟩,⟨Z2723,(R (R Z6494 u28 28) u88 88),Z2723,Z2723⟩,⟨Z3782,(R Z7096 u88 88),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4174 u84 84),(R Z7328 u108 108),(R u65 Z31 65)⟩,⟨Z1032,Z5267,Z1032,Z1032⟩,⟨Z1977,Z5781,Z1977,Z1977⟩,⟨(R (R Z3094 u28 28) u64 64),Z6751,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z296,Z4408,Z7494,Z296⟩,⟨(R u57 Z1248 57),(R (R Z5366 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R Z6086 u108 108),Z2256,Z2256⟩,⟨Z3418,Z6860,Z3418,Z3418⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4797 u26 26) u90 90),(R (R Z7691 u28 28) u88 88),(R Z515 u43 43)⟩,⟨Z1583,(R Z5469 u91 91),Z1583,Z1583⟩,⟨(R u57 Z2512 57),(R Z6340 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3632,(R Z6993 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z803,(R Z5111 u84 84),Z803,Z803⟩,⟨Z1762,Z5616,Z1762,Z1762⟩,⟨(R u62 Z2781 62),(R Z6542 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3825,(R Z7131 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4262 u26 26) u90 90),Z7370,(R u65 Z63 65)⟩,⟨Z1074,Z5299,Z1074,Z1074⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5930,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 Z3198 126),(R Z6775 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4494,(R (R Z7530 u28 28) u119 119),(R u71 Z327 71)⟩,⟨Z1367,(R (R (R Z5393 u26 26) u90 90) u109 109),Z1367,Z1367⟩,⟨Z2318,Z6160,Z2318,Z2318⟩,⟨Z3458,Z6892,Z3458,Z3458⟩⟩,⟨⟨Z577,Z4845,(R Z7733 u28 28),Z577⟩,⟨Z1633,(R Z5508 u91 91),Z1633,Z1633⟩,⟨(R Z2584 u52 52),Z6392,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3670,(R Z7038 u16 16),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z830 1),(R Z5151 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1820,Z5665,Z1820,Z1820⟩,⟨(R u57 Z2938 57),Z6604,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3866,Z7185,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4288 u26 26) u90 90),(R Z7416 u16 16),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z5327 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z5988 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3258 u119 119) u128 128),Z6800,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4635 u109 109),(R Z7582 u88 88),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1475,(R (R Z5414 u26 26) u90 90),Z1475,Z1475⟩,⟨(R u126 Z2391 126),(R Z6234 u16 16),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,(R Z6921 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z625,(R Z5061 u84 84),(R Z7778 u108 108),Z625⟩,⟨(R u65 Z1689 65),Z5528,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2642 116),(R Z6434 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3739,(R Z7070 u16 16),Z3739,Z3739⟩⟩,⟨⟨Z880,(R (R (R Z5200 u26 26) u90 90) u109 109),Z880,Z880⟩,⟨Z1879,Z5692,Z1879,Z1879⟩,⟨(R u121 Z2954 121),(R Z6672 u119 119),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3895,(R Z7234 u108 108),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4123 u84 84),(R Z7299 u16 16),(R u1 Z18 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z5247,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1949,Z5741,Z1949,Z1949⟩,⟨(R u57 Z3022 57),Z6734,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4342 u91 91),(R Z7462 u16 16),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5351 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2232 107),(R Z6044 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3359,(R Z6839 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z464 u26 26),Z4782,(R (R Z7639 u88 88) u108 108),(R Z464 u26 26)⟩,⟨Z1559,(R Z5449 u91 91),Z1559,Z1559⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z6308 u16 16) u88 88),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3606,(R Z6967 u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1744,Z5592,Z1744,Z1744⟩,⟨Z2740,(R Z6504 u88 88),Z2740,Z2740⟩,⟨Z3787,Z7101,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z35,(R Z4187 u84 84),Z7337,Z35⟩,⟨Z1049,Z5273,Z1049,Z1049⟩,⟨(R u7 Z1995 7),(R Z5828 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3124,Z6756,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z306 7),Z4432,Z7505,(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),(R (R Z5371 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2260,(R Z6112 u16 16),Z2260,Z2260⟩,⟨Z3427,(R Z6868 u119 119),Z3427,Z3427⟩⟩,⟨⟨(R u107 Z523 107),(R Z4801 u91 91),(R Z7699 u88 88),(R u107 Z523 107)⟩,⟨Z1595,(R (R Z5483 u91 91) u109 109),Z1595,Z1595⟩,⟨(R u121 Z2541 121),Z6356,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7002,Z3642,Z3642⟩⟩,⟨⟨(R Z807 u78 78),(R Z5125 u84 84),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1777,Z5642,Z1777,Z1777⟩,⟨Z2836,(R Z6560 u28 28),Z2836,Z2836⟩,⟨Z3837,Z7145,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4268 u26 26) u90 90),(R Z7384 u108 108),(R u65 Z67 65)⟩,⟨Z1079,(R (R (R Z5313 u26 26) u90 90) u91 91),Z1079,Z1079⟩,⟨(R u104 Z2071 104),Z5958,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3209 126),(R (R Z6783 u16 16) u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4539,Z7539,(R u71 Z331 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R (R Z5398 u26 26) u90 90),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u62 Z2351 62),Z6180,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3501,(R Z6897 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z584,Z4857,(R Z7741 u28 28),Z584⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5513 u109 109),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2590 116),(R Z6408 u88 88),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3707,Z7044,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5171 u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5670,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z2942 57),Z6618,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3875,(R (R Z7198 u16 16) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4294 u26 26) u90 90),(R Z7427 u16 16),Z161⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R (R Z5332 u26 26) u90 90) u109 109),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2140,Z5996,Z2140,Z2140⟩,⟨Z3317,Z6809,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),(R Z4647 u109 109),(R Z7590 u28 28),(R u1 Z398 1)⟩,⟨Z1485,(R (R Z5423 u91 91) u109 109),Z1485,Z1485⟩,⟨Z2404,Z6248,Z2404,Z2404⟩,⟨Z3534,(R Z6932 u16 16),Z3534,Z3534⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5066 u84 84),Z7797,(R (R Z650 u78 78) u109 109)⟩,⟨(R u65 Z1698 65),(R Z5543 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2665 u119 119),(R Z6452 u88 88),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3756,(R Z7074 u16 16),Z3756,Z3756⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5204 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,Z5698,Z1894,Z1894⟩,⟨(R u121 Z2958 121),(R (R Z6700 u108 108) u119 119),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3978 u84 84),(R Z7251 u28 28),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4130 u84 84) u91 91),Z7307,(R u65 Z22 65)⟩,⟨Z973,Z5252,Z973,Z973⟩,⟨(R u104 Z1954 104),(R Z5761 u109 109),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3045 121),Z6740,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z247,(R Z4364 u91 91),(R (R Z7470 u16 16) u108 108),Z247⟩,⟨Z1193,(R (R Z5356 u26 26) u90 90),Z1193,Z1193⟩,⟨(R (R u107 Z2237 107) u108 108),Z6056,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3378,(R (R Z6844 u28 28) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4787 u26 26) u90 90),(R Z7656 u108 108),(R Z488 u78 78)⟩,⟨Z1565,(R Z5454 u91 91),Z1565,Z1565⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),(R Z6316 u16 16),(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,⟨Z3611,Z6976,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5096 u84 84) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,Z5601,Z1752,Z1752⟩,⟨Z2745,(R (R Z6518 u88 88) u108 108),Z2745,Z2745⟩,⟨Z3803,Z7110,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4238,(R Z7353 u28 28),(R u1 Z39 1)⟩,⟨Z1054,(R Z5287 u109 109),Z1054,Z1054⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5852,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6764 u16 16),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4455,(R Z7514 u88 88),(R u71 Z318 71)⟩,⟨Z1358,(R (R Z5376 u26 26) u90 90),Z1358,Z1358⟩,⟨(R Z2266 u43 43),(R Z6130 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3439,Z6884,Z3439,Z3439⟩⟩,⟨⟨Z548,Z4825,(R (R Z7708 u88 88) u108 108),Z548⟩,⟨Z1603,(R Z5489 u91 91),Z1603,Z1603⟩,⟨(R u121 Z2548 121),(R Z6364 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3649,(R Z7012 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z811,(R Z5132 u84 84),Z811,Z811⟩,⟨(R Z1790 u43 43),Z5653,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2842,Z6576,Z2842,Z2842⟩,⟨Z3854,Z7152,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4274 u26 26) u90 90),(R (R Z7400 u16 16) u88 88),(R u65 Z71 65)⟩,⟨Z1088,(R (R (R Z5317 u26 26) u90 90) u91 91),Z1088,Z1088⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5970 u16 16),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3229,(R (R Z6789 u16 16) u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u7 Z335 7),Z4562,(R Z7553 u108 108),(R u7 Z335 7)⟩,⟨Z1459,(R (R Z5403 u26 26) u90 90),Z1459,Z1459⟩,⟨(R u62 Z2360 62),(R Z6194 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3509,Z6905,Z3509,Z3509⟩⟩,⟨⟨(R Z595 u108 108),Z4867,(R Z7751 u28 28),(R Z595 u108 108)⟩,⟨(R (R Z1658 u88 88) u128 128),Z5519,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2626,(R Z6412 u28 28),Z2626,Z2626⟩,⟨Z3713,(R Z7053 u16 16),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z853 65),(R Z5188 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5682 u109 109),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u57 Z2946 57),(R Z6638 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3879,Z7209,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4300 u26 26) u90 90),(R (R Z7438 u16 16) u88 88),Z165⟩,⟨Z1129,(R (R Z5336 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2159,Z6004,Z2159,Z2159⟩,⟨Z3321,(R Z6814 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),Z4668,(R (R Z7596 u28 28) u119 119),(R u65 Z422 65)⟩,⟨Z1497,(R Z5429 u91 91),Z1497,Z1497⟩,⟨(R Z2423 u43 43),Z6264,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3550,(R Z6938 u16 16),Z3550,Z3550⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5071 u84 84),(R (R Z7814 u108 108) u119 119),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1704 65),Z5550,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6464,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3760,(R (R Z7081 u16 16) u119 119),Z3760,Z3760⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5211 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1919 u109 109),Z5707,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2962 121),Z6717,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3994,Z7265,Z3994,Z3994⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4022,(R Z7282 u119 119),(R u1 Z10 1)⟩,⟨Z938,Z5223,Z938,Z938⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6723,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4311 u26 26) u90 90),(R (R Z7447 u16 16) u28 28),(R Z191 u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5342 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u108 108),Z6020,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3339,Z6823,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z7614 u108 108),(R u65 Z431 65)⟩,⟨(R u126 Z1541 126),(R Z5438 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2434 107),(R Z6292 u119 119),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3579,Z6952,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R Z7829 u108 108) u119 119),(R u7 Z719 7)⟩,⟨Z1726,Z5577,Z1726,Z1726⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6480 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3776,Z7089,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4162 u84 84),Z7314,(R u65 Z28 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5262,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u104 Z1965 104),Z5775,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3071,(R Z6747 u119 119),Z3071,Z3071⟩⟩,⟨⟨Z292,(R Z4392 u109 109),(R (R (R Z7485 u16 16) u108 108) u119 119),Z292⟩,⟨(R Z1206 u56 56),(R (R Z5362 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2253,Z6068,Z2253,Z2253⟩,⟨Z3388,(R Z6852 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z493,(R (R Z4793 u26 26) u90 90),(R Z7682 u108 108),Z493⟩,⟨Z1579,(R Z5466 u91 91),Z1579,Z1579⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6328 u16 16),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3618,(R (R Z6988 u88 88) u108 108),Z3618,Z3618⟩⟩,⟨⟨Z791,(R (R Z5107 u84 84) u109 109),Z791,Z791⟩,⟨Z1759,Z5612,Z1759,Z1759⟩,⟨(R Z2771 u119 119),(R Z6534 u28 28),(R Z2771 u119 119),(R Z2771 u119 119)⟩,⟨Z3818,(R Z7122 u88 88),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4258 u26 26) u90 90),Z7364,(R u1 Z44 1)⟩,⟨Z1070,Z5294,Z1070,Z1070⟩,⟨(R u104 Z2058 104),Z5898,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u62 Z3182 62),Z6770,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4484 u109 109),(R Z7524 u28 28),(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5390 u26 26) u90 90) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z6142,Z2310,Z2310⟩,⟨Z3454,Z6889,Z3454,Z3454⟩⟩,⟨⟨Z573,(R Z4841 u109 109),(R (R Z7719 u88 88) u108 108),Z573⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5502 u91 91),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2566,Z6380,Z2566,Z2566⟩,⟨Z3663,(R Z7026 u119 119),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R Z5141 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u107 Z1808 107),Z5659,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2935 57),Z6592,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3862,Z7179,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4285 u26 26) u90 90),(R (R Z7412 u16 16) u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5323 u26 26) u90 90) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2093 57),Z5980,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3234 u64 64),(R Z6796 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4588,(R (R Z7578 u28 28) u88 88),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1471 u30 30),(R (R Z5410 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6218 u108 108),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3519,(R Z6917 u16 16),Z3519,Z3519⟩⟩,⟨⟨(R u14 Z603 14),Z4903,(R (R (R Z7765 u28 28) u108 108) u119 119),(R u14 Z603 14)⟩,⟨(R u1 Z1674 1),Z5525,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2635 u52 52),Z6424,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3735,(R Z7064 u108 108),Z3735,Z3735⟩⟩,⟨⟨Z865,(R (R Z5196 u26 26) u90 90),Z865,Z865⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5688,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 Z2951 121),(R Z6660 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3884,(R Z7223 u108 108),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4046,(R Z7294 u16 16),(R u1 Z15 1)⟩,⟨Z956,Z5231,Z956,Z956⟩,⟨Z1943,Z5736,Z1943,Z1943⟩,⟨Z3018,Z6728,Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4330 u91 91),(R Z7455 u16 16),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5347 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2226 107),Z6031,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3353,(R Z6832 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z447 14),Z4772,(R (R Z7633 u28 28) u88 88),(R u14 Z447 14)⟩,⟨Z1555,(R (R Z5446 u91 91) u109 109),Z1555,Z1555⟩,⟨(R u107 Z2446 107),(R Z6300 u16 16),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3594,Z6963,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1737,Z5588,Z1737,Z1737⟩,⟨Z2729,(R Z6498 u88 88),Z2729,Z2729⟩,⟨Z3783,(R Z7097 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4176 u84 84),(R Z7332 u88 88),(R u65 Z32 65)⟩,⟨Z1044,Z5270,Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5784,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6753 u88 88),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z4416,Z7495,(R Z297 u78 78)⟩,⟨(R u57 Z1250 57),(R (R Z5367 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2257,Z6090,Z2257,Z2257⟩,⟨Z3422,(R Z6862 u119 119),Z3422,Z3422⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4798 u26 26) u90 90),(R (R (R Z7693 u28 28) u88 88) u108 108),(R Z517 u43 43)⟩,⟨Z1588,(R Z5471 u91 91),Z1588,Z1588⟩,⟨(R u57 Z2518 57),(R (R Z6348 u16 16) u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,(R Z6994 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z804,(R Z5113 u84 84),Z804,Z804⟩,⟨Z1764,(R Z5631 u109 109),Z1764,Z1764⟩,⟨(R u62 Z2789 62),(R Z6546 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3830,(R (R Z7133 u28 28) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4263 u26 26) u90 90),(R Z7373 u108 108),(R u65 Z64 65)⟩,⟨Z1075,Z5301,Z1075,Z1075⟩,⟨(R u104 Z2067 104),Z5942,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3199 126),(R Z6779 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4510,Z7532,(R u71 Z328 71)⟩,⟨Z1439,(R (R (R Z5395 u26 26) u90 90) u109 109),Z1439,Z1439⟩,⟨Z2319,(R Z6168 u119 119),Z2319,Z2319⟩,⟨Z3477,Z6893,Z3477,Z3477⟩⟩,⟨⟨Z578,Z4847,(R Z7734 u28 28),Z578⟩,⟨Z1635,Z5509,Z1635,Z1635⟩,⟨Z2585,(R Z6400 u119 119),Z2585,Z2585⟩,⟨Z3672,Z7040,Z3672,Z3672⟩⟩,⟨⟨Z833,(R (R Z5167 u84 84) u109 109),Z833,Z833⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨(R u57 Z2939 57),Z6608,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3868,(R (R Z7192 u16 16) u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4290 u26 26) u90 90),(R Z7417 u16 16),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,(R (R Z5328 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5990 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6802 u108 108),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨Z387,(R Z4636 u109 109),(R (R Z7584 u88 88) u108 108),Z387⟩,⟨Z1476,(R (R Z5417 u26 26) u90 90),Z1476,Z1476⟩,⟨(R (R Z2396 u78 78) u109 109),(R Z6236 u16 16),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3525,(R Z6922 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z637,(R Z5062 u84 84),(R Z7783 u108 108),Z637⟩,⟨(R u65 Z1692 65),Z5530,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2643 116),(R Z6436 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3741,(R (R Z7071 u16 16) u88 88),Z3741,Z3741⟩⟩,⟨⟨Z897,(R (R Z5201 u26 26) u90 90),Z897,Z897⟩,⟨Z1885,Z5693,Z1885,Z1885⟩,⟨(R u121 Z2955 121),(R Z6690 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3918,(R Z7241 u88 88),Z3918,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u84 84),(R Z7300 u16 16),(R u65 Z19 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z5248,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1950 u40 40),Z5742,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u57 Z3029 57),Z6735,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4344 u91 91),(R (R Z7464 u16 16) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5352 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2233 107),Z6048,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3372,(R Z6840 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z470,(R (R (R Z4784 u26 26) u90 90) u91 91),(R Z7646 u28 28),Z470⟩,⟨Z1560,(R Z5450 u91 91),Z1560,Z1560⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z6309 u16 16) u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3608,Z6968,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z5596,Z1746,Z1746⟩,⟨Z2741,(R Z6508 u88 88),Z2741,Z2741⟩,⟨Z3789,(R Z7103 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4191 u26 26) u90 90),(R Z7346 u88 88),(R u1 Z36 1)⟩,⟨Z1050,Z5275,Z1050,Z1050⟩,⟨(R u7 Z1996 7),(R Z5831 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6757,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4439 u109 109),Z7506,(R u7 Z308 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5372 u26 26) u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2261,Z6114,Z2261,Z2261⟩,⟨Z3428,(R Z6870 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u107 Z526 107),(R Z4811 u91 91),(R (R Z7701 u88 88) u108 108),(R u107 Z526 107)⟩,⟨(R Z1600 u91 91),(R (R Z5484 u91 91) u109 109),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2542 121),(R Z6358 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7003,Z3644,Z3644⟩⟩,⟨⟨(R Z808 u78 78),(R Z5127 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1787 u43 43),Z5646,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2837,(R (R Z6566 u28 28) u119 119),Z2837,Z2837⟩,⟨Z3839,Z7146,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4270 u26 26) u90 90),(R Z7392 u108 108),(R u65 Z68 65)⟩,⟨Z1080,(R (R (R Z5314 u26 26) u90 90) u91 91),Z1080,Z1080⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5960,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6785 u16 16),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4548,(R Z7542 u108 108),(R u71 Z332 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5399 u26 26) u90 90),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2354 62),Z6184,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3503,Z6898,Z3503,Z3503⟩⟩,⟨⟨Z586,Z4861,(R (R Z7744 u28 28) u108 108),Z586⟩,⟨(R Z1655 u128 128),Z5515,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2602 116),(R Z6409 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3708,Z7045,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z847 65),(R Z5174 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5671,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u57 Z2943 57),Z6620,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3876,Z7203,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4295 u26 26) u90 90),(R Z7428 u16 16),Z162⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5333 u26 26) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2149,Z5998,Z2149,Z2149⟩,⟨Z3318,Z6810,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R Z4648 u109 109),(R Z7591 u28 28),(R u65 Z415 65)⟩,⟨Z1487,(R Z5425 u91 91),Z1487,Z1487⟩,⟨Z2405,(R Z6252 u88 88),Z2405,Z2405⟩,⟨Z3545,(R Z6933 u16 16),Z3545,Z3545⟩⟩,⟨⟨(R Z651 u109 109),(R Z5067 u84 84),Z7800,(R Z651 u109 109)⟩,⟨(R u65 Z1700 65),Z5544,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6454 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3757,(R Z7075 u16 16),Z3757,Z3757⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5206 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1895,Z5700,Z1895,Z1895⟩,⟨(R u121 Z2959 121),(R Z6708 u119 119),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z3986 u26 26) u90 90),(R (R Z7253 u28 28) u108 108),(R (R Z3986 u26 26) u90 90),(R (R Z3986 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4134 u84 84),Z7308,(R u65 Z23 65)⟩,⟨Z976,Z5253,Z976,Z976⟩,⟨Z1955,(R Z5766 u109 109),Z1955,Z1955⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6741,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4368 u91 91),(R Z7471 u16 16),(R u14 Z267 14)⟩,⟨Z1196,(R (R Z5357 u26 26) u90 90),Z1196,Z1196⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6057 u88 88),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3382,(R (R Z6847 u28 28) u119 119),Z3382,Z3382⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4788 u26 26) u90 90),Z7660,(R (R Z489 u78 78) u90 90)⟩,⟨Z1566,(R (R Z5456 u91 91) u109 109),Z1566,Z1566⟩,⟨(R u104 Z2482 104),(R Z6318 u16 16),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3613,(R Z6978 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5097 u84 84) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z5602,Z1753,Z1753⟩,⟨(R (R Z2766 u118 118) u119 119),(R (R Z6520 u88 88) u108 108),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z3805,Z7112,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R Z7355 u28 28),(R u1 Z40 1)⟩,⟨Z1056,(R Z5288 u109 109),Z1056,Z1056⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5856,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6765,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4464,(R Z7515 u88 88),(R u71 Z319 71)⟩,⟨Z1359,(R (R Z5377 u26 26) u90 90),Z1359,Z1359⟩,⟨(R Z2267 u43 43),(R Z6132 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩,⟨⟨Z550,Z4836,(R Z7712 u88 88),Z550⟩,⟨(R Z1604 u91 91),(R Z5492 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2550 121),Z6366,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3651,Z7016,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),(R Z5134 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),(R Z5655 u109 109),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2843,Z6578,Z2843,Z2843⟩,⟨Z3858,Z7155,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4275 u26 26) u90 90),(R Z7403 u16 16),Z88⟩,⟨Z1089,(R (R (R (R Z5319 u26 26) u90 90) u91 91) u109 109),Z1089,Z1089⟩,⟨(R u104 Z2078 104),(R Z5972 u16 16),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3230,(R (R Z6792 u16 16) u119 119),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z337 7),Z4567,(R Z7561 u108 108),(R u7 Z337 7)⟩,⟨Z1461,(R (R Z5404 u26 26) u90 90),Z1461,Z1461⟩,⟨(R u62 Z2362 62),Z6200,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3510,(R Z6906 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R Z596 u108 108),(R Z4879 u109 109),(R (R Z7753 u28 28) u119 119),(R Z596 u108 108)⟩,⟨Z1659,Z5520,Z1659,Z1659⟩,⟨Z2630,Z6414,Z2630,Z2630⟩,⟨Z3715,(R Z7058 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u65 Z854 65),(R Z5189 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1851 104),(R Z5683 u109 109),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2947 57),Z6642,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3880,(R Z7211 u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4305 u26 26) u90 90),(R (R (R Z7440 u16 16) u88 88) u108 108),Z166⟩,⟨(R u7 Z1132 7),(R (R Z5338 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2162,Z6006,Z2162,Z2162⟩,⟨Z3322,(R Z6818 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),Z4679,Z7599,(R u65 Z424 65)⟩,⟨Z1498,(R Z5431 u91 91),Z1498,Z1498⟩,⟨(R Z2426 u43 43),Z6268,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3572,(R Z6939 u16 16),Z3572,Z3572⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5072 u84 84),(R Z7816 u119 119),(R (R u14 Z677 14) u30 30)⟩,⟨Z1706,(R Z5561 u109 109),Z1706,Z1706⟩,⟨(R u116 Z2700 116),Z6468,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3762,Z7082,Z3762,Z3762⟩⟩,⟨⟨Z917,(R (R Z5214 u91 91) u109 109),Z917,Z917⟩,⟨Z1920,(R Z5709 u109 109),Z1920,Z1920⟩,⟨(R u121 Z2963 121),Z6718,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4002,(R Z7268 u108 108),Z4002,Z4002⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35497 ok35497)
