import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s26509 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618266648) (lf 90117) (lf 90117)) (node (lf 11611234467) (lf 131956428636256) (lf 11611234467) (lf 11611234467)) (node (lf 121510599237829) (lf 1103478675661520916) (lf 121510599237829) (lf 121510599237829)) (node (lf 9372026984762097385646) (lf 8560081973902582349860) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1206973497100812292) (lf 100061329932299) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1466515) (lf 1026943867054456872) (lf 1466515) (lf 1466515)) (node (lf 14832853205) (lf 7231817308207136849932) (lf 14832853205) (lf 14832853205)) (node (lf 136905775456473) (lf 882802289357127728) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 116558232961156) (lf 12886310936) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115624272048) (lf 9150593966940080570422) (lf 106115624272048) (lf 106115624272048)) (node (lf 128108474425509) (lf 999900282278887444) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244315) (lf 8191327255104513048646) (lf 3244315) (lf 3244315))) (node (node (lf 1297089471455625232) (lf 15436447846) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13893198019) (lf 8855446078252865290324) (lf 13893198019) (lf 13893198019)) (node (lf 136904835916005) (lf 8191246163922941165590) (lf 136904835916005) (lf 136904835916005)) (lf 3391835))) (node (node (node (lf 1138823) (lf 1409035) (lf 1138823) (lf 1138823)) (node (lf 1062946280693907620) (lf 139654083887216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151174) (lf 1103486373316771876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587504) (lf 1044925280483409956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1302667) (lf 116557292945492) (lf 1302667) (lf 1302667)) (node (lf 105015642841239) (lf 100067101442102) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862815) (lf 8191327223218675843084) (lf 140202833862815) (lf 140202833862815)) (node (lf 140204310388959) (lf 107764488208452) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 86871553228934) (lf 131948912115736) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235375299) (lf 123158187999318) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 8781541973183208931348) (lf 61029808136231) (lf 61029808136231)) (lf 3211569)) (node (node (lf 11208532131) (lf 1572936) (lf 11208532131) (lf 11208532131)) (node (lf 129757137682628) (lf 1035951066443415638) (lf 129757137682628) (lf 129757137682628)) (node (lf 131407546245291) (lf 8560172040397571784730) (lf 131407546245291) (lf 131407546245291)) (lf 3359079))) (node (node (node (lf 1409392645) (lf 15301927012) (lf 1409392645) (lf 1409392645)) (node (lf 11879702695) (lf 1026920777309929512) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865737) (lf 134702926594110) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023635) (lf 101166210482214) (lf 2023635) (lf 2023635))) (node (node (lf 401425) (lf 1117012562409111563) (lf 401425) (lf 401425)) (node (lf 12819259547) (lf 1026937274816561236) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401054597152) (lf 7969714097152671875092) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3449251) (lf 130854232637520) (lf 3449251) (lf 3449251))) (node (node (lf 14698143899) (lf 1053965465221333016) (lf 14698143899) (lf 14698143899)) (node (lf 1026937276495052932) (lf 1144030862041055304) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941351) (lf 7969714098252183502870) (lf 135805726941351) (lf 135805726941351)) (lf 3350935)) (node (node (lf 125905692565667) (lf 15435874376) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 9371972930014716657754) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 7969741125347505913888) (lf 16175177901) (lf 16175177901)) (lf 3506545))) (node (node (node (lf 1188972293469110276) (lf 123154362794024) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 132504104607919) (lf 1008922871206674472) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909905995) (lf 134704670638160) (lf 52232909905995) (lf 52232909905995)) (node (lf 8523800631) (lf 1071947978161913894) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 1572888) (lf 10134659219) (lf 10134659219)) (node (lf 17114341567) (lf 1144014369366540342) (lf 17114341567) (lf 17114341567)) (node (lf 15772459235) (lf 828753600833699860) (lf 15772459235) (lf 15772459235)) (node (lf 3162383) (lf 909834882237677636) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 14630469672) (lf 12819112095) (lf 12819112095)) (node (lf 4899528773) (lf 1117019159478976584) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 8191102048734865047574) (lf 66527500755017) (lf 66527500755017)) (lf 3211601)) (node (node (lf 127005875364007) (lf 15301640278) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107619411) (lf 8855491123045232099428) (lf 6107619411) (lf 6107619411)) (node (lf 132507192090855) (lf 8191246169420499304480) (lf 132507192090855) (lf 132507192090855)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 119855827861528) (lf 155659) (lf 155659)) (node (lf 8633859947400709554314) (lf 128658162139236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9003002018649834406084) (lf 1103509461987557396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913457) (lf 999900283352629284) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 774698310208405636) (lf 1080963975187660854) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 1144037459110920232) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 8781343810401557757964) (lf 1810645) (lf 1810645)) (node (lf 1121531563521933528) (lf 7969885249331675054128) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14228299908) (lf 100061329932312) (lf 14228299908) (lf 14228299908)) (node (lf 1597507) (lf 8855491097756464660534) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 855765298430066708) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277089) (lf 1044946171204337738) (lf 3277089) (lf 3277089))) (node (node (lf 123156108132496) (lf 17047060606) (lf 123156108132496) (lf 123156108132496)) (node (lf 15772246211) (lf 8634112170965712289876) (lf 15772246211) (lf 15772246211)) (node (lf 1117024664621465828) (lf 999881586957221910) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3318163))) (node (node (node (lf 1204363) (lf 1572875) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 11543314472) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 1103509463061299236) (lf 48934106603593) (lf 48934106603593)) (node (lf 974947) (lf 8781650068370359042084) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 1053958868151468043) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 1026920782142144566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008928926708908190) (lf 6051207677487115059220) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 140204243271870) (lf 1071964475802632260) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 18143619768341) (lf 1008922871206674456) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042021443) (lf 1008926176184107098) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407277777123) (lf 1044916484390387732) (lf 131407277777123) (lf 131407277777123)) (lf 3391797)) (node (node (lf 11476983971) (lf 15033958496) (lf 11476983971) (lf 11476983971)) (node (lf 1062970471896088716) (lf 1035953265466703958) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 129207851638955) (lf 6493992592248802672672) (lf 129207851638955) (lf 129207851638955)) (lf 3309929))) (node (node (node (lf 10000375941) (lf 16107044875) (lf 10000375941) (lf 10000375941)) (node (lf 12819226795) (lf 1144014369366392872) (lf 12819226795) (lf 12819226795)) (node (lf 53332287234073) (lf 134705074077790) (lf 53332287234073) (lf 53332287234073)) (node (lf 1728691) (lf 1071957877524906022) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1144037459110920203) (lf 5436219409) (lf 5436219409)) (node (lf 12752142490) (lf 1144030865128407124) (lf 12752142490) (lf 12752142490)) (node (lf 123709890961569) (lf 6125057704176870785044) (lf 123709890961569) (lf 123709890961569)) (node (lf 3383707) (lf 1044957171689521246) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 1053967664244621336) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 139646433149000) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 7010501420816051503126) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227973)) (node (node (lf 1026915284114751620) (lf 17046683720) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714439) (lf 9372026973210245202010) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 891813892027105312) (lf 1957999) (lf 1957999)) (lf 3506547))) (node (node (node (lf 1138699) (lf 131950724382760) (lf 1138699) (lf 1138699)) (node (lf 132504104607889) (lf 1144030862041055272) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224209946) (lf 1103509466550960216) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 17114800375) (lf 8781695105466144456742) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403111059) (lf 14630469656) (lf 10403111059) (lf 10403111059)) (node (lf 12819292319) (lf 1008906378532274230) (lf 12819292319) (lf 12819292319)) (node (lf 15504007363) (lf 8560036929110215540756) (lf 15504007363) (lf 15504007363)) (node (lf 3293455) (lf 1044942872669454404) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 15704342568) (lf 14966579355) (lf 14966579355)) (node (lf 7047028807) (lf 1117024657037197384) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227529) (lf 7969786155846221561878) (lf 62129454227529) (lf 62129454227529)) (lf 3391829)) (node (node (lf 1035927981531652230) (lf 16643981398) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916739) (lf 9150639029324633423974) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735783) (lf 8560289137286418513952) (lf 140203907735783) (lf 140203907735783)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 126452897726488) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 128658296356966) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 1103509462121775126) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1657386792662138928) (lf 8191237164420267802660) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 385055) (lf 9060401224) (lf 385055) (lf 385055)) (node (lf 11437512780695877238806) (lf 1053968763756265512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 828753600296828940) (lf 69825498701915) (lf 69825498701915)) (node (lf 2007277) (lf 8191327243009885143088) (lf 2007277) (lf 2007277))) (node (node (lf 47830836387863) (lf 1144014369366392856) (lf 47830836387863) (lf 47830836387863)) (node (lf 13356277955) (lf 116561118134344) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 7969876226739257507860) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211559) (lf 1044957166320730192) (lf 3211559) (lf 3211559))) (node (node (lf 123158188531856) (lf 12214517814) (lf 123158188531856) (lf 123158188531856)) (node (lf 8634058124478159274122) (lf 9371999948313946046548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549880548) (lf 8560289131788860375062) (lf 136355549880548) (lf 136355549880548)) (lf 3490145))) (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (node (lf 7449485359) (lf 125355869110312) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769431) (lf 134702523793446) (lf 66526963769431) (lf 66526963769431)) (node (lf 811059) (lf 7305703377987562766374) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 123154362794070) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 125357211877476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1144036915530023070) (lf 675621313334919188) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3162371) (lf 999907981276201030) (lf 3162371) (lf 3162371))) (node (node (lf 5972893719) (lf 119852807929880) (lf 5972893719) (lf 5972893719)) (node (lf 11953940559313576148996) (lf 1117015865776078944) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 8781623037976501747732) (lf 131407277777095) (lf 131407277777095)) (lf 3359031)) (node (node (lf 15235113123) (lf 16107700336) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 1144040757645852758) (lf 5436465223) (lf 5436465223)) (node (lf 1062978719843958954) (lf 7969732118148251156512) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3457387))) (node (node (node (lf 13221666949) (lf 11543052299) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 116553870278696) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930389) (lf 1103490773510832196) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007253) (lf 7969876236634862157862) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 1080990363466727526) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 1026943871886327904) (lf 1564735) (lf 1564735)) (node (lf 123709823844512) (lf 7231862348601457147924) (lf 123709823844512) (lf 123709823844512)) (node (lf 3260681) (lf 891817185193279550) (lf 3260681) (lf 3260681))) (node (node (lf 2080595991) (lf 1080990361923141656) (lf 2080595991) (lf 2080595991)) (node (lf 12027736550504854511682) (lf 1117015860944044104) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908841) (lf 8191093041535610290198) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (node (lf 12396716465226540187664) (lf 9371972933313251541088) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129856897071) (lf 1071957877122252832) (lf 62129856897071) (lf 62129856897071)) (lf 3424633))) (node (node (node (lf 614411) (lf 11543830614) (lf 614411) (lf 614411)) (node (lf 1080969475564880016) (lf 126450683002920) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610245066907) (lf 5682263784414951669772) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783927) (lf 891813893100847152) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161240211) (lf 15704342552) (lf 14161240211) (lf 14161240211)) (node (lf 140200551833775) (lf 1116992771199778870) (lf 140200551833775) (lf 140200551833775)) (node (lf 8634112179769926238370) (lf 792714903646765076) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162391) (lf 8781623064364780814404) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 12215222326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7047028805) (lf 1080980466318360660) (lf 7047028805) (lf 7047028805)) (node (lf 57731139051561) (lf 999900282413105174) (lf 57731139051561) (lf 57731139051561)) (lf 3539285)) (node (node (lf 7046766631) (lf 126458467762266) (lf 7046766631) (lf 7046766631)) (node (lf 981901281160872082) (lf 9372063010803357253738) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 131407411994831) (lf 747687703466000420) (lf 131407411994831) (lf 131407411994831)) (lf 100064618266635)))) (node (node (node (node (lf 1138821) (lf 136347495104523) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 131957099724906) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641470487) (lf 1103509462792863776) (lf 52232641470487) (lf 52232641470487)) (node (lf 132507192107185) (lf 8191246171619522560036) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187975) (lf 125353386082376) (lf 1187975) (lf 1187975)) (node (lf 105015777091735) (lf 1080992560946429992) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701855) (lf 7305793435686459179020) (lf 69825498701855) (lf 69825498701855)) (node (lf 69826438225983) (lf 104465953325118) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256777044239291973655) (lf 119852807815192) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 13624729795) (lf 126456722931784) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 891794095449096212) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244331) (lf 8781650096957661364312) (lf 3244331) (lf 3244331))) (node (node (lf 2886000675) (lf 128655075131446) (lf 2886000675) (lf 2886000675)) (node (lf 14832722061) (lf 1035947767908483158) (lf 14832722061) (lf 14832722061)) (node (lf 1630363545429098538) (lf 882806692369694746) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3424613))) (node (node (node (lf 106501) (lf 14630469643) (lf 106501) (lf 106501)) (node (lf 4228243495) (lf 139649520484392) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882073) (lf 134702523826218) (lf 66526426882073) (lf 66526426882073)) (node (lf 2007267) (lf 855785095410728998) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 131948912230411) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261814) (lf 125355869110344) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 8781343814799604269076) (lf 53332689952801) (lf 53332689952801)) (node (lf 3252619) (lf 1071967774337515594) (lf 3252619) (lf 3252619))) (node (node (lf 10330573015638421454868) (lf 136347495612440) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15369674949) (lf 116554004594760) (lf 15369674949) (lf 15369674949)) (node (lf 128108608413863) (lf 693636811356061718) (lf 128108608413863) (lf 128108608413863)) (lf 3244351)) (node (node (lf 6778298403) (lf 704584) (lf 6778298403) (lf 6778298403)) (node (lf 6375989323) (lf 8486511200076538052698) (lf 6375989323) (lf 6375989323)) (node (lf 1941739) (lf 6494001599448057430048) (lf 1941739) (lf 1941739)) (lf 3342703))) (node (node (node (lf 1630343) (lf 12886007848) (lf 1630343) (lf 1630343)) (node (lf 1369121227842846736) (lf 131948912115752) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 16644776148) (lf 134703462613062) (lf 16644776148) (lf 16644776148)) (node (lf 8121147479) (lf 8191246172719034187814) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 1144046255204073483) (lf 5570207763) (lf 5570207763)) (node (lf 11732696719070564040734) (lf 1144039661221429348) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6913024067) (lf 8191093040436098662420) (lf 6913024067) (lf 6913024067)) (node (lf 3195149) (lf 891820483728162884) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 1572904) (lf 6375596055) (lf 6375596055)) (node (lf 126457663250566) (lf 1080989262411497544) (lf 126457663250566) (lf 126457663250566)) (node (lf 57731273498665) (lf 828753600967917590) (lf 57731273498665) (lf 57731273498665)) (lf 3162443)) (node (node (lf 10846928735012546469922) (lf 136353669906516) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5839167571) (lf 9372026976508780085344) (lf 5839167571) (lf 5839167571)) (node (lf 110620845065368920025317422) (lf 7969876233336327274528) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539321))) (node (node (node (lf 1663115) (lf 131952938975243) (lf 1663115) (lf 1663115)) (node (lf 1499315) (lf 1008926169741606952) (lf 1499315) (lf 1499315)) (node (lf 999920078253801626) (lf 7305586270103599759372) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1693419988264484952) (lf 1071957878195994672) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5704458261) (lf 11543052312) (lf 5704458261) (lf 5704458261)) (node (lf 106115691389089) (lf 9150566945342316298294) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134550210374361710628) (lf 882806691967041556) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3293463) (lf 972886377069412422) (lf 3293463) (lf 3293463))) (node (node (lf 1297054836638023696) (lf 1409110) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1663051) (lf 8855419056655101018196) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 882787995705966614) (lf 66527500509225) (lf 66527500509225)) (lf 3178841)) (node (node (lf 1400875) (lf 139652607492186) (lf 1400875) (lf 1400875)) (node (lf 1531272257522515988) (lf 134699570298892) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 9372026984762366017742) (lf 8781397866791225835556) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 196619))))) (node (node (node (node (node (lf 155653) (lf 12886007832) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 136354475212896) (lf 15772000427) (lf 15772000427)) (node (lf 121510599237781) (lf 134702523645972) (lf 121510599237781) (lf 121510599237781)) (node (lf 9372022478413690945710) (lf 891813892295540772) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9731940485) (lf 1008906381149601846) (lf 9731940485) (lf 9731940485)) (node (lf 417829) (lf 1035951066443415592) (lf 417829) (lf 417829)) (node (lf 1810651) (lf 7305604284502109274124) (lf 1810651) (lf 1810651)) (node (lf 136905775456441) (lf 7969876242132420296752) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14228299922) (lf 11543314456) (lf 14228299922) (lf 14228299922)) (node (lf 106115624272032) (lf 9371972910223507357750) (lf 106115624272032) (lf 106115624272032)) (node (lf 125909316706469) (lf 1044936278552674324) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178785) (lf 8560262136579375169606) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454623) (lf 15704883306) (lf 123708011454623) (lf 123708011454623)) (node (lf 14698537163) (lf 9150593983432754987092) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803303) (lf 8560181045397803286550) (lf 136905372803303) (lf 136905372803303)) (lf 3440987))) (node (node (node (lf 1204359) (lf 1409163) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907596) (lf 139654620758136) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511432038939215151126) (lf 1103490771363348516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124990128) (lf 1071946878650286116) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1433739) (lf 981901273039798283) (lf 1433739) (lf 1433739)) (node (lf 105015642742935) (lf 954863188104085558) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202699612367) (lf 8560289126291302236172) (lf 140202699612367) (lf 140202699612367)) (node (lf 140204310388927) (lf 972885284000301124) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100065692762246) (lf 136347495497752) (lf 100065692762246) (lf 100065692762246)) (node (lf 8338874188302428700867) (lf 126456722931798) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427854647335) (lf 909808493958610964) (lf 65427854647335) (lf 65427854647335)) (lf 3244337)) (node (node (lf 11476967587) (lf 14228652116) (lf 11476967587) (lf 11476967587)) (node (lf 120959836651660) (lf 1080987063388209238) (lf 120959836651660) (lf 120959836651660)) (node (lf 130307900137643) (lf 1044919782925271066) (lf 130307900137643) (lf 130307900137643)) (lf 3408231))) (node (node (node (lf 2483134469) (lf 15301640203) (lf 2483134469) (lf 2483134469)) (node (lf 12819243183) (lf 1035927976698888232) (lf 12819243183) (lf 12819243183)) (node (lf 48933972287513) (lf 134703463465030) (lf 48933972287513) (lf 48933972287513)) (node (lf 2023603) (lf 972878685722574886) (lf 2023603) (lf 2023603))) (node (node (lf 663569) (lf 1035951068658057312) (lf 663569) (lf 663569)) (node (lf 12819194011) (lf 1035944474071318612) (lf 12819194011) (lf 12819194011)) (node (lf 123710025212121) (lf 8191075026037589147668) (lf 123710025212121) (lf 123710025212121)) (node (lf 3482023) (lf 999917876880851032) (lf 3482023) (lf 3482023))) (node (node (lf 14698111123) (lf 1117015860944044056) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 123151745466440) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 8560009908611962896406) (lf 131407143297191) (lf 131407143297191)) (lf 3547567)) (node (node (lf 125905692565637) (lf 15704342600) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 8855473103149164445786) (lf 14966972619) (lf 14966972619)) (node (lf 1941733) (lf 8191102054232423186464) (lf 1941733) (lf 1941733)) (lf 3359091))) (node (node (node (lf 1188989885655154692) (lf 123151745089547) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 106114751766673) (lf 1053958868151468072) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909840411) (lf 134705744511056) (lf 52232909840411) (lf 52232909840411)) (node (lf 7986798679) (lf 8191327237512327004198) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 589848) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117047) (lf 954863182332723254) (lf 140200686117047) (lf 140200686117047)) (node (lf 15369789635) (lf 7305658332095684329492) (lf 15369789635) (lf 15369789635)) (node (lf 3211535) (lf 8560199085085080240196) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 15033172008) (lf 14966595743) (lf 14966595743)) (node (lf 48933703852103) (lf 1144040757645852744) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500754985) (lf 8560036930209727168534) (lf 66527500754985) (lf 66527500754985)) (lf 3244369)) (node (node (lf 819750800901554310) (lf 15435874390) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839151171) (lf 9150639028225121796196) (lf 5839151171) (lf 5839151171)) (node (lf 140203907735787) (lf 8560181050895361425440) (lf 140203907735787) (lf 140203907735787)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 123154362794008) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 131956697071716) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 1103512760522489876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856716849) (lf 1044936279626416164) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 139275) (lf 1080963975456096310) (lf 139275) (lf 139275)) (node (lf 34638307581975) (lf 1035953265466703912) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 7305631306099873546252) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 8191246178216592326704) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237015) (lf 1026920777309929496) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 9371999931821271629878) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229124) (lf 8560145015501272629268) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326241) (lf 999917870841004112) (lf 3326241) (lf 3326241))) (node (node (lf 123158188531870) (lf 12886392886) (lf 123158188531870) (lf 123158188531870)) (node (lf 15772377291) (lf 8855473099850629562452) (lf 15772377291) (lf 15772377291)) (node (lf 131957033582820) (lf 1044917583902015510) (lf 131957033582820) (lf 131957033582820)) (lf 3375457))) (node (node (node (lf 1335435) (lf 1573003) (lf 1335435) (lf 1335435)) (node (lf 3288719403) (lf 116559775957032) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 1103512761596231716) (lf 66526426882133) (lf 66526426882133)) (node (lf 974931) (lf 8781695104366632828964) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 1080980466318344203) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925142) (lf 1080963977670688822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1144037465621479582) (lf 6124994653782087483412) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 140204243140798) (lf 909835988728627270) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1677910037) (lf 1053958868151468056) (lf 1677910037) (lf 1677910037)) (node (lf 55531042054213) (lf 1035947773948379226) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 1071938082557263892) (lf 128108608643271) (lf 128108608643271)) (lf 3473717)) (node (node (lf 12013854883) (lf 15302393956) (lf 12013854883) (lf 12013854883)) (node (lf 129757137633420) (lf 1144039658134208598) (lf 129757137633420) (lf 129757137633420)) (node (lf 1071986469458690250) (lf 7010501426313609642016) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3359083))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 12885491752) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769369) (lf 134705745166440) (lf 66526963769369) (lf 66526963769369)) (node (lf 1108019663920054450) (lf 7305766428382346068006) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805715085) (lf 1053967664244621323) (lf 10805715085) (lf 10805715085)) (node (lf 12752076954) (lf 126455380754518) (lf 12752076954) (lf 12752076954)) (node (lf 123709958095064) (lf 6493992585651732906004) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178761) (lf 1071984267011932264) (lf 3178761) (lf 3178761))) (node (node (lf 2214846487) (lf 1080989262411497496) (lf 2214846487) (lf 2214846487)) (node (lf 12027664488512367419458) (lf 1080983764853276744) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 9076843046387410583718) (lf 7305649325995941199894) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342661)) (node (node (lf 125355399856260) (lf 14227783764) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040845519) (lf 9372063002007264231514) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929895) (lf 101165807829024) (lf 62129856929895) (lf 62129856929895)) (lf 3252619))) (node (node (node (lf 106507) (lf 136348502523944) (lf 106507) (lf 106507)) (node (lf 864788446912544912) (lf 119852807929896) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1558295504352788506) (lf 1103509466953613406) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 16712130791) (lf 828759099868315690) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 15033171992) (lf 12013723795) (lf 12013723795)) (node (lf 17114325175) (lf 1026920777310191670) (lf 17114325175) (lf 17114325175)) (node (lf 15504007331) (lf 8781397857995132813332) (lf 15504007331) (lf 15504007331)) (node (lf 3326223) (lf 1071964470836330564) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 16107044904) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 1144046255204073544) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454227497) (lf 891813891356016662) (lf 62129454227497) (lf 62129454227497)) (lf 3424597)) (node (node (lf 8486322024707295297670) (lf 17046683734) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916691) (lf 9150666050922397696102) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735759) (lf 6494001601647080685604) (lf 140203907735759) (lf 140203907735759)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 131950455947288) (lf 548899) (lf 548899)) (node (lf 130303739125925) (lf 131956831289446) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232775721031) (lf 134702523744288) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488242360368) (lf 8560172045895129923620) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 647215) (lf 119852807815179) (lf 647215) (lf 647215)) (node (lf 101717107957927) (lf 1080990361923141672) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 7305658327697637818380) (lf 69825498701911) (lf 69825498701911)) (node (lf 2007261) (lf 8560262124484747264048) (lf 2007261) (lf 2007261))) (node (node (lf 47832447000599) (lf 116561118134296) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624713411) (lf 12885606472) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041038983332) (lf 8560172037099036901396) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227943) (lf 1071978764487606352) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 119858981978166) (lf 1335331) (lf 1335331)) (node (lf 14832722117) (lf 9150666041026793046100) (lf 14832722117) (lf 14832722117)) (node (lf 1925227) (lf 8781650060673777647638) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 1597603) (lf 14227767307) (lf 1597603) (lf 1597603)) (node (lf 3154468903) (lf 126455380754472) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348761) (lf 134701315129382) (lf 53332287348761) (lf 53332287348761)) (node (lf 679987) (lf 792724799251415078) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 123151745466379) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136902151184567) (lf 136352328155256) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 7969669061156398088212) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 1044943977549987910) (lf 3187075) (lf 3187075))) (node (node (lf 2214797333) (lf 123151745466392) (lf 2214797333) (lf 2214797333)) (node (lf 14295802051) (lf 1144037463540351072) (lf 14295802051) (lf 14295802051)) (node (lf 131407277777063) (lf 8560289130689348747284) (lf 131407277777063) (lf 131407277777063)) (lf 3408183)) (node (node (lf 8338730055520019054755) (lf 16644571256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 1144046255204073558) (lf 6376005711) (lf 6376005711)) (node (lf 1071985919098699946) (lf 8191093047033168429088) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3506539))) (node (node (node (lf 13221798021) (lf 11543863336) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 125351037042728) (lf 1450033) (lf 1450033)) (node (lf 136354476007636) (lf 134703328395332) (lf 136354476007636) (lf 136354476007636)) (node (lf 2023543) (lf 7453376409769309945894) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 1080992562489983082) (lf 1543675923) (lf 1543675923)) (node (lf 69823216672815) (lf 1035951071141085280) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913040483) (lf 7305649324896429572116) (lf 6913040483) (lf 6913040483)) (node (lf 3293449) (lf 7969885257028256448574) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 1144040757645852696) (lf 4228112411) (lf 4228112411)) (node (lf 113263053914246) (lf 1144037459110920264) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129454243941) (lf 8560027923010472411158) (lf 62129454243941) (lf 62129454243941)) (lf 3260743)) (node (node (lf 30239724216359) (lf 126458065109076) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396716473473078771728) (lf 8855473106447699329120) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 69826572574799) (lf 8560145022098342395936) (lf 69826572574799) (lf 69826572574799)) (lf 3449251))) (node (node (node (lf 1155211) (lf 11543863382) (lf 1155211) (lf 1155211)) (node (lf 1080969475564863632) (lf 128649974693928) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610245001371) (lf 7305577262904345001996) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577781943) (lf 909828291610361904) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 16107044888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833759) (lf 1144014369366655030) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 7969786154746709934100) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 8560289157077627813956) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 1573036) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 1117009263874195540) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642313) (lf 1044936278686892054) (lf 66528037642313) (lf 66528037642313)) (lf 3359063)) (node (node (lf 3288670245) (lf 128657491050586) (lf 3288670245) (lf 3288670245)) (node (lf 1744981) (lf 9372063014101892137072) (lf 1744981) (lf 1744981)) (node (lf 131407411994799) (lf 7969741127546529169444) (lf 131407411994799) (lf 131407411994799)) (lf 9060401163)))) (node (node (node (node (lf 1204357) (lf 139647037456408) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 136355146301546) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834326425623) (lf 1103473179177041956) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507192074417) (lf 8560181053094384680996) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302673) (lf 126452897726536) (lf 1302673) (lf 1302673)) (node (lf 135802505339063) (lf 1144042956669141032) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451415) (lf 891789697402585100) (lf 69825364451415) (lf 69825364451415)) (node (lf 1720444884563640414) (lf 1044939579503476798) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10256777044239291965458) (lf 123151745351704) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 14161600707) (lf 136352327729224) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 7969885233938512265236) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260715) (lf 8781695132953935151192) (lf 3260715) (lf 3260715))) (node (node (lf 3422871587) (lf 131953610063926) (lf 3422871587) (lf 3422871587)) (node (lf 15906463885) (lf 1080983764853276758) (lf 15906463885) (lf 15906463885)) (node (lf 1630363545428901930) (lf 891813891624452122) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3457381))) (node (node (node (lf 172037) (lf 14630871130) (lf 172037) (lf 172037)) (node (lf 7449468967) (lf 100060390408232) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332425) (lf 1103490772168654896) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007251) (lf 882806693175001126) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 3288473613) (lf 3288473613)) (node (lf 16644513974) (lf 131952938975304) (lf 16644513974) (lf 16644513974)) (node (lf 53332287299617) (lf 828750302298767380) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260675) (lf 118759604551760) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 139646433148952) (lf 1269787) (lf 1269787)) (node (lf 14295801989) (lf 1008922871206674504) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526599) (lf 828750302432985110) (lf 131407143526599) (lf 131407143526599)) (lf 3277119)) (node (node (lf 6778331173) (lf 14630469704) (lf 6778331173) (lf 6778331173)) (node (lf 7449731147) (lf 8855446081551400173658) (lf 7449731147) (lf 7449731147)) (node (lf 15906726061) (lf 828753601639006240) (lf 15906726061) (lf 15906726061)) (lf 3408241))) (node (node (node (lf 4899151877) (lf 9060286504) (lf 4899151877) (lf 4899151877)) (node (lf 11216124826914795094032) (lf 136347495497768) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16644833497) (lf 1103500669249847366) (lf 16644833497) (lf 16644833497)) (node (lf 8121147447) (lf 8560181054193896308774) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 327704) (lf 1812127763) (lf 1812127763)) (node (lf 12953575607) (lf 1080992564973011050) (lf 12953575607) (lf 12953575607)) (node (lf 6913024035) (lf 8560027921910960783380) (lf 6913024035) (lf 6913024035)) (node (lf 3244301) (lf 7969885260326791331908) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 589864) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 1117018059967332424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 7305658333195195957270) (lf 66528037642343) (lf 66528037642343)) (lf 3195211)) (node (node (lf 10847144907794660253730) (lf 139652204838996) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 6107603027) (lf 9372063005305799114848) (lf 6107603027) (lf 6107603027)) (node (lf 110621361578709332567638062) (lf 8191237162221244547104) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3187075))) (node (node (node (lf 1155085) (lf 136350985551883) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 1080983764853276712) (lf 12282388643) (lf 12282388643)) (node (lf 990912328639266970) (lf 675616915288408076) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 206716307161192) (lf 7305766433879904206896) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5704425477) (lf 4832165912) (lf 5704425477) (lf 5704425477)) (node (lf 106115691323553) (lf 8412724203990356328502) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 891813891221798932) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3326231) (lf 999907975236288582) (lf 3326231) (lf 3326231))) (node (node (lf 10625756950164884619280) (lf 14631141466) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12175256455500754599946) (lf 9150566961834990714964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108807456308923179341512744) (lf 7969876227838769135638) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277145)) (node (node (lf 1342097980609806346) (lf 125359358771296) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1531272257522401300) (lf 1103509461450686476) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9372026984762366017710) (lf 828759099465662500) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1138712))))) (node (node (node (node (node (lf 286725) (lf 9060286488) (lf 286725) (lf 286725)) (node (lf 15772016811) (lf 139653010145376) (lf 15772016811) (lf 15772016811)) (node (lf 119311307415701) (lf 1103490770289606676) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 101166076264484) (lf 1974385) (lf 1974385))) (node (node (lf 11611021453) (lf 1008906378532012043) (lf 11611021453) (lf 11611021453)) (node (lf 303125) (lf 1053965465221333032) (lf 303125) (lf 303125)) (node (lf 15101305045) (lf 693631313797922828) (lf 15101305045) (lf 15101305045)) (node (lf 136905775325369) (lf 8781532981377116962864) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 116558232961156) (lf 11543429144) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115624206496) (lf 9150620988537844842550) (lf 106115624206496) (lf 106115624206496)) (node (lf 130307766132933) (lf 1071957876316946452) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211553) (lf 8781623065464292442182) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454609) (lf 16107536496) (lf 123708011454609) (lf 123708011454609)) (node (lf 15772278987) (lf 8855464092651374805076) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803301) (lf 909809593470238742) (lf 136905372803301) (lf 136905372803301)) (lf 3473755))) (node (node (node (lf 1335431) (lf 12214255627) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 100067101294632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777753) (lf 134701180911652) (lf 1777753) (lf 1777753)) (node (lf 132507124957360) (lf 8191327236412815376420) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1695883) (lf 1008922871206674443) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 100067101556790) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699612319) (lf 8781650055176219508748) (lf 140202699612319) (lf 140202699612319)) (node (lf 140203773386943) (lf 999906881764573252) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 100066162565254) (lf 139646433034264) (lf 100066162565254) (lf 100066162565254)) (node (lf 1613893) (lf 136352327729238) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 972858889278717972) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309873)) (node (node (lf 12013838499) (lf 1572950) (lf 12013838499) (lf 12013838499)) (node (lf 129755929673868) (lf 1117015860944044118) (lf 129755929673868) (lf 129755929673868)) (node (lf 131407411962027) (lf 8781623041275036631066) (lf 131407411962027) (lf 131407411962027)) (lf 3424615))) (node (node (node (lf 4630618117) (lf 15435874315) (lf 4630618117) (lf 4630618117)) (node (lf 16040468655) (lf 1053942375476805672) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865689) (lf 16443179088) (lf 66526426865689) (lf 66526426865689)) (node (lf 1859795) (lf 999900283486847014) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 1053965465221333003) (lf 3288604689) (lf 3288604689)) (node (lf 12013887643) (lf 1053958872580833364) (lf 12013887643) (lf 12013887643)) (node (lf 123710025212065) (lf 8560009907512451268628) (lf 123710025212065) (lf 123710025212065)) (node (lf 3514795) (lf 1044953873154637912) (lf 3514795) (lf 3514795))) (node (node (lf 981871590588432522) (lf 1144037459110920216) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 47834058006599) (lf 128649974693960) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394310) (lf 6125057705276382412822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178821)) (node (node (lf 94569074278532) (lf 16107044936) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 9150621008329054142554) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 8560036935707285307424) (lf 15906676909) (lf 15906676909)) (lf 3391859))) (node (node (node (lf 1188989886728896516) (lf 125351036780555) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 132504104607917) (lf 1080980466318344232) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224275530) (lf 134706147213392) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 7986798647) (lf 8560262118987189125158) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 14227767320) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117039) (lf 8855392018564662329398) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789603) (lf 747678907372978196) (lf 15369789603) (lf 15369789603)) (node (lf 3244303) (lf 972885277557784644) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 15301640232) (lf 10671579287) (lf 10671579287)) (node (lf 5436416071) (lf 1080992560946430024) (lf 5436416071) (lf 5436416071)) (node (lf 57731273269289) (lf 7305703369191469744150) (lf 57731273269289) (lf 57731273269289)) (lf 3342673)) (node (node (lf 1035923583015338118) (lf 15704342614) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839151123) (lf 9371999957110039068772) (lf 5839151123) (lf 5839151123)) (node (lf 132507192090831) (lf 972865486348484640) (lf 132507192090831) (lf 132507192090831)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 123151744958475) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 136354743648356) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 134702523662358) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129454063665) (lf 7305793448880598712356) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 253969) (lf 12886007880) (lf 253969) (lf 253969)) (node (lf 11437512784544503578662) (lf 1080989262411497512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 8191093036038052151308) (lf 53332690034775) (lf 53332690034775)) (node (lf 1121531563521802424) (lf 8560181059691454447664) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 30238247673875) (lf 1053942375476805656) (lf 30238247673875) (lf 30238247673875)) (node (lf 5033730115) (lf 9150666024534118629430) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 7305793440084505690132) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195173) (lf 1044953867785797712) (lf 3195173) (lf 3195173))) (node (node (lf 1008911880453079184) (lf 12214403126) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129207314800843) (lf 9371981933915436531796) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355080093924) (lf 8191327228716233981974) (lf 136355080093924) (lf 136355080093924)) (lf 3408225))) (node (node (node (lf 1597579) (lf 1105992) (lf 1597579) (lf 1597579)) (node (lf 3288719399) (lf 11543429160) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 1103475378334548006) (lf 48934106603545) (lf 48934106603545)) (node (lf 974899) (lf 828755801064947750) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 1117009263874179083) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 1116992774689718326) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9371954918371161129118) (lf 828744804740546580) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140203706269886) (lf 108863999836230) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214797335) (lf 1117009263874179096) (lf 2214797335) (lf 2214797335)) (node (lf 46734143692805) (lf 1144034165005467738) (lf 46734143692805) (lf 46734143692805)) (node (lf 128108608643239) (lf 8191327227616722354196) (lf 128108608643239) (lf 128108608643239)) (lf 3506485)) (node (node (lf 15235080355) (lf 15436611686) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 1080990361923141718) (lf 1695823) (lf 1695823)) (node (lf 1071986469458690218) (lf 7231862355198526914592) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3391851))) (node (node (node (lf 13221601413) (lf 16644137080) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 116561118134312) (lf 12819226791) (lf 12819226791)) (node (lf 66526426767385) (lf 134706147819630) (lf 66526426767385) (lf 66526426767385)) (node (lf 2040053) (lf 7305793449980110340134) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 1080989263955099748) (lf 11879456909) (lf 11879456909)) (node (lf 11946770586) (lf 136350985551958) (lf 11946770586) (lf 11946770586)) (node (lf 1013431976714764448) (lf 828752501322055700) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3211529) (lf 7305793463174249873470) (lf 3211529) (lf 3211529))) (node (node (lf 4228128799) (lf 1144039658134208536) (lf 4228128799) (lf 4228128799)) (node (lf 12027736546106405347394) (lf 1144034160575987784) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9076870068535266164902) (lf 738672807629848598) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439)) (node (node (lf 1026915284114751620) (lf 119860995244116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62128917192777) (lf 8486529217773582450784) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574827) (lf 972878685319921696) (lf 69826572574827) (lf 69826572574827)) (lf 3375481))) (node (node (node (lf 221195) (lf 139646432772107) (lf 221195) (lf 221195)) (node (lf 1080969475564880044) (lf 123151745466408) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510733373595) (lf 1103512765488545886) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130743) (lf 1044936280029069354) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 15301640216) (lf 14161207443) (lf 14161207443)) (node (lf 17114325167) (lf 1035927976699150390) (lf 17114325167) (lf 17114325167)) (node (lf 15772442819) (lf 828759098391920660) (lf 15772442819) (lf 15772442819)) (node (lf 3195157) (lf 8191327254005001420868) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 16643981352) (lf 14966579351) (lf 14966579351)) (node (lf 5436416069) (lf 981901273039814740) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 101165136740374) (lf 66527500738633) (lf 66527500738633)) (lf 3473749)) (node (node (lf 2751782949) (lf 123159932829786) (lf 2751782949) (lf 2751782949)) (node (lf 14698569923) (lf 9372063008604333998182) (lf 14698569923) (lf 14698569923)) (node (lf 140203907735727) (lf 828753601907441700) (lf 140203907735727) (lf 140203907735727)) (lf 9059893259)))) (node (node (node (node (lf 9518817198302440800260) (lf 131948911722507) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 130303739125901) (lf 136354877866086) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775720983) (lf 1103490771094913056) (lf 52232775720983) (lf 52232775720983)) (node (lf 1657386792259289136) (lf 891802891542118436) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 9961593105864873607178) (lf 123154362794056) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 101717107957911) (lf 1117019159478976552) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690001951) (lf 101164465651724) (lf 53332690001951) (lf 53332690001951)) (node (lf 1941725) (lf 8781623053369664536624) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856673923090) (lf 116553870278680) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 14161584323) (lf 123158187999304) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 8781532965983954173972) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 1071984262045827152) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 123157516910646) (lf 2617548835) (lf 2617548835)) (node (lf 15906463941) (lf 9372026969911710318676) (lf 15906463941) (lf 15906463941)) (node (lf 61030076604459) (lf 828753601236353050) (lf 61030076604459) (lf 61030076604459)) (lf 3375461))) (node (node (node (lf 7158066364012550996100) (lf 14228217940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228243499) (lf 131952938975272) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882121) (lf 1103509463195516966) (lf 66526426882121) (lf 66526426882121)) (node (lf 1666396739890462770) (lf 7969786164642314584102) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 125351037157387) (lf 1187857) (lf 1187857)) (node (lf 12886417590) (lf 116559775957064) (lf 12886417590) (lf 12886417590)) (node (lf 53332690018385) (lf 8559964871516177481748) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195139) (lf 1071965575314260038) (lf 3195139) (lf 3195139))) (node (node (lf 5972893717) (lf 125351037157400) (lf 5972893717) (lf 5972893717)) (node (lf 15369543875) (lf 1117019164310962278) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288199) (lf 8781650059574266019860) (lf 135805324288199) (lf 135805324288199)) (lf 3424567)) (node (node (lf 1351717) (lf 17047224446) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 1144050653250650198) (lf 7449747535) (lf 7449747535)) (node (lf 16175177963) (lf 8560027928508030550048) (lf 16175177963) (lf 16175177963)) (lf 3285391))) (node (node (node (lf 1237127) (lf 100064618266664) (lf 1237127) (lf 1237127)) (node (lf 62125695688745) (lf 126450682888232) (lf 62125695688745) (lf 62125695688745)) (node (lf 15034163412) (lf 1103500669115629636) (lf 15034163412) (lf 15034163412)) (node (lf 8523817079) (lf 891803991053746214) (lf 8523817079) (lf 8523817079))) (node (node (lf 1812111379) (lf 1144042956669141003) (lf 1812111379) (lf 1812111379)) (node (lf 1432179319744348190) (lf 1080989266438127716) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 7181475939) (lf 738671708118220820) (lf 7181475939) (lf 7181475939)) (node (lf 3326217) (lf 8560181067388035842110) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1409064) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177349128326) (lf 1035953265466703944) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755045) (lf 8781388851895389683734) (lf 66527500755045) (lf 66527500755045)) (lf 3293511)) (node (node (lf 56628540153895) (lf 128657088397396) (lf 56628540153895) (lf 56628540153895)) (node (lf 101553901350691461298454544) (lf 9150621011627589025888) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 69826572574767) (lf 7305793446681575456800) (lf 69826572574767) (lf 69826572574767)) (lf 3473785))) (node (node (node (lf 1269899) (lf 125355869110283) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 131948912230440) (lf 1466419) (lf 1466419)) (node (lf 999920078253867210) (lf 666609716033650700) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1144050661371723958) (lf 101166881570864) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1220629) (lf 16643981336) (lf 1220629) (lf 1220629)) (node (lf 9371810785588483047582) (lf 8265123229802647207990) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1603338648727339076) (lf 8560081965106489327636) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227927) (lf 8781650085962545086532) (lf 3227927) (lf 3227927))) (node (node (lf 53328528793625) (lf 1409096) (lf 53328528793625) (lf 53328528793625)) (node (lf 7047094345) (lf 1144030862041071700) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642281) (lf 1071957876451164182) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)) (node (node (lf 7046766629) (lf 131956025983066) (lf 7046766629) (lf 7046766629)) (node (lf 48933972254741) (lf 134702523580428) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773452495) (lf 8191102056431446442020) (lf 140203773452495) (lf 140203773452495)) (lf 123154362793995)))) (node (node (node (node (lf 1335429) (lf 1138728) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 139653681234026) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 1103478676735262756) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856689) (lf 972867685371740196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1433745) (lf 131950724382792) (lf 1433745) (lf 1433745)) (node (lf 101717107859607) (lf 1117024657037197352) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862875) (lf 7969885229540465754124) (lf 140202833862875) (lf 140202833862875)) (node (lf 1720444884563640382) (lf 891820490707484740) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 100615985488019) (lf 125351037042712) (lf 100615985488019) (lf 100615985488019)) (node (lf 15235342531) (lf 139650862661704) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365639) (lf 8191246162823429537812) (lf 61029808365639) (lf 61029808365639)) (lf 3309867)) (node (node (lf 6644097059) (lf 136351656640566) (lf 6644097059) (lf 6644097059)) (node (lf 14832672909) (lf 1117012562409111638) (lf 14832672909) (lf 14832672909)) (node (lf 1630361895557480490) (lf 101165405175834) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3506533))) (node (node (node (lf 303109) (lf 15033491552) (lf 303109) (lf 303109)) (node (lf 7449600047) (lf 100061329932328) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769429) (lf 134701986218032) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007219) (lf 891813892429758502) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 1053962166686400523) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 116559775973460) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457315920) (lf 7305631310497920057364) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3318163) (lf 122058139484240) (lf 3318163) (lf 3318163))) (node (node (lf 1270031589404983306) (lf 1008926169741606936) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 15369543813) (lf 1053958868151468104) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526567) (lf 7305631311597431685142) (lf 131407143526567) (lf 131407143526567)) (lf 3309887)) (node (node (lf 6778298373) (lf 15033172040) (lf 6778298373) (lf 6778298373)) (node (lf 6375989319) (lf 9150593986731289870426) (lf 6375989319) (lf 6375989319)) (node (lf 16175177957) (lf 7305658338692754096160) (lf 16175177957) (lf 16175177957)) (lf 3457393))) (node (node (node (lf 4899282961) (lf 9328721960) (lf 4899282961) (lf 4899282961)) (node (lf 106114751783085) (lf 139646433034280) (lf 106114751783085) (lf 106114751783085)) (node (lf 136354476007636) (lf 1103509465343000646) (lf 136354476007636) (lf 136354476007636)) (node (lf 8523800679) (lf 972868784883367974) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422740499) (lf 1409048) (lf 3422740499) (lf 3422740499)) (node (lf 12953575599) (lf 1053942375476953142) (lf 12953575599) (lf 12953575599)) (node (lf 7181459491) (lf 8781388850795878055956) (lf 7181459491) (lf 7181459491)) (node (lf 3293453) (lf 8191246189211708604484) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 14227767336) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 1053968763756265544) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 747680006884605974) (lf 62129454243913) (lf 62129454243913)) (lf 3244363)) (node (node (lf 10847144912193109418018) (lf 14630469718) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5704933443) (lf 8855473108646722584676) (lf 5704933443) (lf 5704933443)) (node (lf 110621361578709332299202606) (lf 891800692518862880) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3219847))) (node (node (node (lf 1206973497100812292) (lf 100064618414134) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388627) (lf 1117012562409111592) (lf 12282388627) (lf 12282388627)) (node (lf 999919527894007962) (lf 5903651734897633214476) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 206716307161176) (lf 7969849220534656024624) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10182981044251920580612) (lf 126450682626072) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115288670369) (lf 8486511180285328752694) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603338648727093284) (lf 101165002522644) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408153) (lf 1044943972181082182) (lf 3408153) (lf 3408153))) (node (node (lf 1297089471455674384) (lf 15033794656) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12175328513094792527882) (lf 8412724220483030745172) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108807751488355205487591464) (lf 891795194960723990) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342681)) (node (node (lf 11745468587) (lf 126458870415456) (lf 11745468587) (lf 11745468587)) (node (lf 119311307530437) (lf 1103472078591655956) (lf 119311307530437) (lf 119311307530437)) (node (lf 8855513644349823500462) (lf 7305703376888051138596) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 9060024344))))) (node (node (node (node (node (lf 548869) (lf 9060401176) (lf 548869) (lf 548869)) (node (lf 15771984035) (lf 126459138850916) (lf 15771984035) (lf 15771984035)) (node (lf 121510330671253) (lf 134700107169812) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913489) (lf 972878685588357156) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11610988677) (lf 1026920777309929483) (lf 11610988677) (lf 11610988677)) (node (lf 169328146415636) (lf 1117015860944044072) (lf 169328146415636) (lf 169328146415636)) (node (lf 1843421) (lf 8191048000041778364428) (lf 1843421) (lf 1843421)) (node (lf 136904835801273) (lf 891809488611885104) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 116558232961156) (lf 125355869110296) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115221553312) (lf 9371981917422762115126) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108474179749) (lf 7305766418486741418004) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244321) (lf 8781650087062056714310) (lf 3244321) (lf 3244321))) (node (node (lf 105563922088080) (lf 16644407416) (lf 105563922088080) (lf 105563922088080)) (node (lf 14698504387) (lf 9150611997831264501844) (lf 14698504387) (lf 14698504387)) (node (lf 1117024664621465828) (lf 972859988790345750) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490139))) (node (node (node (lf 1597575) (lf 1572999) (lf 1597575) (lf 1597575)) (node (lf 1062946280693858444) (lf 12886310952) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348821) (lf 1103503965503078436) (lf 53332287348821) (lf 53332287348821)) (node (lf 132506990739632) (lf 8560289139485441769508) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1302663) (lf 1026937269984591883) (lf 1302663) (lf 1302663)) (node (lf 7010591510958326464662) (lf 1008906383632629814) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144037465621479630) (lf 5903633724897170210836) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 140204243271902) (lf 1044942878038360132) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 819742003734659206) (lf 116554004594712) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734143692867) (lf 139650862661718) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798886) (lf 999880487445594132) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375413)) (node (node (lf 15235063971) (lf 14631305306) (lf 15235063971) (lf 15235063971)) (node (lf 129757137682572) (lf 1144037459110920278) (lf 129757137682572) (lf 129757137682572)) (node (lf 131407411765419) (lf 6125057710773940551712) (lf 131407411765419) (lf 131407411765419)) (lf 3457383))) (node (node (node (lf 4630683653) (lf 15704342539) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 1080963973643681832) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 134704671424600) (lf 66526963769417) (lf 66526963769417)) (node (lf 1859763) (lf 1044936279760633894) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 1117015860944044043) (lf 5436088337) (lf 5436088337)) (node (lf 12752142506) (lf 1117009267364134996) (lf 12752142506) (lf 12752142506)) (node (lf 123710025179297) (lf 8781370836397368541204) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 1071975470918910040) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1035953265466703896) (lf 1302559) (lf 1302559)) (node (lf 56630151028807) (lf 136347495612488) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870068535266394278) (lf 6493992586751244533782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195205)) (node (node (lf 125355869642914) (lf 16643981384) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972615) (lf 9371981937213971415130) (lf 14966972615) (lf 14966972615)) (node (lf 1941677) (lf 7305703374689027883040) (lf 1941677) (lf 1941677)) (lf 3424627))) (node (node (node (lf 1188989886728962064) (lf 131950455947304) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 132503030833297) (lf 1117009263874179112) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275482) (lf 1103503968992739416) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 7986667575) (lf 8560289140584953397286) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 704536) (lf 14161191059) (lf 14161191059)) (node (lf 140200686117023) (lf 981884780365398070) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772475619) (lf 7969741118750436147220) (lf 15772475619) (lf 15772475619)) (node (lf 3260687) (lf 999906875724660804) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 15435874344) (lf 12819095707) (lf 12819095707)) (node (lf 5973286983) (lf 1144042956669141064) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642341) (lf 792716003158392854) (lf 66528037642341) (lf 66528037642341)) (lf 3375445)) (node (node (lf 1035927981061849222) (lf 16107044950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698586323) (lf 9150666049822886068324) (lf 14698586323) (lf 14698586323)) (node (lf 132507192090799) (lf 1044923081460154400) (lf 132507192090799) (lf 132507192090799)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 125353386082328) (lf 286739) (lf 286739)) (node (lf 130304007577771) (lf 139653278580836) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002017000365523092) (lf 1103489670912180246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792662138960) (lf 882795692287361060) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647179) (lf 12885491723) (lf 647179) (lf 647179)) (node (lf 11437512784544503578646) (lf 1117018059967332392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034767) (lf 8781388846397831544844) (lf 53332690034767) (lf 53332690034767)) (node (lf 1121530463204868280) (lf 972874282441506864) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 30238650343447) (lf 1080963973643681816) (lf 30238650343447) (lf 30238650343447)) (node (lf 5033746499) (lf 9372026953419035902006) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 882786896194338836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162407) (lf 1071975465952673872) (lf 3162407) (lf 3162407))) (node (node (lf 1008911880453079184) (lf 116560447045686) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 129207314768067) (lf 8855491114249139077204) (lf 129207314768067) (lf 129207314768067)) (node (lf 136355549880550) (lf 8781623039076013375510) (lf 136355549880550) (lf 136355549880550)) (lf 3440993))) (node (node (node (lf 1335443) (lf 1138760) (lf 1335443) (lf 1335443)) (node (lf 4228259887) (lf 123156845821992) (lf 4228259887) (lf 4228259887)) (node (lf 53332287348809) (lf 1103478676869480486) (lf 53332287348809) (lf 53332287348809)) (node (lf 811091) (lf 828759099599880230) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 1144030862041055243) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651826838) (lf 116561118855252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144037465621381278) (lf 7305586274501646270484) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 1148553160883421374) (lf 972886383511928902) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 48930482233367) (lf 1144030862041055256) (lf 48930482233367) (lf 48930482233367)) (node (lf 11953868501719538221060) (lf 1035951072483262560) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805726957799) (lf 8560262109091584475156) (lf 135805726957799) (lf 135805726957799)) (lf 3522869)) (node (node (lf 12013887651) (lf 15705047146) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 1117019159478976598) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469458493610) (lf 7305649331493499338784) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3441003))) (node (node (node (lf 11074183301) (lf 17046683659) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 125357211287592) (lf 16040452263) (lf 16040452263)) (node (lf 103971162662587912732344344) (lf 1103509464806129726) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2007269) (lf 882796791798988838) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 1144039658134208523) (lf 11879587985) (lf 11879587985)) (node (lf 104465551409306) (lf 1035947772606201946) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709958095008) (lf 7010501419716539875348) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227913) (lf 7969876249829001691198) (lf 3227913) (lf 3227913))) (node (node (lf 6375612447) (lf 1053968763756265496) (lf 6375612447) (lf 6375612447)) (node (lf 12027736550504854519879) (lf 1053965465221333064) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 9076870067985174806694) (lf 7969732112650693017622) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211591)) (node (node (lf 125355869642884) (lf 123159530176596) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396644407632502259728) (lf 9150612004428334268512) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 69826572574823) (lf 1044936279357980704) (lf 69826572574823) (lf 69826572574823)) (lf 3408249))) (node (node (node (lf 352267) (lf 11543830600) (lf 352267) (lf 352267)) (node (lf 1080961229026328720) (lf 125351037157416) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066955) (lf 1103512766159634536) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114783975) (lf 7305793452179133595690) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 15435874328) (lf 12013756563) (lf 12013756563)) (node (lf 17114325151) (lf 1080963973643943990) (lf 17114325151) (lf 17114325151)) (node (lf 15772442787) (lf 7305703368091958116372) (lf 15772442787) (lf 15772442787)) (node (lf 3227925) (lf 8560262135479863541828) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 17046683688) (lf 14966841503) (lf 14966841503)) (node (lf 5973286981) (lf 1008922871206690900) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 972878684648833046) (lf 66527500738601) (lf 66527500738601)) (lf 3490133)) (node (node (lf 3288670247) (lf 125358956118106) (lf 3288670247) (lf 3288670247)) (node (lf 14698569875) (lf 9150666053121420951658) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485287) (lf 7305658340891777351716) (lf 140203773485287) (lf 140203773485287)) (lf 9060024331)))) (node (node (node (node (lf 1106053) (lf 136348502523928) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 139653412798566) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 1103500666699710496) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107241) (lf 7969885242734605287460) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187979) (lf 123151745351691) (lf 1187979) (lf 1187979)) (node (lf 105015777091751) (lf 1144040757645852712) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701903) (lf 1044936278015803404) (lf 69825498701903) (lf 69825498701903)) (node (lf 16376496348) (lf 891817192172601406) (lf 16376496348) (lf 16376496348))) (node (node (lf 10256777031044749778962) (lf 5771952152) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 15235326147) (lf 125357211287624) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616135) (lf 7453376399873705295892) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309863) (lf 8560289168072744091736) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 125356540198966) (lf 2885984291) (lf 2885984291)) (node (lf 13624713357) (lf 1026940568519524438) (lf 13624713357) (lf 13624713357)) (node (lf 1630363545429098570) (lf 7969786158045244817434) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391845))) (node (node (node (lf 1089541) (lf 704523) (lf 1089541) (lf 1089541)) (node (lf 7449468971) (lf 136350985551912) (lf 7449468971) (lf 7449468971)) (node (lf 48934106505241) (lf 1103478677137915946) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023669) (lf 8560081975002093977638) (lf 2023669) (lf 2023669))) (node (node (lf 139277) (lf 126452897726550) (lf 139277) (lf 139277)) (node (lf 136352328261814) (lf 11543429192) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 7969687075554907602964) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227907) (lf 111063023091786) (lf 3227907) (lf 3227907))) (node (node (lf 5972959257) (lf 126450683002904) (lf 5972959257) (lf 5972959257)) (node (lf 125908377182403) (lf 1144040762075234406) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288167) (lf 8781695095570539806740) (lf 135805324288167) (lf 135805324288167)) (lf 3522871)) (node (node (lf 2751766563) (lf 14227767368) (lf 2751766563) (lf 2751766563)) (node (lf 5302214727) (lf 8412724223781565628506) (lf 5302214727) (lf 5302214727)) (node (lf 15906726117) (lf 8781388857392947822624) (lf 15906726117) (lf 15906726117)) (lf 3309935))) (node (node (node (lf 1368199) (lf 100059182333963) (lf 1368199) (lf 1368199)) (node (lf 62125695639569) (lf 128649974579240) (lf 62125695639569) (lf 62125695639569)) (node (lf 136354476007636) (lf 1103509465208782916) (lf 136354476007636) (lf 136354476007636)) (node (lf 8121147495) (lf 7969885243834116915238) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 1117024658043895920) (lf 3422724115) (lf 3422724115)) (node (lf 1432213954964668462) (lf 1117018063457157220) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 7181492323) (lf 7969732111551181389844) (lf 7181492323) (lf 7181492323)) (node (lf 3178765) (lf 972881979022901310) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 12214255656) (lf 4228112407) (lf 4228112407)) (node (lf 126457193447558) (lf 1053967664244621384) (lf 126457193447558) (lf 126457193447558)) (node (lf 57731273498697) (lf 6494001593950499291158) (lf 57731273498697) (lf 57731273498697)) (lf 3342663)) (node (node (lf 56628540137507) (lf 131955623329876) (lf 56628540137507) (lf 56628540137507)) (node (lf 1728595) (lf 9371981940512506298464) (lf 1728595) (lf 1728595)) (node (lf 69826438324327) (lf 882793493264105504) (lf 69826438324327) (lf 69826438324327)) (lf 3506553))) (node (node (node (lf 1400971) (lf 128654404042763) (lf 1400971) (lf 1400971)) (node (lf 450611) (lf 136347495612456) (lf 450611) (lf 450611)) (node (lf 999920078253867162) (lf 7969660049559096819724) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2039929) (lf 1044936280431722544) (lf 2039929) (lf 2039929))) (node (node (lf 5704425491) (lf 17046683672) (lf 5704425491) (lf 5704425491)) (node (lf 106115691389105) (lf 8412697182392592056374) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603338648727339044) (lf 8781442893991406600212) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277079) (lf 7969903275824812474438) (lf 3277079) (lf 3277079))) (node (node (lf 53328528744465) (lf 14228488276) (lf 53328528744465) (lf 53328528744465)) (node (lf 7047159881) (lf 8634058127770183745620) (lf 7047159881) (lf 7047159881)) (node (lf 62129453998121) (lf 7305793441184017317910) (lf 62129453998121) (lf 62129453998121)) (lf 3490135)) (node (node (lf 7046832169) (lf 136354072559706) (lf 7046832169) (lf 7046832169)) (node (lf 1531272257522516036) (lf 1103490769752735756) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140203773452463) (lf 8560036937906308562980) (lf 140203773452463) (lf 140203773452463)) (lf 1105944)))) (node (node (node (node (lf 1597573) (lf 1409159) (lf 1597573) (lf 1597573)) (node (lf 792728653582860428) (lf 136355548954736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 65426780905495) (lf 134702523777060) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 999889283538616356) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1695889) (lf 139646433034251) (lf 1695889) (lf 1695889)) (node (lf 105015642841255) (lf 1144046255204073512) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862863) (lf 972854491232206860) (lf 140202833862863) (lf 140202833862863)) (node (lf 1720444884563509310) (lf 909834889216999492) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 819742003734659206) (lf 126450682888216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161633475) (lf 1080980471687282772) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 8560181044298291658772) (lf 56631493189671) (lf 56631493189671)) (lf 3178801)) (node (node (lf 3422904355) (lf 139650191573046) (lf 3422904355) (lf 3422904355)) (node (lf 15906414733) (lf 1026943867054456918) (lf 15906414733) (lf 15906414733)) (node (lf 13355938164155175485482) (lf 882790194729222170) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3539301))) (node (node (node (lf 565253) (lf 15033171979) (lf 565253) (lf 565253)) (node (lf 11879702699) (lf 1008906378532012072) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332377) (lf 1103509463866605616) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023651) (lf 909828290939273254) (lf 2023651) (lf 2023651))) (node (node (lf 270353) (lf 1080983764853276683) (lf 270353) (lf 270353)) (node (lf 12819259563) (lf 1008922876307046484) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457315872) (lf 720657309608706068) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3350935) (lf 127555697705040) (lf 3350935) (lf 3350935))) (node (node (lf 10671579283) (lf 1144034160575987736) (lf 10671579283) (lf 10671579283)) (node (lf 125908377182341) (lf 1080980466318344264) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 720658409120333846) (lf 135805726941383) (lf 135805726941383)) (lf 3326271)) (node (node (lf 10773348921001831055364) (lf 15301640264) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7449862223) (lf 8855464095949909688410) (lf 7449862223) (lf 7449862223)) (node (lf 1974509) (lf 747685504442744864) (lf 1974509) (lf 1974509)) (lf 3482023))) (node (node (node (lf 4899282969) (lf 9060401192) (lf 4899282969) (lf 4899282969)) (node (lf 132503030849709) (lf 116554004594728) (lf 132503030849709) (lf 132503030849709)) (node (lf 1794139) (lf 1103512763877933126) (lf 1794139) (lf 1794139)) (node (lf 8523800663) (lf 1044926379995037734) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570224147) (lf 12214255640) (lf 5570224147) (lf 5570224147)) (node (lf 12953575583) (lf 1080963973643829302) (lf 12953575583) (lf 12953575583)) (node (lf 15504023779) (lf 6494001592850987663380) (lf 15504023779) (lf 15504023779)) (node (lf 3326221) (lf 8560181070686570725444) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 704552) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 1080990361923141704) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454243881) (lf 7969741119849947774998) (lf 62129454243881) (lf 62129454243881)) (lf 3178833)) (node (node (lf 127005875298467) (lf 15033172054) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704933395) (lf 9150621013826612281444) (lf 5704933395) (lf 5704933395)) (node (lf 110621361574202983892762670) (lf 7969885240535582031904) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3416479))) (node (node (node (lf 1206973497100812292) (lf 100064618528822) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1466531) (lf 1144034160575987752) (lf 1466531) (lf 1466531)) (node (lf 15101305051) (lf 6125012663782550487052) (lf 15101305051) (lf 15101305051)) (node (lf 206716307046488) (lf 7305793455477668479024) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10000416900) (lf 131948911853592) (lf 10000416900) (lf 10000416900)) (node (lf 869299194036617376) (lf 8855446061760190873654) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108474425541) (lf 972878684514615316) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162395) (lf 1071965570347958342) (lf 3162395) (lf 3162395))) (node (node (lf 10625756950164884619280) (lf 15302230116) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12175328519692063694858) (lf 8634085149367948017748) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132506789404901) (lf 7969885235038023893014) (lf 132506789404901) (lf 132506789404901)) (lf 3359067)) (node (node (lf 129204361732267) (lf 128657893703776) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311307530389) (lf 1103473178103300116) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762365821102) (lf 7969786163542802956324) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 11543830552))))))
set_option maxRecDepth 524288 in
private def p26509 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc7bc450d8c9e14320f1c05703c507ae02b81ea83cf015c0f341e580ae07920f4c05703d1082603b82088d131934344440b8ca2102a092c0550249049e02a8126811301cc044412380aa048a090c0550241142e327850a8a27193c289450f8c9e143a288c64f0a2110463288410881b194420644098ca21022207c651081d1a2e326868a8d1b19343464b8180ea2e020a2c07502890d5e02c835686b301641ac4f858cd63e127a8c3191ea13c7e02b8f1e8e2b015438a502f80da035409e502d89da00d238fc0c10e3d40ae2da8626a053170c34b411f80aa057c08f50278b8e0e82812c04901fd408e0b184c703110d6e02c835aa043100c084501f8b76088a80ec5e30d591cf63c4873c8dff1f6c37f407d80d602ec021807ca037034c0948114a03306ec79a46e78496180a04ac6e70129405e30583d0a02b1d34365501380e21afc80247a38e2e1e8a7d7c2331f5d1d6e3ee875aa02301dc11f80b2a01f017c49f500d84ce02ca805c0cf03113f1604a8fc5022d0e4603c839095332a4c54c85d7153d40261b683ce8df30a2c37c5007813e09c2040c039010140161d7830f06ca0d3235cc0c1077a146c35c46e58dca0252801c75f07a11b9637290018d9e0192375c6eb01293ffe20284549f97101422e4f39825a045a3efc4b91e711f1636787628d7307dc1b486b88dc31b8404a41cf839e076a38bc7df0f8a18d236ec6dd0e2d3ede0f6803d00c11cee36787228df31be43c4871703b2003c0028fb68df31b4c37c8fca85b31a6416c47018f6a1cea37ac6f50e013ee600a80951f721ad238ec7890e393ff602a816d02411d263e587489ff7068c11147578e821d5a7fcc04b04223fde0d181c48dc71b8c04a4f39812a0f5479c86e09feb091430f426b819a09aa7dec1a11f793f560278fd49fe719dc15d4ff180aa05ac08f4fef816e01f40318fed8d9e1b6a7f5c48d17a13e9602b8fa49fd30f6c1fb41fb80de07ea7f3c26503893f963b287410dbd1b763c486dc8eab01cc06682170ea91af635e876491e323c407c89d49fc709040f147e187b611143f046c58d8a1dba7d2c2411f493f863c784be9fbf195433d47818fbe1e027eec4bf0f1e19f23e8c7d30fa11ba637480949fb71ddc3c987ea8ed31f7c3b44fd98cbe124c34f4fd781963ea27eac1a103890a6602a816b05311c4e3e587129fa71c1c367c7cb0d9d1c7e0f7871e823702547e2811a9fa30c4c1d5471f8076018236cc7dd0db1096e38f825a9f6b18d47da87948eab012c044470f812a01fc37087db0dad1afe3ab86bd812a1afc37546b38e1e1c5c35986bd0d961d547e847518dca025235cc0950dc21b9435986b90d961d447e8cfc100c93f3e3e587509f9b06640ed4fcb80c2000c08a4fc980fa096436c87dd0e413f1e7e280949f873f0c04a46f58f961bd27e2c6f50f961b927e1c6e71eae0452392c6bd0e493f06003834c9f5301cc7d446f18fb61bc27dfc03d017e04b47d5c061012a3eac3654fbd849a015c14b81e29f771f6c387474d8fb61d327dcc7dd0dc51c56070811e8def1bdc3da87149f6f045403086f10fb61b2a376c7dd0dd93ed63f187c29e9f01e47a74fb38d7a1c5a7d8c7e50f5b1f7c3d642998532047a0e7c717012a1af437441c7838e00740e74faf833207627d6c2590e3f025438f8fab8fb61b827d4c04901113e9e02b824d1f4b06840f147bd880a0412361c6c30f793e8e32a869d1e533ca433c4fa1803e00cc0e24f2b8caa3caa7b9c5e90d511cde22383cd0ae63dca363c6c70e6d06b60d581ad0c951f861fc876f0cfa1b1636287d68d931b243f04f9f8caa1a7a394c7df0e511b2636487cd0cf93e76336864d05661a327c2c64d1f093e6e32a867c9f333d4c01a4f978ed60fe27cac6610d3d1cc63f187309f2712f43b487df0f193e461ed83f89f1f120c34b4f8d885e0d247824f8b82260a3a3e3c7c70c691dae3e9876a9f1319a4354477f8fc61dfa7c3c77f0fc61f327c2c5830d111b063608735051d3e0e31a87830fa61f1a3b9c7e30ee53e0616482cb04fe08227bfc26904c202ca7bec02f006213c20d8c1b1049608227bdc6670866044c2114f79848e08227bbc4890b860ce41d04f758b72120c1c583a09ee719e47b8c4bd0f1f1f443e9878e9edf15d45144f6d88523dae1ec83f69ed306940d182cc9ecf0b241668077034609241044f6585c20b227b1c0e501fd3d8603c83c106320e427afc0e101fd3d7607f802f03953d6e0b684a89eb3027c057818886a701641a94f578f6a1bda295c52b0a6a192a7aac0a5015600d27a9c1a5034e192a7a8c05907820d4a7a7c3c307213d3633484a69e971a1c22e4f498c3e189c1228f47879602ca7a2c487074d3d0e0b184a88323121c1d5418b8322026c0c54f418b8e1a5a347c64d0d1d3cfe32686690d193cf62c8858b0cd61a3279dc0cf05fa09c279cc7db0ebd3cde12286008957058c0c484c50d2d0d5602c831106a9129e25580af094d3cd633d84f71e671f3c3cbc7df0f2d3cc631d8f2f8b8e3cb624386969e5719ec34e8f298f9a3c9e3f187e09e4b196421c867c970303c40a24b7196e22e042158ba296e310c421e8b709e4715e4223867e9e43196c33e43eb87d20fac01a4f1f8352091c0f54b15891a0f842324b13962610c421a8b1496272c4c2238b209e3b2c94598842f1635) (q (ReplayFast.packedGroup 6 0x172c26b87a2a2ef38ec1b08e3ca2eb38b471f85951c9145ce3948286a06301e4039802d003240c41d14f738cde3dca8b8c66b0d1545be01581e2a2c7121c8b1516d80f201dc81e8073005a00642dc916ca2c716fc8b1516d86820ea28b5c073003201dc01581cb044945a603980770446087c2e287d8a2cf01cc03b826522ad459634a82228bbb17743c486e8a2c701e403983a6a2c3135427b515f8aea19ea8aec56b09ed456621f8f90906b01e403a848122b11fee3fd80f910693e2e3338f8aa2b70f6421683f8a2b30f9c23d45298a52192a8abc5c104451f6600c802b03951b1e32d86c68d831b043f346c7851e19f436387d8a2ab028c04b826ea2a7091c0d481e4a2a309048a546298c5218bc210514f962a10c424687810f1a12fa8a6c06f04561ba28a5c1a103c9452626384aea28f065435843b980e20ee43704ddb83ee391a6eccdd9096a12ec6ed4dd99dda12e46ec51458cba1a728a1c0cf02c202ca8a0c487072a1a5a89fc0cf227b058c059513b9d460db475d513999fa0db467c513787920d6289ac23f041209bc2da85aaa2670bf417c8e7aa26315b42b38b5e89fb159c27e912f9e6619ea896c4d509f544ae8528598a2531844893c6c30fa944961e486a6a24708b41188ceaa243036c09e86f5026233ca6bdc37306da35ea37ac12b0de9447e0278104a23b1f141e8511b816e020288cc077049202ca88bc5b90b59445612681e2a2271ad436646f581a604f60a8813d0dea045a888c5070395443e274910d8ce6192a885c2630b8e44260428222a20f170c2884fc782ca03a4093431987820c6208cc14b1f8e0462882c59922070b440fc82c684e71e1c3f587850f6217342cb86290d3509b6139809d04d9440616d90ff84f20b1a850c2d1214143f626984f68f431e843ca50fb897e43e63c887eaa1ef121420441038212006c08150f58b9a1a72879c6450a1543c61f3840886330c641ad50ef8b8a1a5a876c64d1e8143ae27a90e98eb21eba873c5bd0c4d4396344863f0a19438e24884bea1c312041f3840aa1bf1da43cb84f50c5e0fda86ec3e7081d436e3278696a1b3111c33e50d78f62167286ac3390a21434e10182cca1a317342cd50cf89c216aa866c63d0d2d432e241838b08e94326272803488d3124423450c78fae19f27cbc06d00e242641ed8f970f0543163a38760a187120c814c64f2051430627284e3006942fe1f38474a17b01c4037859aa01b097c80650bb8c6e1a5a85cc5ed01653c863e88f20a16f16dc34b50b584ca0c12859c2030b5942c610182c6a15f099431150ad83460822855c07100de426a854c2e10d561aa4163824b079617f2853c679214b1f443d750a3a13e1e0a850c1730605427e3e8867ca13b0b84354509b89aa167284cc3db08d5002e3a8800b03b5425e03980cb0165425600d81c4a127120c23d509186220d4a3d1c7a30a4d410e8218178a11f0e441898190a11b013c0e55015869a405403247b78f6e1bc436b508b8c9e072a844c03f018207dc1b88064a10f139c2d55085808a1c3a841c03f06c20d3480a8062a1034204744836f1cfd42061b083671d0541fe03a849f093a02cc83ec023028941ee2388b80a0f3055c1458114a0ef0c4481b5075817a011403f503d8b6e40f2839c03d00c940b6277902ca0e300c407280e706b614ee29d853f0c9541be7eb804904360424836c48920d7194434b431d863a0c6c3254faf890e0e8237bc28b01a63ebc37b8114a0d317ac35350679ed2072a75cc3b507623ae4755853106b541961d986e0a0c700e41b6806320c33fb403f505f8b7216c282ec4e10a15416e2da85e30b5d4166122861b04dd415e10c8696a0ab16fc34b505385ea414613c82cca09f0b7c0594f4782de3d1a826c6010bfe412e27385b0a0930c2c1a550478bca02ca822c12100620d4a821c07f0e0b1b643825041862a0d0281ac3cb20693d1e1288f46a07f0f1c1ac503d89c216c281dc4e70a9540e62da85b0a06f0f1c1a950358d4a4022819c489081540c61a085c31e8900567ab8014a0370e7c34b50138c9a1a5a801c6e1200540261288600843b087434b4fef89121a5a7e4c3c906a93efe185834c9ebb134c79a4f398ebe0f3a78ec5b90d2d2c4e28383408fc71ddc31a47dd86220d0218bc48703190c5618b83150c951f6e0aa86e0855f1e4425e40438176010c3e942a7854e190c157471b8e361c0416a47d380d63f22387c06b0e1d1ae611686b88f970edc80947c982963efa3e3c0c320111f0e0358fee8f7f013c7ae47b996263c723dbc14b20351ed60a58f38810301ac04047a5809e071209ec06d02790df6038837c86f701c41bd437f80e20dfa03fc06b00fd1e663e987c68f271f4c3d247758fa61dd239ac7d30e691d663e987988d6f1f2c35b46ef8f961bba370c7db0dc11ac63ed86b08e871f6c3ac472f8e861cba3c8c7930f211e1e3c987868eef1e4c3bb476f8f261dba3d8c7bf0f611e9e3df87a68f371efc3cd46bb8fc61aea3d5c7e30f551e863f187a08e831d043dc477d8e821df23b2c7410ec91d2e3a0874a8f131e243db47a98f121ea23bdc7b50ef51c263da87088d6b1f7435a47478fba1d1a386c7dd0e1918d63e486348d771f0c31a40158d76005235bc6b700291ad635a80148d631ac400a502f829240ba7f1c0571fc506c603b81b09ef3) (ReplayFast.packedGroup 6 0x216633682b30d1521563c5885510220d9402c805506ea017c8ea8d8290231e2c345885906ca204242ac80110fa115402a8e330c9a02ac05480a70132015c00b802510b621546ac8d611ac612a40fb81f50902355c6a28e7504de43bc0e5485580aa005c012885b03aa226c33591cb1132072c0dd81f11aa5200602a88c3100221547ce8d4f0d12201443e88591122044c6c64d4f9bce21547ce880111861e2c02b8055100a21f46a7887f1c66357a6a7cde710aa230c02b8017004a37c40e58d4f1b8237cc17e81f31c69353e0f681ef1a9e0bf46ff4de79002216a441c0f907f52156446880191861e2c8418de710b21a244418f9d00b2015c02a8365237635fc72b82f910023b4c02f828b10a9220e053809900b2015c00b8025031e0d944688e570ffa22240f68585110546ee02c805706ca234472b880191123e14400508380b20d9478048d180b201541b28d7f025a377a444c80b079a204a433c58510b60f3443348838396385a43fc5810b0a21fc44183cd111207544684d8984ee362282bc4171a8936c61859082916f016402b88b19bde07cc7184895912a109c21d8890912b225421488b090ff16048e8478b90fe22dc3c58db1118621643fe80a90132005c012905703da07bc3448e1d1d1e072c2c28270a0af015c72e4db1814e21fc04c818f0f16230c6f28055025a361a6a7c0551a9e04b46d84e9983de04d46654dc180ae01546af812d1b8121fe3c5805710fe230c72e4d8989a643f43328fb490ff21fc461c8c31b1222c422488909b1310cc21b88949187202c402842f100d220e44181d51185216605580a710b121fe43f88b70f1601546c382b30156029c00b8025095e46ec33481ef03da1a247478e1d05fa072c6f28581025a200245bc78b1e16015445b8d8890031ff482b8800916f22dc098880b085e201245bc80710be017c448487f8f16379c02a805900ae3b0c7588d711c8a105c346866b0cda22dc43f81d510bd379e05580a71bcd37c605580a700aa37c40988de71ae137c605580a71d86379e34688598cd212ba3c5c8591bce1e2a65dccbb025a04cc6564cbb997604ac69d4de98046005c0824de78156029c2574d91825635b23c5c78b014e026402a8ebd0d0e1a146c8818f056636246f391ba9b231e2c75e86871b21370e20186969b23015c02a8dc31b2235826e1c059025a370c6f48de106d2216a6c8c05900aa36446c0836903e2216a3c5c78b0d0e216405580a7095e3af2408c0591d611e2e42c84251016206c3c588111002200c74c82d11be13a66053809903120c0a6f8c2af1f292046336868a8f17202c42c881b084a005c01286851be21e2c40081cb1d32472c408865d23b30abc34f478b903647643308017004a072c0e291cb0b8a204425e878b1e4e1a6c2e485cf0c42204a8ecc6610512016402b84bd0f163c9c34d85c90a9a204473a85cf102537c66f887fc855f0abc3f54e9980ae01541688e989ba70a2c6e951d3825a04cc6584dcb80b2015c2f4854c90b3372c343805900aa216415991d310b646ec6be83691b15475e8e58340a3ab0acc8dd51d39b961a1c42c82b30cd2379c8e94e33822622426f3c017004a37c40e591cb00ae015402f887d1136075472f8d5d03ee04b471982fd1bcd474e3348057002e009440288011be2072c8e791cb1cbe415e0ea881090b3415c42c51cf80b2015c1b481f11ca9415e446805f1005370e02b8dc303e237a27f3c2e1060933d667a81f119bd3a6613c82b09bcf015c6df81f11bcd39d600b80251fce0ad26f8c0571cea07d40f88df09ceb015c72f81ed1c41372e74c86690d16193482b85830b0a372a6e4c05900aa35ac0968dc89b97029c04c80591d5a39d40c78dcb237b20444028349100d39d602b8e4100aa35b400b8025237a46ec0f781ed1cea381413281c8a0af02ac05480a70132015c02a8ebd1ada39048e784a9237a12048dd81ef03da39d4702905704dd46ee3fe885f0226215274cc05700aa474c74c91bb239d474e334868b00b2015c0138017004a16141a081cb1d5a39047508e0506c207b442d4dfb83de07b46fd51d190fa075444d4e9980ae01546b68e41239e0b8474c828b1002215402f887ca39f015c72080a9014e02640c782711b9639d48e6c1ef0ff9372e02a8d6d025a372a8e5c05900ae472626f854aa38f01640f68e02a38b01640f78e70a387005c8e0c025039546fe2c281caa37b015c02a91bb85c60a9a8dcc5c71f1d16a62d385a90a89073e11681ce8d671acc0ed51b78c8a19240d951b584f20b228d9c165024146c6185835f069546be1e79001a0021d8a8d6c3c906b546ae2f884e70a8946a604f809d0d4a180a8d3c70302f1469633886a8a34706b40f142d982b608f416c51a182b21ba28cfc2f9058d46760658088a33706142675199a12e423a8cbc7b10f09465647680f913a1464e02b81e5005602ca8c8c7cf0f2e13d28c7c5e90cde1a9a3b8c6570cf113ee19583fb0eda1dc43cd872f09f646363188286a3170cac8c4c4d509e9461e33882e30d5546160b0911884e71244139862f0c56165c7d8cfb10d3509ce248827322f91cb60dd82870e561cb43cd876f09ee18bc1fc51838caa19e28c0c32b21bd45fe1c583a8a1d7173426a90eb0b2d45f62488464a2f7172c26b8596a09701e403b904aa2f33aa41b08eb48f47))) (q (q (ReplayFast.packedGroup 6 0x1fce245805700aa0d9c1b28e5d1b0e3a3c3f984cb10d51fce1de8159083a1fcc001c0c103de08b43708fc50d96000c03048c383de217a08cc1190fff01643ff8d1b06e634623ffc36706ca349208cc11900b21336266836706ca3aea266ceaf06e63ab208cc1190335106e20d8edb06ee3b7a20dc36f06e23c0a08cc41b02310f8e1b0836906ce3bba0c7cc5906da314208cc48b0d2e063c2668119068f16fc29141dd86ce077208cc2f7068e0ef402b805506ca0d9c6f28e5d1b0e3b5c05f812d083a1fcc08c434780b213e406f8f9d118646ec77c41dd86ca0da4786418f814e026417e84cb031d066e05483e303361ffc1b2836106ce1dcc24381dd1d76134482a8f3a83bb1ffc0ee819b068d1dce3098c54868f0d9c1b4836106ca015c02a80251e1a39746308ee51b0e3a3c34b8e33018207bc70e803d0b8e0e7c64f8773068d1ffe0ee83e30336016402a802509f221bc3ff836f06e63b646be8e330262358470a47ff90de016427c80a900aa00947578d7f1df2316c1b680c31db6121c71984d11c2e00f434b85bf1e763a248a085c7073e08b477b8c9d075e1ffa6a2c2331f99324e01c870e91af2024060805900ae37bc649803d10e302047f680609013094c0f788b68df3055c37c47ff8e1e1dce3ff811110e118b62e08696868f08b40ca870f00fe0d1c36d871303b518a633486888c2f17bc3544613804e005c328864f0681148e054809904e1106e01180170ca204120cec6870b8616fc2c8419b884a0f8c0ee805900ae01540cd836d06e20d846f484511df639546be84c71bba02fc096814b102e201c32c86790f9e1f343948f270ee618b421083e11012127440d869f04721be40f68286833707741f185231a8a131c6e084c311ae10946f4865108a210144038697102e19643f680bf00b2015c02a86291db235e4727836906920d1420d8ee90cf21f543e686c30336067411d822d1dd6184c30b88128c5319641b283750cf21f3c3e687970ee618a427a85c3101d370602c8d1d1a9f37541b28dd69a8b35141b28d1d1dcd351602c8edd1a3b10146f44d09804e005c814834091af008c00b87bd00b2015468483651dba35dc26388d69a133b9c6bc84c7025a375a66ac0a7013206222a6ce330a9a1ad2437c05900ae395c405c3731ca91ad670b83731c2913e627c837306ea3c0a27ccef906ee3bf20eec1dd07c7148c40541dd83ba016468c837506e60db4061886f00b201546578d1d1a36131c65e812d1a3e33ec343805719c6205c22c87ed0672201c40786590cf21f3c3e687970ee618a421084f907c60f9401e819522263eda0eec36506d234a429181dd06c20d9435a8d0e9017202c02f88608d6b1ad44688cd48d6b015c672854d83da21820eec36706d20d9429180551a4e33f46928687098e32fc05f91d300ae339402a8cb1100e1fb440b83490836107c1a286790f9a066c0ce823b047234ac6848fa31be106760a580950dd21c247d9814b03ba044c0bf419b833a066c35d452389661532004c7531f9e3d5c3a88009022d147e26f850c839f037c34b410d8b22163c26f851081bf02a404c861d0b22171413740dd845a1b8c37481cf0d6a3ecc291851f01ba037c0ec86bb021a1f3433c88168a9b35146e4855110aa353c1b38dc10a9921ae02a8d87014e026409681891bc915366a7836706c237242a68855021e015c0128ee510d638ce283908c90d721ac70e81ed1cb9353e0878d4f10aa016477c4dc98a9a215402c8dc91c660ddc1b88ef9021e01647e58ed89c67016477e4dc990aa0d841b48dc91dd137c6352881a9b930d9c087854d1f960da442a8f0c8a9b21546e4854d1b970da4694454d90aa016468c45498a9a18fc2a44dc990aa016468c885506c20d9c6878dcb1b92470c66a4dc98aa2015c67281ed021e37226f3c0a70132063a6e5c05719ca1544087850719aa07b46e4c86b1b833dc433f4d8d9d5a35c61b08ea09627009c00b8b1291a3141c8e146c58cfe1b147b64855814e02640c48854919b1a5c81488cc8c5b18cc316842090ab0dcc1b2810f0156029c02c845b18b6420c46884a910aa3e3a46bc12d1ba9234e02c80551a7a04ac65e48cd8b7e234c46b88cd09aa464433f47ef8fde1b826b1c6550d3535860f687fc9aa70e2c2d54119851608e408c4d4f888e112440b4d45821e116a446c5150b1d22263378dca900b0c3c1bd4801814e41f23c5c4810d2d043e05380990f1620040878805111a063c1b2868700b2015c71e8dc911121ff42c291c3238d2236087888c900b043c402888c8027004c0029014900b029c0878099100a063c3c5805900aa0dd41b28d83025a378a469c5bf0b72234a402c8010f16201432688551fde1152408c6690d15043e08788051022043c40086870f16222442a862704ca1ffa408c10f0f16016400b8025100a222440885830b0a1ff48de880f039606ec701489b8b7a142a44cc03f00c60cc43a386cc9123134c27a487f84ca0c1a43ec36d1aed21562df8888821f200402b805510aa1a1c08782db054d21be02c836506da3432087c80110aa1a1c3c5810f10de0d941b6805900aa35ac74e812b080a33ea437c801021e2154343864d0156029c02a887d1122044c6b884a909021a5c2e3886e821f1154400410d821e04347dc486786ca0db474e485b90fe219c430485590aa) (ReplayFast.packedGroup 6 0x390436686ed0d9600ec75b8071061e451c3e48e04822b056420e8116804b008c1b28d708047016401180250087219c756402580b2008c0128eb306ea3ab2012c00300aa01640118d6b0256015c71e8017004a3ab406180430d963edc8888e028087008c001805500b235ac09580d3037e010c75680c3022a131c758815907660ae42648c43031e39c417d83470d2d063e02c80571c7a07bc11687ee822b008c02c800300aa35ac0958ead0186015c71e818f1d6205641d981151ce21fd4116871f0fde1b2a08ac0230006015402c8d6b0256034c0df80431d5a030c0c78eb102b20ecc15c80571c7a310c17d83470dd6045414486f308021a5a379c027002e0d0442d84528dd7008c02c8003007601546b5812b1d5a030c06980571c7a1bcc7ab86ed0da203f47db83f31626380a15cc05500b235ac02b8e3d054e3a5c11c828b0fe23f0a0c7c05900463ab42458854808701642668023837e01640c7804300463a241b98e868047010c01186130006003c15c43178db2446a15cc2b90256030401d805910de1c7c36686d900fe326c1b98c9c8573016402a8d7f06e635f2021c0230c26000c0df818f00b2015418b88d10dd60ae40958d651a96010c37c8c788087015402c80570256356c11680428df3029c04c81890992406a15cc003037e063c02c8023062e234437586870076015437c80c300c21b2c37887ed239a35940699079226639ec6f382b9098e0a24745815902291fb602c831711a21a1c0c7803b00ae01546ad8e3101a6015402c80571ab6030c3f686eb00c21b2c37887f71c9608bc0ab86e1075e235c1cb8e528fef015402c80571ab60be415c8de70512131c08a81591cb10ae617c82b88df306fc02c818f00ae39548e68e86862f063c0538099062e04ac37c82f9030d1be618b805900ae1fdc72d8efd1d1a3b5411680c303de1be23fbc05900ae0dd48e78e551d0e3b4411680c10df10c5e02c80551afa0dd46c1402380b21ef402c870d0d0e116c02c8003037e1c34264868701ea0c5c17c8459014e008c207864907ce0514164431780060c5c0958802862f016402a887d1af9063e02c87f7062e184c0c747f785fa0d1a3dec7bd06da0dc477e47bd9db20dd476f470d8e1a0dcc1b78ed88e1b3b6c1b68ef8862f0bf434b80a701320c5a0dfc00300b21ef40df8dc70fee1ffc10d8059182a1a5c1ce870c8fff026400b80888fef016401d8c8b016e1fdc36d807e8fef016464580b700aa34f406980571b7a03d4469803b0d9e1bbc0308fb701fa07c46d783f31bc62c4c386cdd506da37720dfc0030f7a016402a8d3d01a603d446980571b7a1c7c366870d0dda00ec07e83f31bba015c02c8dbd03de009c00b836d06ea353c6f18b13068236bc2798195037d1fd602c8057238a38f23e4c0fd07e62c4a3dec00302661fda3bbc483074d108632c84210eee431a3d2cfed0e3d1bae4048059116e1af60f68dfc8d6b02fc0bd4351817201fa0cec4870311066e24390548333142c08dc645081d046630e8f3a80b7449c3074003823606641b6805b0006046402c8d19031e008c00b8dc30209046e0cd819906da000c08d419b83320dc41b6805b00b23bf40ce81188333016c00181190336016402a8e9d1a1a31446bb81591db2030c1d983751dbe1a1c1a886b51baa132434b819900b2015c72680df1cfe07bc11686bd0b7e22340ed419980b2015c7268025033206547378e0d04261e9235ec05900ae393411687131f661d448a6806b1cde326410a8fd68d6b016474e8edf0d0e3434245817308b2100c267435180b23b641ba8edf0d0e116a0ecc4df0a15075e3ea867e80b7016c02f836506c2066c00180551af2107442f411b80b2363202dc19b00060d841b2805b01bb1074403405b80aa35e2001c1190046005c3de81d90d7a372c08c86b50d0e066c0ec86bd00b6037420e8159090e0ef4309842500ae073c08d8c75072e33946788d2300e20c3c001411b8c260ef424380dd02b21a1c0e786eb19e1037602a8cb080b71af40cd81d9077a1ad4309811900aa0da46948cb102b21f2463a800f873a406a001c22d03de03041b480030ea2016c7e780dd06a2003c0eb811a8f93184c34386eb19e2037c34b84011e951bae05b803900ae3394116870e8d7b0d940ec423b8d7a0f4a0ecc6b50c260c9408c8425033601643fa8d1906ea347c34381d909660f347a584011199076602c83751a3e08ec3438055195e05641d980c300ae338c3ff87510dd61c4c3b281d907a618142c841d98a0e334c0f681950f92076465e828905160ae417c8d068a4706540ec423b80ae0164671822d047208ec6778d071a420bdc30d85228fff0164035807118e60e5c68b47f59a3a046235ac11900b21ad420287f399f60d9467e46b59a12046402c84010d6a37a467d46b5802e0464200802306ca041c67e454d86ce0dbc74e44078cb219f208cc1190336016401287ff0d6a33543f9886f09f2101c77c8ddf06da12e42a68eda880f016402a889506de0dcc76c8d7d080e105445047f386ce077402b8055004a0d841b28ee51cba361c719841d1c3a07b442f46b58046005c24281008233066c08c87ff00b201543f9886f0d6a0dcc6be8e87082a230a35ac05909f221bc2458055004a3be47448d7f06da0ecc0f7822d1db638cc35a84cb19aa377c25c87f50f91)) (q (ReplayFast.packedGroup 6 0xe1c0fc807906f20eac41e882d006a014c113826713fe27ec4b181bb11a123ae07c88ea98eb146c37c48d189aa16743d78759225a234427b4c73936226d44d58569065643aa27ec32b09f918be3b487ad07ee18bc2ce4c6ba14a4342633c1cb044d314e35686ab0cde1aca628c6690d5530660718106982f10ec21e8427168d305621d8427122d1dce3118627049615fc30146138dd6120c1c1838700f2050c16182010d2e18dc3558613105a1dcc01a48d18656256c4e28575138d1dce1d58053044e033c1338b5d0c9a193c2c88c150c7218dc468877306a61512468c64f0c9a1e94505477391a21dcc50f4c15983231ac25c8c628c27184c1d546eb89060e0c1c38079072e021c04286eb107a20b60fe814101651bae375882c9063175c7c6482d80f2050c100883100691bae1068143020e1a5c41686ea96bb092c2ff482d85862d7418246eb8c9a05040c686eb181e30546304003800620b2607c425181e12d425d8dd907ea330a607cc0f1dce12dc6eb4c15982e12e46334c0f87ea349c25b8cbe96bb05740c447d3818646ba05dc0bb0fa5008e1de8022801715540054b1382d241fa37bc1570ded20061e490708f97030c3e5441b819e200206ec5bb01b90f8e1f1841a84e7173413948d7890e40c2469c48322fd23462aa9130919b090c8a148c382c6452209ec0db027922de05e906283cf00e43e141ab8356079a36ec3af0db91bb60b486ec8133033404c435180820d42458c48722d922860af8120912b03a48d9488d8aa643f2444c5b7219d21f60b4907a836316940d8487988ee192416648758796092c059487185860c12437c643058d21ae129830490c3218443a85b710ed21862e285bb1195217e3e8867a90b706840f148558b8621542e3887490ab21542e385bf10f121562e385b910ee42ac26a87af0eb2204c428481b84f20aa240bc0f922b5204e0dd915c901f19bc84e48098b92201e17191a4900709040f44293805e006c0e541e78526079a400c2fd03191ffe0d081e68ffb429433e47f789c216dc28640138182004a359c3c50496169c2fe401380261aca3fac48508151e4e2b487928fe30d943de47ef8fda2d8c2e58b668fdb173c2e68b5c8f9319cc26f85448f6b1ed42ad857514a91ed652d855f16c113e6166820b1ecd07760ee84f88f4b1e4c5ad857514a51e4e2bb8573151d1dce2a985690ace2d822fdc0390bf507260d181c88e9f0f9c23b4735817a0ed438746f98caa3ca434d46dd861a0dea35fc53123591af60d48f788bf702dc43845f9916207bc35e4587950605d447e41cf8b7213b41c485aa831f255408cc1bb12fd043e067818681bf17e405885fa81bb080c11040a78b9e1a743f387350f260a3431885268133083402ec04d011101561b58045017a0ec4185805523621d3c7e787470ec60cbc21f83ce80ab0dac02280bd085a10cc19790c5079d0096216843308722e0a011c06d0826055435f91b0802f0c2c1d8804520ea1c3c36d81111f9e0d2a005c65709a6464433d400380aa008c005800306ce0d946c340038016008c02e800306ca029c04c8055031234fa001c05500160094011800300ae00ec1b0836506d204cc06e80df002e35746c58c7b0d0e073c1a887a51acd005e24188010912015c02a80171aba362c63d8d3907262c4c035835101aa361437c8d4c81bf037c1ce801681bf0d8406e901b002d037602a8613181d0176011800b002e121c02a8025000603d401d836506d2362c343805d1a7e474c005802306d201541b28d8b002e184c06e81cf1acd0376005805500460d9402b91cd1ab90176343805500ae3574243861311a235340f6819500ba359c060822d0d2e16fc2828587073e145463d81db0dba01fa00bc05506c20d946bc400b8046016408c801706c20d94087800b1a9e131c06e8ee68017043c08c802500460d841b28369002e3ba4343818f00ae393c001812b001603747408ee701be130c34b410f8232008c001812b021d0376001812b01ba008a38fc489081d043e087845a8e3b170c20fc64f1e59005e08c8025002e1a1c22d8119004a005c20f84870d0e184c19c90550b21107e08c8025002e1a1c22c4017800604ac08c8023083e005c228810e802f009408c841f0d0a008c01380170e39043e06e810e8e3b475c8de441f8232205c22c871d02321094011805900ae201c19c91bd083a107c40785490ada172433c87d50f9a1b0c793869b1036222430788128d931b2434d471d86ca008a37cc6d7061e451a379c45f09511bb623981448dd719442294395829603147e24347838a14421a2c48302890ae60fd871d229906fe05c90428017052c05f80d30e3e07bc11686cb0d9e1bc47dd87b506920d14005418f8c26314a054c3f10c950176054805c82330464011836506ce0d8424381dd0ee6000c01280a909a2063c02e8e8e831f015c72e812b23990466001812b0046037408c80030256043c40b411980460d941b383611dca015c72e81dd06d2000c07a80ab014e046420e841f1e1619e425487d721c21e445898e1d03da12f44304119800604ac403405d82321a5a012c003004a008c02a83651b210096012805d0ff90096011836906ca016402b80251b1a390475f8fb711a23812012c02306d20d9475f8025031e184c1ca83930d2d063e001802306ca01546b680d300ae) (ReplayFast.packedGroup 6 0xf3469447b98cd6151237ac9a318e62682011c02307220c4c19081f906f21bd42858cb08deb0e44190831f003e1be45ae82011ec21bd42c087b918cd1bd601186f4965726bc4d489b5164226c2594cd050c1633f252bc5cf17111bd64d789a907220c4c37c8b5d1ec20de44da86f514ae2c8613989a68deb1a1c37a89b094af271450985d722f11bd613985cd13e227747c689ba80470e44018801f020e0c4c190831f004e1be45ae82011ec207e41bc80230416098c288901105be1ee42c586f505fa24ae22a868e8deb1bd449589cf13f6258c4de8571166d24ae52b8b2112562c963de8b2315132a246634b238b9a175c5af4b21850a1cac58d8e291c4612e46db4a5793b625bc4e48cf1141d1bd64788a5719b624ac37a4a578f7a295c5ab856b16c91ef61b487bc951334d425c8d2a925734dc68586991a651ee6326866b0a9e192c13c8fe28e5703e4479827311d11bd654d81bb17c9008e1c883130642007c10082270046142c0e543f593f62cdc4de411f939a276c05dc27313ad008e1c8803119a6007c08386f904023d840e585810f7202ec4e781fd22960c4c018802716ba1cac04d80b511d61154090811f00aa008c37a40558b9a175c5e9402380aa0fd468a8cb91a42448c011472b836a07f40fc807906f202cc16f82c904ea047c47582870e561ec4868859f17a50fd674283f519ed047e5448b5300be251205dc3910062334c18980270df22d747b08079164202ec58d811f01361154090892a823f07f405982df236a0c04182811f0d0e24ae49580550de92c6e2e685d7171524ae248849316d9015677a8f071e2632941ae805503cd02ee0fe914b072200c401386f916ba3d8403c892b013611540908a630dea02ec58d492b83fa452c05982df236a0c04182811f0d0e298c49586f5017708c42e685d7017612445e14b2183fa452c5ae89db062600c401380791642026c05a8b1d08aa04845318cb71a4a33cc6888c771a3634b465991231a620ed41ae8155083a036c00b8fc4964307f4059814705be46d41808305023e1a1c53186f5163608c405d83bf163a34946888c77017a421258ec0f911ed02ee6968e63194203ec05d4b1b9d223a246cb8d69083a4482531c43f18291bd66988d8f1e0a369478c841d0de924ae7488e950d3239f23dcc3910062007c08389ff07220c8418f86f9143a23c43dc892b14c6017c59e47b996361a043dc4b1b8c9a192c15f83010d0e1ee65a289e5092634b23b9c5cf09220f3478946f98c9a19a435383c507220c7c190877282e3322c7b081f906f2338c0b883c50546121c1c986230c3e082c2a88d5b1ace35f42bf8453135e1ee458d8b3116662ca459086f9165d2c6e58e8b1b23061f3c3c087ad0b3e2cac58a8b2296372c6c59a8831164935f64d789b5135613542ce87af18f626ca66ac67907b6335237cc49b0df135de3c38d6b87b645f26b3c1f920d218fc2888cb09ab707e41bc85851963356c4d742a3878a0e04057809f0156338c59682a3030e133a59bc4d51962462a151c62319c60634151820d0756436c00d8340854708341d58ce3040207f47b08079006a051419e805120261a5c30f863d0c6e18e42c682c90a9e0bd414b82a31a192cb685d9068964f126c5d04b1d964e2cb459b8b1d069212347804d6585020b2460c80e905620ada37cc5d70df1358686f87ce9abb03e447041719916338c0b8820d211e0e441898321041614444d781f906f2356e4d489ab09aa16743d989a7134a1e1c58a4cf1865606ec7088dad0972383a3b9c6691a9905c66788c8b07220c8418f81710c9e188c3b98d4d0c861a8c16441718402322c1c8801f039605c26a6c64b057e1aaa6a5c2ef0dd505c61bc8c8b19c60e4401383130062007c0838cf10402352c113839900f207f404280b3181e05c266acf8722f9303e2678697230a33520b8c17102e626a44d389b3229e26920b8c1f91a9a05c41748c0e9a9f03248014d4d83f205ac8da8c0f934626bc4d48c0f135613542ce87af13663c844c54d4ba0260e6411391bf0c4d33c6645839100620c4c190831f19c60b14161814502ca0574678820d0416348c69ec51107561a4c32589af0ca626cc4d589591a731354693c56f2031348e1c88031003e041c190831f0c9a3144325866b0dce187c68ec6831a1933c66458391006205140ae8165058a007c083831306420c7c671820119e2089c684864f0a1616143258d178ee619c415bc2b71a1b32ec4704d098722341e00f81ca99e3322c1c88031028a0574161813b06260c8467181f906f208441cc91070dd6133c677c9af19cb26a44d389b5135611a426a90d70f09338e0fe8265197a0e440138031003e0c7c190831319a6338c11383ab0d26188c3138ce5057e0b84325852f0dcd339613282010592190c35587730395338e1328cbd00f202141cc80b30d2e0b7c66ac63d0591334e1618145198705741824cbd878a188a05dc1ef017532c6874859c971b172c5c64525869214922cfc4d70bae167a645cc8b195d1fb63f68b64995f120c23b8c9f8c761a5a5a2c43b084e2d1264ec7e90d39326e19e8c9983861442645c8d10c2531ee3e88fde91a3120c34b864d11a131e63cc87ae91a31164265483d8b9e4512416c15d01651bae85d86aa8c27184c2418697139e193c32682010286184c37584830706)))) (q (q (ReplayFast.packedGroup 6 0x2bc1e281450c46187c105857f0b0a14448a9863f1ac902ee04783930c26338c51087e11832280416280550c9e009c0fe8079072202cc18f832102ca1444285864b0416161468b408f80aa184c151839106420c4c54240558c260de405d80550ee61be4595405580aa02ec3098f610046181404582a30dd60e440428fd08117022c0068001011e01b403583990726320c6428c8719020d741e887630e920cbc081818b18e231f425c88ea8dd702ec309802703fa008c03681f900f20de415180b31a9633ba02ac0bb0c2608040fe82c30fc228043758b45073201523b9c61303f20de431a8772968b07e41bc869718a619343b946eb8c261f8460c80bb14420b0c16281f906f21bac3498b45006203c40748391078a1ab430f85511afa160c7be8d1d0c952d1637583990176184c51087e105860b14013820100f2051401a80af02ca2d141058d2306420c7c1c983991a792d1605782011a12089a375c61301760b0c011806d03f20de43758ce5108d280604d8a008177184c1bc81f919c62c943b981fd142e02ea309c613195d2cde2bc85611515262e4c58a1e8f1f02bc17a44bf897e1e3c33c4a858a2208441d54a2182ba0634500c145013e00c41c8485f89262e5a3f0c01b003e1ece0a280af07211e1607180fe821b0434289462f879a15dc30740ab84ee0a1a013c0270155167607c87e0865b0af460f41718062007c08240ab81560e4208fc487202503de3b7879c8047322c0fc837902e2008c42f864f027a03dc796811f13a903de32787b31316280479680f721a2173432a87af0f621fa434d832d04e6427c26ec44113790cb64f683278926277207bc9f90f0a28141ed89c90ae60f3433f87cf0faa1f5c3b487810f5a18bc361879107f24264232859d065a0c9c30a84c101ee03e40aa84dd0d6203148d34a01943a27cc4d28f2d13fd269632a843d214635aa4c5ca1b150a3cb450147b38c9e287c51089f50caa2714220909f0f0635ac7968a008f33156c598878798f61f9a3c2c43d14091bd621e8441169d1b1e2ad87708b3f19742eb859f0d661ec41688c9c8d670f6c26b865d0b3e1ebc3d987990f0e09d437a90988d5f0aac2cdc16501d2051209ec64f06f22c9479687851352268c4d989a707b6166c09e86af0ca619c433789a5131626b458a827709ae3e0a09ec3db087a0b44175898b04ee196c363867d0f9e1da43c083f921322c5409e459b887a07e41bc85c9078a1acc2cd839109be1ebc18987d10a16154433f4b358c660fe209ec0f902792c961708c5290bf008c0b881fd19160de431a8a1710bd2a262b3861090bf07e43b984870d2e25044cd87fd13b2276c42f89d08ffb2c9459a8a8907b62cdc86886550ff92cde50784d50b3a1ebc3b58b1d07f12cd62158b33888226e2592c9f714461734636849b13d1266e50f89d703f228844d88a0b13ea195426a83db0b3a1ebc3d987990f0e09dc84c899b02762c8616d91b4942f0f142ff494193aa286450d89f3143a28241ed85671282460c3e7876911e20fe24a0c42b13c91dce3b98941023f047c4e749419282281450189fb10be28024a0ca17150a10f454482731282283a544c9f913de434432a8567214d2a164fb82731445285e59a8a208ee727544ff8a1913e6287450d87731411217e2b390d10caa217c3d747738caa10f42b38cd48c6b18d4243869718a618dc17786a7078a0e443b98313010a06424a0c4d50ace16743d787d10cfd18d662982e113461e1462982eb05c20de44a086a70ca6262c4d289a7135609dc1ec84d50c6a1e1c58a89a89283314c17783c50d460e443b9831f06420c4c0428d4d0fd71a4c1d5478598a60b844d747738722009c88c472b85a21bd609d82c88d73160426f87b880ab09c4633402399161be4326817103f20de434b84870726008c02a89af134626a40ec89b50fd62c8435c8d6b0f0a1ec42cf8a128d732d2c53d8565178507662c081d880ab1bd44d740238c9a1a5c1c9848700460f14057809f19161be40b8820103fa3d840fc837901760fd43b9894100aa273c2c3c58704e627322c3cb1b17162de432e859f09223ec202ac1fd04020fd48a981f90fd61544289820b02060624395805511d634846758cf7198e34d40f886b90a36161a395c5510e562c923f5c7eb00aa280486887af0f661ec43c387e913fa27b484c914509ae19741ed813b05a21e6413a82c88fd7285c86882730b9a1eb43dd87eb1375285e5098b4513e925064ed8a050206062458e8a891442172c50b47eb879a183a3b9ca1d0fd62e3c5bf8b77167a1dcc5c447eb8fd62a145a7805f12811fae4f984911ad61e1c3f58a19166228421fac58107e92cc632e85cf0d3502ee3268697090e1be410081fd1ec207e41bc8b33017621641fa8b5713b6283c5108a1713f2267c26a917b07b609dc3328c7887eb216459840bb8aa22d9405d83f5166a09cc4dd8b3713dd2cd659a8a0a96cb276c5078b37139102ee05d89ce96af2d945ab80bb817627325b2c0550b361ebc4fd896314021d6426a881296af2d5c86882730f5e1d644f7896113e206ec4464b57966a2efc5ee8b459ad6465c2cf4b3589aa16743d98d7713e92cce37c864d0d2e121c1c989ff143a275450c89f31412270c24883cd06563b9a52bca57171d2cc60f185488047322c0b8864d0d2e121c1cc8022965f) (q (ReplayFast.packedGroup 6 0x15fc28543218ca217043c542b789020f9c151c053009e103a013c72b1f3d008e3b9802700462b1209fc5bd0545009e31a813f0b7e008c1c080230b7e04fc3b98635004e3d8403c898b114a0adc2c1861f10360f141c88033064226a215bc5bf06f20adc1e28603072200c44da42b78c3e15445648ac3056e1ebc3ac88d0827f1dcc31a8f61131622943d9864f0b7a1a5c09f8487068e0a8c1c883c508a62b2455f8ab5158620c455e47b393161dcc31a813f158e18d409f88a50ee6009c7b080790f660f141c8803300620c844d289b5815a0b741258145059526962df8603041244044d289a98412440431382691fc626a4321854a934b15444d249a98166082416f82c68f6718d42df813f0ee6188c30f82610aa21ecc4d2caa30cb619ec3e7879711a32b044688a2a8f6744045908209005e00cc3d9413f8b7e338c09f499b8b8242ba1a3c5bd1ec2137c2bf83470a160f1419a839093171dcc4d14941a25e462246cc5bd083d229631a8023114922be1ec8b9c915706ec51347738c6a1dcc0118973114b0b8435683f5078a17b44558390804716fc01147738b7e1dcc0118982914703e41fc4773914618d40118381023e1dca1c0c2a307220f141c0477386f225fc3268f6113121dcc30f881b078a180c1c8866b00660c7c190805503c6152a3b9c4d50aa2063c3b984f70f2a22944bd48a38c6a22bc01188a312e5234626a81bb09ed22fe0298340915f18d41bc80231312261c4bd89a512f919762eb865d0d3522ae0198208914b1dfc6b548a380f2121c4518697099e02c40578cbd0c7a0bec7c082c7028a00bc10448a38722007c243908f2336022244bc487099518d62df863491270b841fa4879888613ea437c1bb14712106249869a907f09dc33286ba8c6b18d40118976904f144c286833d2191207e0dd8a2a90373fd431347fd84f219cc15647e188aa1a2231ac48321b618d401184832026261a3b9c4d50aa2160c27b89fd0f2a1eac15b46f981f2238a31ac0231306120c1c1802300f21dcc26584cf084a18d440f897303061be231ac4cf1356210431a47738046120c4bf838300f2207c4b9897d0d2e10f431d847702821be67bf862709aa154433f87cf0f2e063c27b46b38d7a206a31ac697233618f40c18f7f0166188c16e824b058d184e33486a68177195c05d459f8b92188a1c0c5850c3d0d1e2bf829b0a9218943e48fa4854700cc00f82a2856f135c2eb859685470c8418983468537137c2bf850c831b11fc34b41078c863d9205dc5550cf5022e17586710d55015613c910e8047008c045813f0c6a0a8c2438399072608940e186b300aa02bc2cf861302d60e440188321020e142c2c282b680ab008c045813f0c6a0a8c24383930732088c11281c30d66070412f82670c9e009c03c80bb00aa06341c0861f006a16142808281059a2e0460c80e90c961be417a829b1a191be617582b68d670b1c165864704f20a045108c190a1605142c28165056d015603c83c504a2015231ac023011604fc013807905460e64111822504be0a4c31a86b30df202bc0b383911ed2341a37cc14520a51ace16382cb04fe1f840e5463587ea0bbc05d814520d2190c16643f590de1aaa151c023011604fc15184cf0d2e184c31e82cd1402061a151c023011604fc4d1802307ea022c6a59013027e0a8a309c15d02c20b2a2cfc27905d20b1a1fac02307ea161e86682cc87eb404c011808b027e05140188391165a268c151c9a906f226d44d989a5134d04fe1328221044632f41cc821d072218f401882cd027b0b1c0b381448117120c86d808a8177403409e8054811701e401183870706120c43c808b0282050c413900d00aa02ec11081a5058e04f612886228177403401a808f810e088a045c483070601e434b8265221618ec31e8221044611dc163808702820b748e080b280ab403488480b28047008c20f80548047015446881fd00460de4045808f00aa234401384870546303c042908e8117015446881fd00460de4045808f8c6a285c243901303f23cb44a0899b0ffa20ca045c05511a2009c24381fd099e0a8c0ae919880ab015432786131ec207f4011806d00d602ec09f808f027a0fd450b8c89108e1a5c04585cd109d0fd602a864f04e70e6434b413d80aa184c37c813c811f04fc05d86131ec2008c302808b011d04fe05d80550c263d84011806d00d6338c592813f190a320c64390db072632041ae889f1126124444b413f86f2008c3098ce3164a3d8402a81fd142e04fc42381f904220e5c3b985130c8e137c2a882c9108a161c168827307ea10f421588b287eb193c1bc898a84e7213c2cf85d71f46230209fc20103fa01b403583f5202621141cc8c831912454c2908c7e817701543098f61040207f4011837905861f8460c80bb11460e646298a17027e288441f8847114a09cc16182c50c9e07e4359884509be192c3398fc7056d229618f80f11eaa0e4241fc1f90d7221144d786b30b0d04fe1bc80230c2602ec16188a318a607f450b83930732280402a884704e60b0c62981f906f21acc42284df0a22082c6698305027e0622359c06b0d66172c652883f1072124442748a3a1b60152139c8ab114a228c13988ae8ee708441cb91068dd7426441c4587914a161c45746b391b21acc45f40bb8c261f84161805519c6288404783930176) (ReplayFast.packedGroup 6 0x4e11680129def032480b485380ee01cc10f88529deb0edc187834a8f6f1edc1a84b5d8b4e2d72778c4e10b591d3e240874e9dd7030403246c189ce3a5a211c65f0d823f621f2c0d307ca108a76dc3790b55224e2df889298eb148463a4179817e05e47e980629db30d847744ed7887a3f7276ad1270cf5015e02c80571c7a10747224ed199e206d40fc82209d73170413286209d3b094c1804e999d2e080c1c04e978b7642ca748c5bf211d3a2e2a18d909bf716d46fd4c9b8b8e326a744c5c321a9234e2dc88d2977b17145de4e87890243c2742c0e1114139fe1d78eb8874b07b474c43a3874a1a541d14e7d86da00fc031400580c200140ed4b3d84c609740594add88fe2cf2522c2e1060a098c59544e989d20d4a486c90d15ba017c5224e7b88b2311a2fbc66f0bee1aa273ac6a904962c9416580ef028939c62f590b89cdf0c0472cc245227d394e17382e501652dfe0c28304967b127426746f58dea2cf42238b7e9c9b33fc0958d6e9c9712447ca4e33a2020b6c10583049c5301cc03c83a89c4701d403c847a9c23138c19b850a8a8315043254e0d8ce6152a5dec4e5038214325cec78b173a2ef258cc563163137f619b83e9081d37ee2f085ac9be301d403b82cc9bd337a47674d4180f235026f7c16f059137a677686991de1379e7a885489bcb15e42b08a969bc712bc23c4ddf847e09142d64dad89c214346d68ddd80a6142a642c647034a32123f2c2770fc9376601790949a830c4c01a4cc19a8233040968cb29bab176c3a0873e9b97034c08b4dc984ca089a6a0c12b026635026e3cb210575359e32486471acd12c604d84b09b8709340f24daf84a2180a5bdc0cd1b5d2dce1c383a0915f2dcc4578b7a9b0b19cc6cb864a94bb2d8c2b18a5c96ef36146fd8dec96db2ddc5b64dc1855a36f6076864a9b5f36943114dad89c216c47fb850c9b2f09ec6cb4da5813a027c3014d8583e636126cbc27d0069364612781e48d9319543644b9d89262e726c7c66d0569363673b81ef1c8d24f62458786926324c449e849b1265320e5318c82927f24fc6c5c48d127529ae249849114d536166fd8e2e9b0701440824d7f81ca039c3254d7d81da0ac26bbc58122e135ae13e82a897ab07dc0f88e2e95fb2bfc57e855f147d2dd654381d517a91f963f2869c8f0f1e1c6b14b418d46192a55ec2dd209d10a65a08abd088610a449d4b4196ea24bc21b8b40957b2d242168924956f11042268926920b2af455b844d12092af621a843912052ad655a844108562ada55acabd086a2ad26b4c56d0ace2aea6b3c32316ad359618883568b2f13542cb4d5b8ada15bc2b38a589a9b0ad434545258b96149227dc0f909f503de07b8fe89a971d6c3b0477587c21dd2258c09f096134f617685ed0d5134de24f86ac96e70f6c1f08b72964b0bb459282c69a673dfc1834d2b8936009a691c333081d34867ed84229a3b159c3c38ac288cf0f6c013c7cf0f9a1e04793802708cd075e0eb84f69a3716fc1d541d78f36075a68bcd170cfd0ae611582b884b70324305823104b5345e79991608eeb199c3ba4d158cd6160c345477582261dd423340f781ee44b243cc0f910f11cb62b5872c9a1b43ec34f4c7998f233c2685c62b08cd342609d846699ef04ac6b44b9b8922124c5cd49318922124c4984cf189aa1662677c1bb146933960ea852699c73e241e58c508eeb1dd42114cd5878612a2669c03307e1331e18e835a997301240824cb7849e468a642c50b00a60712641cc83167210cc48a4b43990a2d0c216891a9963027c2574caf8162092c64e4ca5879612a264ec4a90d59322e07681228f831f0425e4b158eea2c52644c5cd1441321e3d68f271545321621484431265320e2178449124d1f063c887c099030f842468f7a98ff1af463ec297058d1f968b987e496570b845954c7b8faa1e9c2934c7781f24562639c1970d6e1c640fd4c7183462d123a2c6b10e8a0cc2636c4df0a1d319e13b828e853716f414d4b978b7a144a235c465172e11aa629cf710cf930662e6860e982f193c26f910c89bb10f426e4c15a25619ea5c1c5cd0c5d029e33080a6925b2d5c16340259706305c5bb892d004a2dca5c1cb8309ba30525c1cb6f170610d459d4c1596a210a45d24c0f8caa196c32b8b0697cb0f0c1e28612972f04ec5cb4bc389ae172c2cc4bbf847e03341374b9f85920b2c03b8b56972f122c0834b8980ea01dc1654b7987963d0a5bbc44b0862111c48b4b6d96da10e42268b4296db246c21a893296cb027c2544b5784fe0a0401a4b2b85960b2403b864316552d3e058809f04dd041e0838ac496970b841814b45847e0822596c66915892cae1708f8105962c9612586a8958f12a41e586a883630b1c0d8864a958b0b843554ac38b9a358a55fc64f04fe1394325405b80b6460a551c4d70bae44148a24a858b7a404a513c64107fa1a22510d1291fbd285e2a5854714030f241a949b58b7a436a4d4c27905d60b223c1c27905d60b1a359d10105b61aca3bac7750f05224e5928892934b195432d8b0a9317170c83648d18b7e404a42fc49110bd22960dd8a2e90630904310465d8922197240dc4eb0c951ece0dd8a368f17126c2488ba484930b34164824904111dce0dd8a328eb315b4525402380461cae2df906c8c6b126c5cf43818c8e0b1a1a3c5bd09be))) (q (q (ReplayFast.packedGroup 6 0x137626e844d088e24a25e7c4bb096a36ca5c3cdcd026234ea5bec131026a04dc653442791ba03e44bb432d8186400478941a98b1a187a02bc64d04ca0af402b4059893e41a202bc1a9041a01cc1968c130c9a194412f8265170e32e45be8c39114230342138605179e12cc095803d0d2631140618057188e132c493913f076201646214bcf896604ac01e8605075a3114061892700ae311a119d07f18c1015e25984c718920ecc02b875f07a5015e624815901a601bc37886e11b96045411a8233046e015c6218c41189a0f244664b87970e1a4c84284d0970f06a41968c130c9a19441328cb916fa109e213845d188d06a61328bf5183e079c86b80c3183e170419681b5044a00f4326865104ca0af45fa807f0db63f3c367806503ea07b46258c310c36433c0d48bcf189a145462183b5170e0d3c21c8e7a9d1741847dc4c1f8c9a0994866864d0ca209941b982bd1cf50cb61968c1f0b823a2a86bc2650c9a43325fac64d057a2fd2866c2bd18893a2e34990cd07550cb6132832c983f099410b832d8c9a0cb2609cc130ca2040a609cc130c9a099415e864f0526307c5be864f0ca246540dd88da9827099432682bd16fa099c0958133181a304c0af8186979f3a2c29c861e970f193c3268b5b0376296a5bec64d057a300a493c0c306e60f543e28062884f249c327864d084e2df42158bcf03762a1a213c64f0c9a19442138431170d43567f283d0a19f454c8a8822498ab414c22c8c54a0a7013482950cd8d26193c3288053074e0c4c1a050c99f8a0024008c0110695431e8638e0b03da391a863c1f103ea37b20b3c2cd02ce0b1a862c8ef01f2274a6c6cbd51b1942ee0fa81f11b4d374e6a18dd31b8937de0da80dc8def04ac37b4cf599ea42ec0f78ce89bd737ac6fb4f198986404a714c48320250a461a0803305212cce00e8b32913b17048b547c98bfe1f22434c07900ee40e242ec6450c823c62415c3d908560fe2411c5c310d10086010882b22ce208a010c85d004121a624483391c51217642e889d0af221a242ec0210aea15cc42e4de3814a028403c80751bc5343e1ba83711a1d42ee0f881f719bd42e63358688a09716ec82550b383c6151a2a2c6430c8e15127dbc07300ee455a3ded04d0b5d0b3e2a887bc8043213482882cf00420ad2167c0a10146008403b80750aa2204417a868b0c860b3a010c0210142029404b80a30aa221647db801900ee00ac03a8b89059a190c34582f722d2071440e8deb83e207dc0fa8deaa0a301dc03a9050904f170c41350af8b86142a08dc4890672046c744481b8cde206a853cb9f040224b25cfc03502862e7a438c8710445429603b8079207932662e2833f1931428e27281c11d11427e32790eea12b0b143255083a106318a847c3c52011418e1b2836d20c54236327864d0b214216326865108b1418e8318c5ca1070d9462e507f86ca316a83ec0c3018230f25c3cb870376299a568ca0f037625ba452c8a515a141ee0dd896ca0f31d343bc4927826a249a5bec64f0ca22df40dd8a60924f249c32688f4a0e3014c0e58b3380660d02493c6511666249a790c2851e413ed6101910089eb3ed427a506398ae014c8294195832a076e11681daa0ab02141134e7d818639f2829c64f0ca21f7249fc0f913b124c6498893f1289413e33982b0a087139c2d6503b89123c2a672c66519c90a2e7238d7305163a6a60ac4d70b96156c60a503182c605740834e6f85c2338c6288e6f1f1140a6162887d036139be7378b4aa037094c3cd4dc1849a468a18fc31f08de0e42154c2a9055a05ac6e08120a0330b8418041278542049a80bc64b0a9e06b480b4e1586ce385280bc24d053e078a80ac24d052e468a808c5ef100d400e2e2850c9d070db47414ff589120ce42044fef8bd215fc2de861e9cb30f2c72c4e3787960f0c8434def82d237ba700c48308e914962ae85249bef37dc0f781ed1c0137de6fb81f31c6d05f625c817c9fbb030411580949fb712446b14d218cbe348434f4fd988fe05127e9c0511ebd3f462e685989f9b16ec10182cb058e191c07786ed0b6137ee2738dfa9f97170c2894fc38bc2421a7dcc0b700c9342e06f85fd07961aaa3bfc4911e4e1dfc685869a9dab394c3554be78bfe40ec30045678ace2f9c5478a9d0aa62a525eeced50c29159e5ee8567151a156c5454aa983762aa22b3c5550ace2a4a5eec5630ade15d45ee4be79f722f9c2af8bde9f7315642b58bea8e0b15c45f3418181720d4438281809f6f45bc0594fb383ee019a7d8c03d00c53e8e09b812d1add045e01780fe81b7036c08b4f9f890a41aa7cacd2906ca347a7c6c45f02891cee39d82589f0f19dc2c84f83882e113a7c0c30f076e0d327bdc03900c53de60b681249ee3014c01a83370521096e1da825a9edb01bc1158fac8e971d2c36f4f5d939226f424889ba93fb26544b181d513f9091e0d4824703c53bc62db8ef08bbf0efc2ef428d8b82088200ac0150519174e1c59092892f174c24b869a9eab03840914f4b849e07a279dc16b02493cce3b488169e53094c30a4f218cae3d7278cc5e90a893c4e1d783d08523014c0e6428d851a0a440ab81169e1716e48094a219e56288474ec2d11d391c6e3d387e8833f067c38d81fa9da303241d98fac8f3713543cd87b11da213da783c0531a813be629085191d65) (ReplayFast.packedGroup 6 0x15645ad455794b62a3c2ab8a948a971fc476c8efc8a8b191c32186490a9632dc2a24d5b9ef23cec62841998b860ce4244819896d313940d0850c96b327b44ef849b14092a76303860d1d2916562ca8e72905b01d441647a58ca2009463447058e0a356c3d28b590af22a32382d1b316d21c1454e51b38f261e942b58a5aa363170c28f4fe59fca0f4a1dcc4b907713f967f2807ea35f0fac2074a9b8b962a6a1f7c64b07de0fb401a51a7885610f4536519b876a182c1ea5199a23e360c288462b8ed218aa60ac6571829465e86d83c51d2d464602581ca9bef094c6fb487380e6087c439487580ee21d23edc06d0fb52f4620a80da87730ebc06383b91e71004e1b280128c6b18d45e84b49892212345a4518d85c20b1a878cffd05613c3e18289729df33b2c77c8e46987343c44794b51876a30e259ccf0f0c123a3a3a8c06f04561d42491cb6d16a210cc4914ab796722ada8c5c4870c4e0e9c066805ca30b080c7784b4796da24e45a384491749460e32186470a8d01761d3805d074141861c59060a2ff0bc42fb517b863a153a8bccff50c8a3a228b9c58f0fed45be21e8f90a2db17bc84351598cae158c33d512b9382158c4ad4b17817a44aa527cb1d13b51d663ac856f0af22c5a3acc759149d451602985070fb944ae1d7870e927f24fc47a4d439e4e4512662ccc50256350a891c239046a38b2884c2bd22b13fc60758ff097972e745e540b9829202e213ec27d2211002606380089083197c4204fdd80de3f727d9c0c11f653bde1da8ef6995f02b46574ddb83de376a402c3b71009327e2428c9ea17f18e4895505d890e448a623c3b1188d2efe1068bbe9a4712246914faf8b7e3eba7bdc0b71ef50a36132828c9f7300e47dc4b5d878a2d726e4c5c11b913f0e24090be9ceb16dc82e435d8b6a3f0a176c2ed1ce9005e1ae80169cff0eb473f4caf85ca32ba5b9c48316e52cde2b68b36a2d70c4418d840e9f333d441d34cd588e633520bdc04f1f3102e605c817a81b7054406d516988e63d3a5fac24b0b4e42b22eec15b0d321772386c70d06ce2fd2895c63f0c8e44aa894c24d03d135866b0867e9ff712247a04fe1892647623a2c6490c822b142388f6489b7134c26d8744811f171c162808f16ad3ca62f48806880f3f842034dd18b8209947fd8dc89b1f19ac35c91c90a3e093c42d4d7589062342257c163095d06ce0ef81b2993f114420547f588a2048407080ed0fe9320e0928bf3912a2c825f8d1290cf52fbe7a8902697db137c7444beb8d1e363c3444be99e520c1a5b7cc9f08e92d0e24384ce9677160442c4b3996722fac2eb8bee967317342e78be8956f2fb45f985cb17e1245e6e8812d1ae916c62d885ab0496180221cc439086b10d455b4439922e10e42228b38922f245421589169253320c5a18b3b125210dc5b7515d8912102289ec4052279456e0f4824d058d19b6159827905b619b4590515985560ab4126812ea2af16f4286514f9b7604b46ac514d849a07aa8a5c5050b1545262429012a28f0b848a1d14315893f062db8fc0a073435c32285d29ff7071c0e585c11ff540b68169038a19f052c0bd46198c321a5a469c4e121ae170c7e088d30346012c10890ce8beb19bc24f85f50d4d450e18183011cb21aa289ec05102e20d0218ec31d06a544ce0178033104e0d02898c3ab09060e441d1512f8b9a33c283cc5e3100d12de1de84b708260d2c83c844e9b5f19bc35546e78dce36bc163512d81c605740a2512b863a0d5a893cb9d17b52a2e54585530aba294a545ca550ad22a2a6a9c5b91aa5448e31b8f409b730e2c82d4da989de435a6d3cda703e607b46dc4da79b5207bc6d351219fb21a5a889c7970e52463427b4e2b891223426fccdf91cd207b47154df983e207d46fc510f83e237d2671c2e119c544362f186a8a2132c8488082db01d2454c15850478b82099431345e78bce411a883c33b0e3d18ae31583f8a20b171c113504f8d7a413a87dc031003e03fa878c0f913ad0f0e03c83c3227939360c480cf06012f266b6812b19f92ece2468bb297332e642498bb897772eec5cd8bc899ab05a466a4cad9c9a04c409a8cac895f3d642574d938c8219241554d359b2604ac69a50ef84ca0c02336c66d1f4722541554b879f462e1a875c5c50a2134ae1f08d2a9bcf091c6f3416f82de12ba86dc5bb040616c286bc38b20bd433e044809d1eea0822866c103197543260718144801b03140065065818e41927b0c3a30b8e3d8424183aa9a8301346a0508581be18041e285b0a0ff009467f5069870a41862dc9086a09300fc1b6852e865b00fc1b6832c988b08fc622500186ca14ba097c1ad03c90036118875080130ec40a5812f06c6105c004800d2191002609783630296105c0044fbf87620d747df4fc189c21442775c14d02fd39ee18886be9b7b171c13743b9829e0ee26d9c3cb0d4a230a258c6a50961353e24184768a8303ac164453d8a7a15023efc14f0fbd34ee1228e71016609c41e59186994f07bc7754c4d817e04dc031400980120d2a624cfc100c5311e1ae9048988b082c1374c4381861b92620c3af061a0df2016c2510d7e0f2401680b29873182c6a74c1f81d636f23efc3b30fbd304e0a6822f0dc1303603782350ea1043e0b0810e8a5f030c032431f87860c7a294c52f0a512fd61b083651dc9)) (q (ReplayFast.packedGroup 6 0xb225dbc5511c22193c010850b0c8a18fc8dd46c994aa2364364483183ca36444184b1984820882570c4a7195a24c4761451397e6038407f804f0a25297658c8a4a8c4300842a886211136014c6cb8b69056118862de86470c41144e01085510a26143419f90c08d932db45db8ae10cee29542de86c9057a154452a8a5d1bc92fce67f81331b9923f647e85630af2247a47ec8fb0ac223f2364c55114aa16f45db8a5d17e61b2252ec33921e63fd2364cae114ba2db45db8a550b7a193c2a8910d0206439c30f82fd0d2e1724660848312621b225b4c5bd16d2364475c81c48c4313941588d9122a21882886c2ad0b7a00842a8910d066a0cf46cb82ab0c7e14347fb9100a21b3f2c2858c850c7e0aaa6f2c10319fe43142b18958976f19dc52a845d0b7a41b2156c551208d0aae1568bb7055529766f28a5c976f2da46e14ae194aa2b845aac9590af2268259bca1703be4702570c3470536014c26f86730aa20cd450b81df208e0712531c6710f061af46fb49378ce20bcc531444b8aa23bca218c44b086224da52acae114a518d631a8bb694a72cdc52a8b3716aa294a570d10d0eb215448808b2105b609e43399047237e1af4570456f8ada15bc51451c78136027c2564cb1813632c2827c27905b62c84880859b209d471632883e70c95470e19d8034a38319441f58d84a37f16d42f0861e94c3297c2188a60a37b1a44313518b8b7e462a706c673142e38341f4831121ed3e8e15e854784f23e8a274c5490a8e0f1c2745191844246441114c538caa124462951bb82f6103a8d5d1870796201a357c27905b61abc590510d8cee1c127d1cfa30591413613c8ae1059137de13c89a905d62b8644a82b09513124c21886c893831c144ba89c5221a26fc0d88ae10faa27042e3901b138527064df81b1221a2b843ea86c3134237dc4e08203221616ec360904b0b9217c42f9904d15122af41c48253058e023c1654df78faa1b0c3e787970b9e22346fb8a88a2f7116c762514785763b12886c1b11391108e0898422a037173480d4ae18cf63f7c32d8ae0a20f17c42f980b2a05317c48d583c1210d40768dd90869ff709e40b482c89cdf0b8433891871cde201a5a3c5e30b6a443480e86430c7e2d1c1644f1984d2188a737d0292201101e218840696ab158c5aa41b1836237463288ffb12e933c668586a88f571e543d58cf09a7b19bc3f84d378b7241b2079c0f3220e00d25bcc15f02492d2e25085fd0d59298e25086aa948b1aac5bc86a88b431914324917a836326840d885a112ea0b846288ce30cd2443469e85c1216a058c84b8dc91ba2007c02991308b4326dc4d082e103622e2473785a1137e1be44e282b3137a298c522827713192916396895a8b43268417081b118a23e2467186690c9a2e2408384a105da02cc0c28305167a46bc52285ef0b423c648a341b1936e26840d882e11ee634dc81891bd169534de4d081b11a6e0b847b98b89237a40645a58f591efd46f617082bb0ce209e4880918704fa454c8784ac784d22b1a69bc9a1036234dc1708f73237a0aea69bc2e1171240645a5826904c2060c7388d37016546f608386711642461c13e84a102892b1e7bf8e711a6d1e961708ac7158906c64d091bd05c22e240d890191696450c067864303123d940a0859c836326848de845d05c2164438282bb0f4a16743388279100e120c3a28f41036146f64d081070b3946be43e8145050206c22cec9c7137226ec47186590b39041e24e81068007000c8d74875800621d2416c00310590fbe00183ee8fe3000c3f8417b800605ea737c0031cdd450e0019142811f000c047502d800640b21e1c003078544ce00191328bcf000c2f3402d800600b26a0c0031a813c1e0018f069a77000c69d50a78006429a6c2c0031b092e7e0018b9ea183000c8604ed580063b527b8c0031ee124b6001892c967b000c59e4e538006394a738c0031ce139660018e589acf000c6b34abd80062af26cbc0031b2d34ce0018d3296af000c5ab48278006209a89fc003227d44660019118919b000c466500d8006403284bc003212d3d1e0018f469eff000c7bf4f4980063d22059c003016500d6001803487d7000c1f5505b8bc63a5c10186470c7e416c1668cd50d4d101e2468406a3773d442a74d89837615646c4501b8d86406c308442b885619e252ac56f0aaa2952779c5b50bc6187a14cc0eb0531334e0178cd29dc7162c40846178cde185a6d0cef31dc6118c6d051b58006174c0a190cb071616d4161902d0b5e3d1c04187768703080c1c090daa36746cc16185d2a36716e41c590d70b5e139c81a5121a196191489045a19f121684165512189060e2c86b82c308f10cee19d8408968f33542d5492389063c72449c923168d041e56286370c82041c0a1814108fe11d44499120a28f162c31450dd800601cc65c803507d60cce199915c821f0bec08750bb81c2048260fcc1f0241149626b8524a16f0c2c1974e639c4a07b47314ed9936a071a053c1d50abe029a74ac5bb0b59337e66f81ed199539ce17182b09b8b193c85b4db58902437267bccf719e5355e0f68d56996f42ec6da81ed1b8931ee218840697bf02340314b61880a360a5adc66b0d19136e2698c7a89b3136426d4a95840e0b32547c3e717011fc61708b89228d155e2ab87f117be15c45b047f18aca) (ReplayFast.packedGroup 6 0x27c1c88f76953f093c3544a9d80ee01cc1124a9389ae175c6724a8da156165c84d823718e5274e4e589d3069226da156c2ad074529ee19c8db494eb170c0864a658b860cd45b94a6191c2256402f89a094bb3d3c0114a599aba268a2a0c1231f8e3cec2a04a5589ae20fa529c5bf1e310ba61748ffa938319dc4e0487380ee21ca2abca530aad2946064919a925b00ac496417d818e05f2413c827093b138c24e42a185423fc2523c3e91a4528ee2018102945308c45a842ed815a0bb200bc0bd002d27962c08d8e925b007489940c5818a304a490c14f20c924561ba9062846b2e245cf417d829e05f20cfc235033d16de2db8dac91ff2e2485348fd971224b2292c6630a490fe61fc898e9057275441589e48b4319042d048fb804a3b1244dcfdf20361f5242fc2e119e11f2654e8b388eb3049479d815f06051af624185c707560e84043808507062af4853463585c236ba310c6490c86468c8c145dd90be18d223dc14108f611e43248dee88f7050423d45458c7a15120f0c65703c1112e5cc8491164d0bce1df85dc855b007c04441e18cb2196c576418b83c2062c89541e1831615e42b089668317062c225805903c20bcc33b89c1055a26822cec2bb0fe1112e2a8844a8ae7171c83641e183c215cc2b68579031615442258a8c8a2719bc1708b2b020e2b1435484e582d246ba225c4df0889107e24285c120d50d161ba83691d59062e0c584df03c20bcc22583450316137c0f082f30aa2112c80181b500b213942ba8a3b0cb6107c47d44e589be400c0da8adf0cb6107c490444b8af215cc5328551200606d402c8a470cb6107c47f4345967e15d452842f383c20bcc7b78aba85e707842bc8573146907865aa82ad03160a6c1a380530aa216f432786971bb23fdc6428f67058e0b7c1a2418b8cee1c140c582ad0eb1062e2b78ab90af215b4518405994aa07843388059031616dc22582f30f690aae0708ffc831701640f0867114aa193c33b80210aa2167415585c5177a070c70882f31b2e00d41f587b50c9620c428187c901c2103c6da848503150aae0f08a550ce20aac3da859d0aa2137c7d08a170d7a1e0a179c4df19590aae2ce8a5503c219c402c85bd1bb2154464284e51f3e062e0f08a551fde23f402c85510b7a3844338867708b62db417982bd0316144c15542f38b7a0bcc2f58fef0ce20b8c8c38f5b0c41167652a8059166e1ed42a88339172d139624091c50a062eda24ec335215d077e8a98a9280b30784175805903be1ed2178cdd91f4207141f88f5283bf0bc40f0867114aa193c33b802109be077c2fa917f126e1aac24e80b309ca16747d185ed967a2dfa2cecdd91f420fc46c244e583c219c435485ef22fe2954178801d0386082487f41df94aa0bc402c81e10cee2984272845709be19c432780210aa242bc08e833503be36146cb803507de2dc40768d93057a46ac8c383531e860774660859d1229139652a81e10aa2070c0298e750bee42b43c142f180b237943da411d89be47241888a1680b3078452a8059023a0bc2179c5510c3d0bc601081e114aa3fbc2de86710c9e19dc2a882f10a06014c6b283351b2e192c2f682f30c4e187c69d86a5019e2d0c22984e48bdb112c3388551234a1aac18f85ed07e200bc4188d7c8bdb00842a884a51ce2189c066877685e3112c2de85511136138c2f685eb0c3d04762258fef0ce246ac17191870042154408e8053066a411c6cb8b691bb243c208ec5bd0aa2226c27185ec80b329540f080210aa216f4178844b0ce2047449b80590166189c06780cd15ba3a447a2411d94aa078408e8fef0aa22e5c6b2867708a6078452a8fef0aa213960ee8a5c823b15442de80211fde455c27288310c8e19c48d582e3230e0ac4878811d1efe439a3e4c6711ce644222f6c5510c4e1d5489842f185e217b48d246c9866e1f22222c339215d107e07c84451669078636487b514aa1b2420f81e11c1a171426f8673166e31b47d085091bb2109475c83d707ce28a42ba8579157528a652c85731451296652c8a9f14ea29ec1b48b5e9c1b295426f8673195b00842a88e110a16285c0ef87c898db171426f84850aa22cdc70685091faa10425afc49b0841107e36487b5083e29545af85c50af215d43648aba96bf29542a884df0d92107c2bc8575167e24845b5844501f219545af4b358cfa1f3c3b48729166a0a1a5afc67d0f9e1da4285832507f5107e52a86c916be295420f81e096bf17145af4b7181ce360a5afca35163315cc4ad41e18d9207843da4ae1815a026c1374a93963207923daca930cee1ed452c856316bd2a4e2bc85730ac22a4a530cb710aea469c53041e194aa137c010855103c217145de850b15c238443e44ae194aa154426f81e10b8a142c19a867708a600942a88a5503c2137c80181c3177a19cc3278021006a365c6c28d7f07de03b40788ae116420af20f0c67708b6295426f8673004215440f08b371f42285c0ef8fd50f92142c34a8410966f137c33980210aa231b419f8337166d0786364867714aa137c33985511bca37647d0911f142e077c0e280531cea078435e80af024232b488082bc995b19dc35e845b195a44044804eb98c9e00842a8850b0d2a46ea6f2ca550aa246c26e6c5c30a1907867d081e08f93137c19f91c083c3137c3398a1706a607843e44bf381c6))))) (q (q (q (ReplayFast.packedGroup 6 0xc1215cc2bb1805065e15c8fdf032e1f542e3901b137a34e42e382650f3617244cd42b9937a065c15c8a190caa13cc2b989c113aa13f40dd8968857326f47ef87cf057227fc39589d5087a46044e142b9832e26f47ef87cf0ed2121c798899b0b921e1c2458023112e1cac7d78475084a27541928fe913e5065e6728fdf0f9a3c9c3ea86c30f9e1eb43cb8655198a13548b089850b9a347464490f51fa2183c064815b032e0ecc15c4cc5930626f66628e6f1bca16e483689bc9caf0aec87749bd9fbe1f3479387cf0ed2195473c89bd1fb612442e48e570d3d26f64e78e6b137939e64f689bb139a111c8c04cc59cde37944bd8ce5198935f67ed8d7d22f933164c284f313823314629897c99cb13cc3958ce48cbf0e2c86d83810c8a197a6f2c5b920da22c42438f1d0c7218f46f28e73840642c48cb910b157939be491863b0c7224f66a990cb0b9224f2736c2030d8217cc17a4e6b86563212673c18319cd350e87e8d430f2939762738d84975f16d46fd8247175d395e1688e9897771544779818a8c2f0b8430b454b8672152a009c1ef002506ce27581b289db13b45dd433387d20cca079ca4701e515562aa8f208bdb025c2f64e518092437271ac47f09a10bce11e82f28fbf031c3ef4bf385022fca711ce6f1641197e8da91b32241004e1d88012811f197c7f0407580ea023a672cde512fd2cf68d59187100e19c41718fb520a2440413c8b2105d207f443e8b3d19ca342c11386911c3b14f48264e0d8bda02ca1fac2031f9a0fd26fec28d1bfa37226ffc6770b1937f617081fd216a40c484b85eb1335379e7bf8622968b2d1447e4d698576406269cc65512d634e450c459f8b3e3f6a56acd69146215d456a4de59fbe1f3c55a8977230225d26efc1e9049a0c026d7cc2903da30d21c6c38d004536b67bf8abd060111e603a807908f11b1622086c49b2709e460b4d8796ca21d26bec5c91db535ee22d8e869ae30fec7f480f911d10a9e8808b2122a60a9a6afc2e3230e131c1824d5d9afe4662153c59b054d09ee3388cf0836709ec0d94d2385c619c48a14cf78c7e19bc2c7900298a70f346294a21857628825a3c2e1168d2d460c18b5099cf06142f34ce585c20c147ac9031212d33164ba844712f932d605e8fe4995b0e2c86d4ca9894202ca64ac38b1aa6180402e4c7da2a631f2135cddf04d532162208fe898e715443fb818a8def431c37b4be983ea443a429c2cf036102860508097014602948c98852835b334c0d648539bd6214a5b2c09b16c92ebe2f1866f09ce40725a5c38501651eae3d591608fa309245e58b808d8f0cd453a45f78fa21b1a172c2e50bed097e2e0825f0c452c160b98be887b30f644e583e113990f661ed83d913b929ee53d8af10cc62c1253dc6650cce2eba001ca7b00051bde7368d031ae6391c37b8e9a953f219c18242e7815a02bc1738b4a83d707ac8a68a9e98e311740128cc098db00f48004c43825a32a2054c315015116b62f385ac90d3310c434438f806a0e3c816452789a6149a621c6451c45304e192871e97b316e47964bd7849243245e5c0ad0412059a0b5c16b05910bd6163816705e92f0618c8fc90b552e7e24385b9173d2ede05881ea96372c6c1b78bc097230d245c6c4371d5d2c6e76683671d9d1e3e058878e89ef1e8427b4a57971a2c6c52b43238c920c8a300c09d013e18025c6cb95171a2e42225c44b176d2f1e2dc819097830d8476945b39fd62f021e0c3c10b652eee1c4905e9573129c55c8ec29763373c0968d728897112c5e3848d17612ede2258bd6973b2e748938bcb091a2ed25d9cc0f0cf52aee55d837696470e2481e45958b2a45d247dc45d11f52a265448b22966f2cdc1b783731d012aee55d83409747022406f8df896d73314099812d19690dde5d1837716d52e960ea88ee91130c648d6888897472dac1b783731dd12e7e1d08319059d2a1e0188340889b11342248a86973735ec6c34b6b96d60db41b88f0c96db17841ae8de71bf524e67a891371111090e121826e912724e4449454ba2ba208c1f540898a96022249ccb6d12710ea624483a896e3129c5b8454d9c8604c46ac43ab8a9a0eaa372cc430dca02dc64a4b999732146428d8eb4973338f428b8e4895130dcc1b78e4e947328dc5178a2d151228e25cbce3d06ca39025bfd0850b592dce7a8853111112dc67ae8ec296d73bbc1ba8ee496d33f8c88a830496bf2d7c0f681ef1bfd2d7e71a81f31be52d5670e83651c2d2d460c28e70967f2cfc0f78cf6967f339c0958d5e9673141c3864b379d063a3a593ce0306ca3812591ce5106da3972148c507052116560f78e6b0b2a39e2405c36710152b7672b83651cb92aee18881dc929b17344a645358a6a0c724a1d08103de39441b08e5690cf02740568188800b030411682590e461b3c38980048fdf082c638454b8fde2b72167c2cf0a95046e08d837506da3a9a1a2c3451575010e02188671ae124e64a18449085e24e24a1c943086e2e923e4c7c91e363a4c3058f0c95773afc1b28eb295732ae455d43238c8e0c8a576d03f226e184a56fcf3b1ef21aaa1d5c3ab1d452b765918b6a95772e8c5ec849b17752ae65cd8bb317751f063e086148fdb09142fe43ab86c23aba08dcebf06e23a82044c7ed16cd000e08d8823067212242e18dfd0756012c00190a30112) (q (ReplayFast.packedGroup 6 0x3ed459082db06020c0c134815d0bce36b489a83c3071a0a9a0c8c27d1b8a07ec02c819104fa3ed43368589038e08e46148f1c84733ed40e3866d0322162413e8f1d03f60164880820704f2064443582db051218dc6278c35056208e416b87390e2636bc29142d780b20b6c62786390c762c8414482d7127a166a0fdc1911f6a19b45d5864f0ace16240e384ad1851064613e9101040a3ed459082db03222eac3489087164617c42d84191a202081413c8df11f6a2c8416d8191164607ec05944ad8f662b5a0c8d1012022168c481827d1f6a027c04d910116ba2c8416d86970ca2193c0a28bcb095a06145028305177e06425e5c64f038e194404d90c9179630ac6138c2117fa1a645274bcb8c9e063a481c38b120618ec5d5c27d1e39240e59081410ce609e4273827d2202081416d84750c961a4471b85b18b620c145df83a68b631a4484b83a684fb1a4c49182db16423ed459186930d2a09e46f8866d1c460a9c2cd814521922e0400d80311cba09f431f8bab05fa2d3c2d8835b1a6e121c1c984570e1a2aa44814bab85b62c847da8b23028a1a4c13c8df11702006c0188e5d2202081c4358dd90cda2eac2c48bc59bd625525d5cb211f6a0b6c591814500361a4c13c8df1170200c472e8dd90cda45ca591cae11985285e0c58f2a90b71ddc7a291c68d8f19dc363416789c2326c327865f04063a5c86d8b2311fa2d5c84790d31ce6059c7368b811cb91ae6346866b0b15093e26f85810cd6285c42d80b1049e0d4c35c4ba38fee2e8a4f2c66919c62b1432685c51756076483b89e497570b841fa85c50d522b145d287ed013a12ac1824ba587ea33c21f0c2e30ce2204a04cc3e10131204e13c8c7d2099069e2da820304ca0a348c881a704fe39ca318c63110252e760c58c8896ab2d541b98e1496fb19042c086889697070c0e0803496832d040fb81ef1cb52d0674681f11c612ac605f8066915722ac5584af9999e04a46a44a7d8b02400a2eecbc515f2075453e45b38b6617745d54b31890616e46568c949653434c32390da8133193c32f84e1230a080c64d84ed11fa2d5c12890d302ce02645c08b409627062c33d4b05822a352c36e4abb8f9e1f343c08f271af92ad62989136822b0ebc3e340118de21d3420e83bd00220452546c03f00c639f405f8dbe8bf3334c7a945b38bba16ca1d2ca8d0bf207cc0f79056826304d41d2813119552aa65be8cc0951b17e420b8d571a8d2a1e058900694eb2e9446f4a2597d2389c0f68e66942333d409a8b3e940b006c5434271819e09c24e0cbcb028a092248fd1291e963e2248eccbf025634fa005c91f001624724decb2919d924964928953069224ea4a0d03f226e1a9a47cc3391f950aa632082a891ef359408d46038b4e180a458cc39149e173c86241b3840206ca441d097044d21ae8a98dc3058d20ae7268302864f12441934827977a00d40e1882687d7191464c83ea8f9312447c98f908f77120c876479b885e34323aec0df0f911c660818d2f1e0639945278c7521891c5e2708b7e8adb24fc081856c8deb0ce453a461d8926187235bd0bf1aca142a30ec4bd21f22cc20f2c1e519a604ba2d4c61d0b11155e2a885570ce637ec2d4835c8d5f0b6c153c2a70ce61aba2d4cf510b51153e3dd8b0509810f06273910701660f042a745d3837623e22d6d0fb22d51666017801b0062470422a456f8bae350c88187aa8adb461c5ce8d2c8aab43ec523451388b6224c78b42a98c8a192415444fd8886220a21ed1b708110f8613c82eb21610f6624483a0877716fc2d685e7040a2d2c2d54389a196354c86b85d3196205a443a4329979e387a17ad107222d0b9e03b807304450ae605680af0c050a0e5548a2483f7441c83441d7871200d20dec3c707921ab20dcc45d1575065e0198d068127024c530409984060bd2049c0930ada15442798099208e270204cc56f012702642e3906d0125026604c86590cb62a9204cc099032e024c26a86770cf6250479a87cf064a0a0c38b8d7b12f20f844bd4197812612243288f41032e024c32880990b261cac28981071656078417390c9151e304c4a04197832e2622049c0990572024c26a898f0cb6349c4ae409389aa075c32d82770cf63cd44a087cf037a06e419487ad0e2e42ac1ed83df0d6e2a3438c875d06f6024c1dd81fb0b31075e26a8995087a13f40eb42b985720b840838b890aaa0ae4083809909aa2ad433f8d1712e20f643e782830cb61c5a2aad05d158a0bb4250849f1c190ae60cb84870cee26242e386970206293c15c44fd8376255a04cc0990b8e41b404c84fd032e1e6c50e86f513fe27544cc8a19087a196c33f87cf0faa1da4361855505c218d4337848b0d523b5c2e4817310d6184237ac1970f3628741708f730dea1f3c3b4855594221554415479b8b8e065c243905d0d2e243431e865b0cf61f3c50e8781158a041c7b2848b13e60f6468446f58dea19fa27ec46b032e13f43cd899f0cb619ec3e7876913b627e45028c7711ed1e6e2418de30cbd13f62e3848711621a5c31e86391ce511ae17083f48133026469b89828133065c04c8989130616e44bb897d087a19fc6b087cf064a1da43c08f7512f60f6c8b7846b0aaa0de48b689808133065c4c48983090e3c7431b863d0b720b847b2918d164a2b143548b130b4e06147a283a10132) (ReplayFast.packedGroup 6 0x33c71783b30b6202d488d86db0dbe3f3c36787650be23ee42d283d10c0a09543878495188e0d3c71d85150a0e162a0a7ce45029e1a6c64841c982e616c404d86cf0a45053e1a88e3d1c8a16c472080cd019638bc6dd85d91c7e01c40a78e490462182c3ef414f9c7e0c3c0658dbb019a38bc7208e450b6217240e4814f1c7507261d9803f022a1f4c3b18761077207dc0f987490eb608ac19887ab1881053e71f8071019636ec0a780cd1c5e39042d8809f013a0724716822b0f961f7c28a86050c0217f481e81b08393013471f80cb1b7603347178e41013a0d2c2d28211215a072428385b68b4b2ddc6368dec86970c3c0388e41076616c405a809f0136027461886cb0daa1d340628765200a0d2c71c83d50a2a107430286010bfa356435185a5183d17662ec86d50eca17922ecce41076616c405a85d9079d17962d88e410766181a2ecc0cb1b7639041d985b1016a1d7c2f280cd1c5e08ac71682311c921be472043519c8239141d985d906a238fc3768c91019a38bc118822b0c72392471687630d9e1be6042839717ea38ec5bb90488ddb391434dce410b330ecc88d86df0eca18e2236c5b101361a6c7bd43519c820ecc2d8809b0c721d8c3b086cf0eb61b642cc8e2f019a033c6488dbb06a211b47bd469ba176453a2ccce41045e08ac71c8e2d0b321a6c71d45998dba118c2cc469b813e42422f8cddb1f7117667208e450766176464880cb0c7236ec72083b30b6202d43af85e58bca1f6c2f8914e8c7316c47208607816a0f3a2f2c7630ebe1b3c490800100c517667208e45076616c405a806b0bca35640ac85d88bcb390472283b3016a17942fbc7db0be322546ca45e58b62390405a8f388bb73d4471f45d98dc23ce22d8cb97013e16c48488e3a8b630db472045298b4e0afc18f8529235116ae8178d948b471bb46ca4599858636522b6cdbb0136140a2abd14f02660aac67045239ef6140e8a78133078913e664884ed8072136e05a807e88db453c1e2d0bb19c10f0e6ca88951ab10efe1a88ce082ff36ec8a781330e2a3382060c703018212ec0bf43bb8762030c1e787631f9e1b3c624439398121a5a0efc0df1d950666823871d0b8a03d40cc82d9093a1fec4138bbd1872077c26f83931402077422e85991b1d0e4e47883930b9a293c33782e5100e42ca1c9c2d908aa0e4c0c590b9127d0e4e78a83731e35077e07a81990b8a1c740ef850b0c7e191c61c88f1218a172c1c990a901bd0e4e31f87e10775077e07a81990b8a193c34b84830e3a12743fd882703be070c281839d07250eee012845d127e1ed478d4393987223c486285cb0ff62d5c1c986530776082c8c688fd149e0b4417b869d12561f9c01285f7127d0eee8b281f9077619a43388d68877723c461c90c517861ec43f486530b96293c34e869b05a20c041828f59074a0d6c34281dd1eb90e4e5ab864b01e211544948f6509f21d720efc5c5177a193c3fb90030a3e3f2c47c863f064a0eec86288f10d2e1c741c981df09060e7411281f903fa0efc132885f1872037c4588bc31bf21ebc4ae876b0df235c421d8962877f1c7447c83bb200618fc22a89290d120af449f8c731d890eee2e2851f177a0eec418904711f2400c31f871d12b2431c3f082bc877723e408190030c7e3f2c2e2851f0fee2ef432783bf0e3a0e4c0ef825d10be0f0c4b5895b12c60eec59743c397460f0c2bb856514250f0e66d81ed19d10efe80186471f96171428f87f7177a193c4358393135a2a1c3f68959135e26c42e58df88777256c2ae8966874b30e449f90c5182a23c21c9c697073a089a03ad0b104063a641c08fcd09da190c165910b078a3b5479b8074871f17141018716871b050c1c74385a12e372216cc6f9136d0b5e1d28b5e855f124c1578840854f35941ab803102462e6a13ec65709b602ea08bc01d022d08e64058adc840b181c1e841fb88be129a0b2c45d20fd002e5909101040a081c13c8df11f6a0b6c0c886050b6a04fc00585a704720a9c31182691efe20b40b2872b031e040c0e3828904fa07ec6d58af911b909f66158db71aaa337434b87b70732323a0fdc593051209f40fd42a79be237bc6f3427d847a0efc16c86991ba907ee11e85930512309c34b846d0b3635440ab82d50e7e1d040fd83b51c3d07ee11e82790bb207ec28a831884730e1400541fb847a176c2ec86990a2a386443585211be9002e880820704f206441ae886b16420b6c00586390c7e0ac4491859a8017440413c81910b6a08146f88b2105b616ac2f2800b02823dfc18290970eed002e0c8835d027e19b40fd819105b617948808205164220b4182861b04f237c42f38169040e21ac2cd82b10c6e04fc336819b04721cac19283550206009422b856d155207740054239a202081c13c886b0322179409f90790cda1cac01284570ada0ddc2ab83591eba1c620fdc35d04d21634815413f832241e42da9101040e09e46f88fb516420b6c33684e1027e0d742d585b710d6172430d830502ba339c0fd889308b62d7c51c41fb9f4207146ec804f00a646b40a28db508ba1c344ba413f832244042d38b2114a609e46f8823902d206444da8fb5027e44042d381fb0b6a0e4c1a388890c461cac0818393164211b42cd866d05fa2d0c22e8c710e1a238a11cc4e1077507ee0c884e12202081410382791be2))) (q (q (ReplayFast.packedGroup 6 0x1b6c88d407b9c5e011403580091b763f3c3678fb90be242245bb81f300f6338402780c501a238f47428d5901da28a455a8e4881db04444dc40d199c242dc1f98100818b338401880d101c2038c6ac8d9502a228a472486bf1c7a0c2c1d8834d188e0cc433184d909ee149a03dc0091b7630c40958d5900f638f400b88a1006203b4295835680f70c2c19884f305262282006c3b50766392472c8e44801300240b9914f001a05ac0b98502801b05cc44a914e801305cc0998ce1229e09e47aa4001800200346484001801239140008dbb1c8212e42cc400180021b6c04d809d013e425c27c400180f6338404d809d013e425c64880010b621b3c7bd812b002e356203dc09b013a027c84b8c910072033c03d80091c8a000432186490b62390404b8c3101ca44b46ca8155018a049c0d2817b061204dc6c681cb09e6141c71d90750e960cc209bc0010136027404f9097192201ac01c80cf1c5e39040048e45076616c4372822f045638e415f8e2c824f026c04e809f212e324401c80cf0b6202d45bb8e8a818b033c04d809d013e425c64885b11c82013c0288b771c763ee47f6907480f7002400086491a9e39040048e450766000404d82c11c720b1413c815b1c5a01ec64880cd019638bc6dd8fdd09721c240bf86b480f7000416282c11c72448c0048e4502b639040048e45076602d4649401781d62282006ce41001239141d98001016a026c06680cb1c5e36ec00680171c7208bc0be85f70e05005e0758126801b39040048e45019636ec25c80cd1c5e16c405a809f1ab2453c86787070e061c2c36780110eca2a340068e3d14a238ec1aa85311c91002600085b1001236ec060807b1c76005c01f8178818305340a58e390542356203dc0091b7601ec6ac814b002e000472080b520ee38f41d881c9019a013471780c50d9e1d4471681af018201c40368e3f1b2a03bc6a040c1800200246dd90771c7a07240668e2f00f635640a58e41076202d400b804d018a1b3c3a88e2d01820afc71c40c5800239042d2800d034a4442060c0091b7641dc71e81c9019a38bc72083b100f635640a580170b62031436587030b4a003435a8507096606c4658407b800203ac7fe40178ada002600086470c86026c61880091c76005c60f8d590a9a04ac2638fff19c1005e04f809d0136425c1a88c908013027c04e809b212e324472088b70012365404d809d013e425c6488e4100d6025c89f8e2f0002191c32185b11862307c6ac854d02a228a47248db31c7208bc72085b100d628a472480010c86026c3238c31183e356401c911b002e2c5c36d8e3d1c7e1b3c18c85310be1002604d809d013e425c6488e41000216c488d81e70dae00243a184c716ca335422f807a801300242a6407b8dba38fa006c5b11ef62ac464880cd1b19002613c8fc68003003471d82051c860d2c64880cb1b7604dc72084bb019a38bc0a785b1016a026c04b8c3100f638f41d880c11c9208c43058a510012249c3af8d59000200ec01e80c50dc204946708ded1c72052407082a51b2a0c540bd847121910306720807b1c7a0ec41a58c91040a390c0658dbb019a38bc0a785b1078a313400080c1077e38e2060c137029a031406043c59c820d2c64882051c86032c6dd81370976053c05a86d10e120efc7758e38877f027c35284b11c6a05ba006c2051c860d2c64880cb1b7604dc72084bb029e16c40068a8d07731b543b281150bb50d462d881e6869716c41a581e6869f0ebc71f434b840a390c04d854d026a0f1218fcc310d2d08161028c911c8201ec71e83b1029e16c404f809d012e07246dd913f1c5e0d3c196834b063e38ea1a5c1b5012e027c04e8dbb227e38bc72083b1069e154401c85b1016a0c2c27686db0dbe3f3c3a48765188e3efc1988ef707a2198c29387a111190cb67178ded0b4a3fb403e431f8a0e06c446141c9992200e40e486db09b5081603d8e3d029e16c472080b5019a032c717831f001a38ec02682050b4a018c7d9803b1c8e3384202808505210816720807b1c7a0ec42d880b50d961b543b283d10e9a053c03d80cb063e003471d8dbb019a38bc7208e3d076216c4302860b1c92081471c90350a2a40141cb8e3e840b0b4406282ff111d00360658dbb019a38bc7208e3d076216c405a809f013a00fc1028db100c6145436586d50d9e1d0c3b2800d0c0a182c72490350bfa38e42c9814d181a310471685a71c7d003672080cb1b76033471783b10b6202d46188f1307aa38fc2598cd51b2a01b40a480c5001a1d4471c8e490a5238b218fc5571b75081606580cd1c5e39042d8809f0136025c7238d8d0c1a27146998a4a80f7053c2d88e41013e30c483b8e3b0696391c03d8c91019a363471790890c1a1b4c19687a91c7e0c6428a857b0afa0164049407b9862027c0a7834b1c8e41dc2d88e41016a0d4471780cf07720814724807b0632331c71f86a11e26181479b4205876a081203dc07b029e30c429d831f07450ee66dd87630ec21b3c36c846d077d0c7e237831f178e2d921a8c14f1c8230c404f834b1c8e16c4129860d207e0c744e2853f0c490d2e29a903e829f390404f809b013a30c472283b3029e12e46dd9097019e3244717834b1c7a0d3c55a83590b4214aa1a7c5b11c8202d472385f10c1a44721a5ce450136027404f8e41097236ec84b8c910072) (ReplayFast.packedGroup 6 0x1161e38353000e291c03d40419ea20104648800719c2011471d804700120182033c45f072101868bb87c2808b0e5c01f8c9080830e6c1cc831e807f001c6708067007e00240038ce10082390472183730f8500fe04680451c8202f40038ce10082002404087c30db62e5c1ba86cf0dde0c4483b8e4700c203f47228e7b07e600a48a2835706a6114c6f6803f0c2616040dd8b4f0f7616ca046ce41001222dc71d407b80521152033c0d301aa0f0a022c0451c861814720800719c201040338e3f075e0dcc03d40679ea2011472186051c82001c67080411c7a0d8c1d8807a808b001c670804100121f0c7208009116e38ec30280bd172e0dd47a883111c8e39fc04086df0eca0f4c2598d650b06116a01fc00916ee17ea014ce4100520c441a983ad000e338401d84b31862011465a803f192101160148e410622280472483530162000461886050c1638bc01f84871b7a3e6201fc39f1e5900a671d84b301a23902008ce7d0f8a0452003c06b0122001c6ac80e11c82004403380448023121474284d0800f390401480111c7a001c71d8c3102020ed44008e488053001c71d80911c860dbc01f8d95011a36ec0038e3b0122390c03584b3001200a4368870901724094648408d800e38ec048806b000230c40468e4502c613147208067020232441da8fa91c92087443a8cb9087a3942046c03f1b2a0244721806b0966002420a8bd10df63d5c3be86d1089e0fcc0048f7b008b32e4648403f800e024401f912d1d0e040a01fc03f1c8a02447218415000e38ec03584b3001236ec01486d10ef6113c1f98102807f001c048806b10fa43dc0814029807e3132008c0071c760244721806b096600241af804507e6121420480e70052356420b8f830ef21d3437880111dea036c72285a31c7d00a60358045090a001c048840901ce0fcc71d830b1c860d7c0048e851b7612dc0144045808a324404680c51ab102360488e43000e38ec1af8417137101160488e43000e011471d40079c82001c71e80911c8600241b181090ec61b3c0468e3f072e3dec6484109800e38f40488e4306c60ec403584b301860f3a046c0911c860d8c7e7808d1de9001e72080071922019e00480911c860dcc0f340078122390c00480011f520e5c7208e3f075e030c1b981090ec61d84367875b1f62018c0338ded000e1d54108837d1b1a39ec2ca41099c820244721806b0966030c1b980ec812301ac0488109021e38ec02884050fba121c2e18f98821f39040488101075e176a084c06b0002121c7d48091020610145f7409180d612cc0048e3d1c822e5c1d880c3020238ec1dd83cf0a2a1d8c36780911ef63ec46488ded073e121c28390130b19040603584b3001239f43e287c681db0e5c1a783ce808b0114004836f0f8503160708cb8812300243678f7b00ce32446c68755218d01ae03584551c8624a4035c0091c8201ac72183731236031471e8091062239040358e43096a40dc72240919c8201ac72180c51c7a38ec743809101a300241dc8e7c818b01ac7218e4106c602344dc4091897612d46dd8e45078e3d0a046c413082e39141558d5880d739042028e3b06da0fcc004803f1cfa1b343a390b7065e38f418685da8073002425389311c8900a67fe8e4480130024720400d820603fc0738408801300340048dbb000200a40ce400d801a00246dd802901a200040048dbb0052061c035808d012230c400680391c7a1a5c10e821b1c5e2ddc39d85a4805300e471e80091b76057c6ac816300523912035c0c5001a00246dd818300d603467eb919d19c2006c09581211ab101ae618800d018600e471e83b1043a1a5c10a821b00d503160048dbb000206240af8d59001a30c40958ce11e823f5a035ce2f16ee3db47164039801a00246dd8c31007201ac6708fd70b8e03140248f5e818b1534139807f9fae0124810902680d700e471d80091b7604ac6ac815f002e228401888951b2a30c409282a906da3d448228357137238fc1e38c171c8a11f40d88463169a124c5824039801a003e618800e80532e5c20e89b8801b00a42a6800d1c7600a46ac812b19c210140288108805300a40048dbb0002057c0928121112a03ac01c82a5059100e66b582fb030d00a60068e3b1c5e324401c86050c1618347248e471cf638f45cb806b005235640958ce1227a141c1964029801236ec000815f031201fc67082d90fea049445085910b1e00bc01486c880ff03845b04039801a38ec01c806b9c86153409a8fd319c100e603f8e470002003471d80091b7630c401c805f16ee2714283913d19c204ac6ac815f0312132431681c6807300246dd8001204639141d9807f1c8e003471d8e2f192202f40358039172e39ec7248231018a12cc11d815502b20f0a062c189028e096a01cc039017a4474297407f800238bc64880bd001236ec2a88bd506ea17c44e286d50c4a1d9403f90231c8a0ecc1e8407f804215442a6868f02be296c2f3818a80f702f486a807e801b0db464880091b7601ec006810f171100360048dbb001a02f40358c31021e38e406290750dbe1b643b287c70966402c0a3815f0dc635642a691230256083c6708a3b0d2d03160048dbb021e38e400680bd00d6000483a86d70dbe1d941e8860504de08a411f86e102ae054c6ac8d9521fe3f1a03dcc91018a1d24648807b018b)) (q (ReplayFast.packedGroup 6 0x3e74080827304e2097c34680f50c822d6c79f8f9d000207544ae8c9f21c227f42538a6b1d8610cc46d427384be2d6c79f8f9d021225ba083c1d516b63e74083427184be2d6c7ce80f90212236a12fcf9d04be03e446f425f84b63e744c7425b8d1a190407a9032849f3bb419588ec83cf19343dd89310bf200d40f3804b194109262d68352848710e42b98904847b19c44d482eb0f06022c0b48d870d5108ee24689f8846f132484f423599be07cc0f78cc8843714c481b8612829710bc10d400d893a065a001c339000645e4027800c8293137c2c082e51676052c2878149125a078a117c555067203841ec400d801a104202ec4c900b908a63268f2e8133059c2358098833b052c0ce42278b0a411a10ec0f912b9039e79480e684370f3430e421589c21112102c63b0b41077e32d8c668393164c5ce41af80ee2d5a075c00b0d65031607580c4833b137c53e418783c229ea0bfc25104bd05f632487d0800b07bc002417b80a60a420bcc09b0bd905b6005904e82d70a9c757414b8b02052a0b1c0591fbd0556149814482a72dd458041518a0e053e1ce8dc8829b15fc5b6414b893a093a0a4c66b0b02047428741379022077a09ac2b51aed04ae170866f0d5217bc69e8279024f31fc826412190fa425208acd2906da344a003ca99000e2a6a088ccfd0d0e3492087c489213d04260ea8107800204064018dde81fb041c53040ed962a3202073d16707c2348a070c01b14b9036e1e3912481b315cc05c40d78b0242e206ac2471f4e0882068cb791e760c12063c4df0a3e030417840c5852a048a061c2d9218a0d2447340c19bba143205fc50706462d2a042c49f09423dfa041c4e30a210176262889680472e6477c401b8036120c76c8483136a120c2df8085010601741c3802322d2161a05ec86f15b102e62e9890680bb006c2df8483074e017406580cd01723f9c4b940b98b7e120c1d383a1010a006c041805d019a188c31380b90a66145473d8697031e309460e8c230026306a041c5bf09060e2c43490391b5236e482f85af071a050432285e708ea020c42d40b98b7e0e9c5bd805c81230ccc8e140858e56120c2df80850716006c048869700460e0c46883870c7a37bc31e8249003a01dc1a08d1b233a25cc6e38d32812311cc01140858b7e120c34b85bf0eee18ec849801b0586120c2df805d019a032c787401b8b7e120c05c801b08f61a5c02b8091044e088404288750c45024600d85bf09061a5c4da80b9012208443bb409180ae18f444e85bf04460b1c0428f470c45006e05c85bf090611cc1c1801b0d2e18f402b8def05920b3488c80850121006e05c8387070611cc03c85bf005e006c14082351bde0b3488c900d010a089c24189b5052502e624184790cbe008c24185bf16dd02462df8223044e346c1008f06811b06140c182e50bea02ca040c83d0e36149203dc3db157501ce005809280c73fdc778405b8b9a016a024c0490f0901860ea8000809b2c3c58385cb1615001e0038a98808f2c6c6f483611e021a6478240458e5622fa020c8ab0082071c2c882bd1c15010656a8ab2807333340f98cec805336148d14017860e090c18140119cbe3c542908efc8013398428d8efe800f173c2e68a90800339040208e3f000238ec186800719c200ec00480c306da39f400888990d961b3425984f30e8601ec0d886dd16923912000c001062200a41a983c71c8a39045008d65001e36ec0208e3f001230c401c8017112a2de41548d950a5611f42318e4706ea246201cc001078e391472080c31c920eb428a800719c200ec0208e3f00e200246ac8159008a00e4717860b04620bcc7d58e391b1a2ddc161850700a6419a022c159018639240208e3f00e238b48ba823723421b8c3c4875b0bbe126c1bf40399c9200041e38e451ab205640618515000e338401d800f1b76010471f8071007238e411e82f30c0a2efc39a8c90807302c417d8271231e1ff43c740298052390400080451cf60c441a989b9078e0dcc721845b0c2611540208fc3007100a60148000808b390472383751371000601f800f1b76057c0008c83030d00fe6ac8e3d008238fc0038ce1001200ec0228b97007e3bd2022cd591c7a107420b8e451c862e5c0078dbb098e058c0038ce10076010471f8e3d061e0edc0048e410186018c36586d50e9a1d0c3b28f81100a0df41e885cb08be3294724403f8ea61d5c7ab86d517be372a007c03f192201140078e3a808b011472084b9008238fc0048010808b011472180411c7e001c67080091c8200fc06384bb192200ec0088373189a38ec36a876501d901167228045172e00240038ce11c8a00ec05f80630daa1d9436586ff008a38f4720803f1922011c6ac814b00c205a42d540479c8a011c01f8c91009a01cc72089b9008a38f40208e3f076e0c3c004800719c200ec05f80630d961d341a686630daa1d942128071000230c40b68061029203040a68d951c7203a47e38f47054a392418a851d006a064c35880d701b21f8c1f2406180e6010471f83b7061e1d341a6807100021b8411480b3079639242e883d0808f02fc004800719c238ec02380411c7e011471e83b7061e020403086cd00c5020671d80411c7e002425980111c8101863a3875b000e338402380411c7e01841bd407b8e8e1d6c36e80618662117c27981b1094d) (ReplayFast.packedGroup 6 0x13c0d38f9d01b2012c344800d0cd60d5c3ff80c501a2030e5a08cf51422030a062c7bb0d123d34335863f000e003431489290b8e3e7417e825d04ca082c5bf80c5117e06640408f5d1a59031685783770526238c0918aa88097024406c804f000e3e7432686830096035c28385010ffe045c17e821703022ce44718aa919160314325418192723d8208bc929034e3e740688117151207bc59b40e592520602025c0d90f76193402780070d0617e40cb88bf0396012c07281dd0e1a06c20eec04f012203642e38007032e22fc3dd864d0d0617e40e5804b01ca3e7414981230fb224a40d384a703ba0bf455481e71262093c47241dd8446091c0c0c943022f2cfc47140d98b8e2a743dd8091009e069c0038f9d0c9a03647bc84a71e9a2d9431484ab1552045c0c082f71f12238c55a81ab96aa07b411c4181834e052c18282d701b6394a08bc1ad16d103660038f9d01b2035c87286831252045c098817d848e200c1104131834e398c498805f1eb9045e0d3814b000e3e7456f8c5115da247c17b82d681b32cb40d380d9232a06ec49482d91c4a017c49840d981b206ec2d989291a5903660a58cd919ae24c42168433139d0246081804f8262045c048854b009e45e2048c489034e0244876805f12e9024609887bf01b2238c2448117012243b40be4091906a0f9c04840e59ea20e8a048c48922ba02440728b550c9a3594335852b0d1105f608b84891a6e2f5c0be833b1ec504c62448333034e3e74870840b082219246458a27067243b40e381310e56404c47180b90b160e7c5aa8353206e086c29c8b4f1eb224c411a8b5f1b4e0ca40c08c8c834f069c2b98954834f3e74003814b0356257446d821d0206205c3b3873112ae044c13b8f8b19660b440d341ab91b6052c216895c834f3f1c06282c882d7219c0f4414b8072257a098c0071f3a2aa40538247233d029e55482fd014d042e46f80f9131d041e55488dc81eb3f1c1668299059500e601c88e681ab14240e340a782622d7a040c1dd1aca0dda035c1f92319013616880a6808b3c7c0d5915a8073017c4dc4007809a011400380f50d1a190479f803919fe040c87b8e87157100e6026800712d6011412f80f50d1a19045ad8f9d00d643dc081803900c22bbc487842d15c900e63ff8803007101ae4b5810915de243c2198afe809b0114346864116b61a3c79f8f9d0b0a020406a804d1252103474387bf21f6129c1ab810100d613347ae404d809a02040dd868f0b0a011407a868d0c8243dc02e8103038e333206ac04d010206ec3478585008a03d434686411e7e035487b805d0206071c66b40d5837644ec5b88cff1c0e3a1c149911e81030114346864112b6236c89d8443086e112452f90f714d90136347858504be2d6c7ce89bf009a290453788db069210dc089816a809b1a3c2c289bf008a03d43468641009a43dc0819138809b1a3c2c289bf04be2d6c79f8f9d009a2bac581890b15f60d2424984371d5e40fc761404d820e097a022c68f009a161402289bf16b6359479f825f0d1a18fc321808100ba43bc43f889d02c206240d38da513350206040893500be29ba040c1c706922e3405c8e02809b001c4e28b5b1aca1332022c0071f3a01340228aab000e01347ce804511163cfc58784f304be1a3c2a8868d0c7e190c5ad896b0376069c2b78b08808b0134279868d0ca63cfc7ce808100ba43bc13285c101aa042c5bb81970089042e51e8a4904e228fa040cf9d009a2d6c6b284f3038e0a0c5aa8aa0809b1a3c2a880f5064a09dc12f84d309e61a343298f3f09ea22443ca879f1e4e1cc439780ab036a06ec02682d1051e2b4408582d104be1a34329863f0c862d6c79f869d0d3e175c20c808110e628b40d38a7281030bec5c388da809b001c4b590ef12a9001e0408b5b000e3594026825f1f3a040400081d512b62e4446d4081800e2d6c6b28272809b3e74346804d20ba25c2026c04d04be3e744c6899102962652026c04d000e097c07a8b5b1e7e3e746b2808105220a545d38b9112890a567ce8f3f16b603d402680071aca0204148825f079a0a5449d84491d750a561a4842f1d5d0a464dc88e316a6044c2198d6f1eaa33fa040c08116b6001c6b2804d01ea3cfc7ce8cff1eaa3abc4928d6f022609ce26689b88103001c302868f0c9a3cf43478f3f0a0a4524214404d8c0a3cfc7ce8af304e6263402684371221013612f8f3f1f3a2bcc4c6834916b60132003cf3f1f3a001c040899e809b3abc89b8939009a3b1a040c0071f3a2634148808112e10a4600380f50d1a19047ce829122ba2b8a148c98d154a41743dd8ae915ce0f3414842738c0a09ca040cf9d0d1a001c14a89970c7e43ac12f86050d1a190c5ad8f3f1f3a0a8416882dd01020e3c4cc42a18602082c16342958c0a1a3c32684f31e790a4621d87c8800f3e743478b5b04be181408480070b1500ce1ab835900662eda003c25f16b63cfc4ad83ab226e24e489d80071d520dac7604271892621fc877895b02e60b443cd41a7834e465c74b90092161097e12f8b5b1301097e2b9810304be03d45ad8f3f0f7609c2139c6b90d1d01ae03581ed1c1109c6253844b1a010176326862d00ba21fa12fc68d16b641744c0425b9d3a1f0207ac25b01ea2d6c86240f596b603d434686411f3a097c13882732066042452f427396b6)))) (q (q (q (ReplayFast.packedGroup 6 0x39dc5218a71000a044c0688d728263037c128838e81db19c433482bb171218dc181830101ce03b4241814a81db03b41818301019e190c0988643054219a467b40ed81ce18dc7c780ed01ce19bc338810106020c0c5c486690c6e1a542d4814b0ace2de4145414b84c2186435684a3227d03b63388669133a19c40a540e78cde19c4080830106062e2433480e703062de456380ed0ace1624145899d0297024c4cb413184de08fc16340ed8e3a039e33786710202000418082530cd2194c073848b0d5a1724076813121de052c0a98afd17e22bfa0a9c15315062f4c2ba8bf082a701844b5855b17e1052e09886710cde0404073830321de19c43378669000203b4049817316f2052c3da90ef0cd219bc2c7810f11f5052e2b3858905162bdc2038aea826319c433786690202000407380ed0602122c35682450606033c82c826f0bc6090c0c5917a81db28542ee8153091a03b2073c66f0ce20404181866901ce058c51b866f0ce219a4080800102c60c0c0b980e70262052c0ea8aac82c70c0c0b9866f0ce20404073813118f60c0c0b9866f0ce2040407381310296058c00081d5154d058e181866f0ce204040738173026231ec517414b8cde19a450a8ad3080e2b3a098c1011596000451681d5154903b6578806114ed039e338866f21de04c4049814b01da039c5d440eda1de05cc337865301da29c45d08bad0aea10c425f40ed8b8a43bc334866f01d9052e338813102e619bc0a58c7b15ea29e40308bb8829719c4098809321de05cc33784070296039c5e6414b8cd219bc31f864302960a84801414ba1de163a098d0ef0cd219bc50a80e70b8a03b62c780010cde18fc2858131037a008c35080ec82633d0c1aa80ed9d92146c75840e78cd219bc2b3858901ce3b240de8f4281cf19a433785670b123b24350802281772b146f787a480e324dc40382e3230e46ac880800b10ea05e4531406d943e286c2e68a2280d303b403480e700e2062c03680ed00e2062c098818500d220a4049814b02c602ec46a4071905203b4039818501ce01a40768071031a233c7ef855116da21148ac8864831b03b40738071110e196c0c285b500d220a45a38f9f114e22d45dd842a8263061407380ed0262024c0c688cf034a06645d78844834b039c07681310126221c32d80691625066607380ed0262024c0c688cf110e196c034867b0ac206c20c6c18501ce04c4076809300d23f7c2a8818b16da21142b18864826304c403840bb9e5202ea038c0ed00d2058c02c818501ce20a403888ce826306d40dd80ed00d2058c0c2882910da37f442840e7830a236403480ed031a21147f780e70262227c79188c8826303b432a81630261039e076886d02c6039a0c6c6770cae456433e88db089a256a0c2c18500d203b440a8f25117106160768069031a03b432c865b030a22020c6d15f163219ea05dc0bb10890616076806903030164121867e826303b433d91590aa2062c5b6884481cf03b44ad885710c6196c86c40719e52090c3b8884480db01b432c88b480db19ec076406980d2212400d872b0f9e1e0403680710dd620ca072d1010fde0394856406f91b204fc16d85bd04f2099485a8f590c46189c2bf80e70dcd01a6414813101da024c42188210f9e01bc423860500d202620bdc09901bd01be3d6807100de43445e190bd108a1724407884e826320a43e781310f5a42ac005884682631f3c0bd87cf0302193c3c081850016218443b8199118a0634098419980161e04036807108d2430c45e41858c9e181413c910116420b6c00588d5100e19c48c38b251a16137c090417b8f5a05ec85e85c9100e213a0c0c7ad0016232c0bd90bd1012233a0bdc0ed00e201bc63581628297458487490aa826301b403888bd213215cc45440ed905203b44258131000e10943268855031a1fe407c8f97107104c6076884b000e114441940ed8262052c07688190262052c07688c1030205ec456418181f210fc7cb417b829604c4076857310f503b641c87f9106e01c4076866d1049052e09888c7117622cc003842500da19b40bd88850cd22b14245814a82f7232433688851166001c212806d0936052e3ba880c8263212c42a8e288247087446d41178a663642083cc071802182c60540e585ba2a7a06cc5bf0c45028e03b8079014602943de40d7a3a62472062c9b30187024c4d540a78546072a048c07903ad013e02785590abe252a027c9470ad62542025c1a5034604f47b4403396b2124c11d400d885e10cc4714007800e121c8768033000e00340d3804b02322d544ba404b800e121c7a884cb09a20f1c81b818521220ab2019c71d000d003638e81c6800f0034048804f034e052c7ce89290096001c05380c319ae042c86282d90692075470b80331be5030e21381f319e5029e06b818f084e335a003c091001a001c7ce82fd014e3e145708125020d029e048800d000e013c494804b0186069c7ce8803018a029c47180d9169e0d640d540d99f3a001c40182f711a2186c2418f89094e04c2062cf9d000e200c0618683024a3de456f80c48187001c17e8f9d0d1218a4335880301862aa40928f79018b2b846ba813081870204471404b800e3e747d081c71bb2035c091835700960bf455488e316720202025cfa1038e035c1ab8f9d0ffe376409181a7018605ec072400d8122) (ReplayFast.packedGroup 6 0x17400341378b8e25d2093c9c7024e26844ba882f00e626fc0378098824f270c4e3812712ea04dc04989a1220207f40fc8b2105b606043e787ad0f2e062c8c49161225e426c19281b5138a0de42df80bf216a3ebc7ac882c824f271c09b809303021f3c3cb84f30362062c5b3812722c104de4e189c7134200644e489bf138e04dc4ba89a1005a271400c85c5031632242e68253142e1e1c17382d11eba299435e833d11fd04de38e89be824f06ec4ad41179f2a0da40e040a18d0e2ad43f9405d80ba1a1c3134079803225ca03bc07700f2417a042c27f152901ae0508117010a03f40b481370cd219c4095866f142a049c08788af0c8601ac82e8acc80d704ac47a88170eda1d9c3d8883f121a2c340358bc282d304dc09380850cde19a42df916303521a845a88b42826f021431b8f2f0cd22acc095c01914c1049e38e8084822f045c33489d8822f00644d140a1810a18dc5ec4085810a0284530410f89a6135c5f14085810a19a44d940ed835a07aa073c2791c3902ee09b82ce816f087c4aa4011820625ac46d821d1379002600480108033006438e80a1816e045c33b82e101420aec07340a18032028401682e1022e2b1452287a501762d9418281690c8e0b2c64d81af188a1b1a05bc0a1003200b433882e304f22c9408780331749028604287f10032193c7118ff2810b0b8407640818fb2171c54e4019822e19dc0d881270256006404082e107ea02143218f650ae6417405b8453015e06f40a28a0507c50216176885e81030064093904680330064015c09312fd006600c81270cee00ac00f81b10aaa06e2015c1b1024e01648d5812b06b6420c71140198256049c040802b003201e40e6918b22aa0282040c12b0ce2250449b8807230e46ac02c8127036202040428d3b0fda03342dc8b9f1e8a420c8a040818256049c0d88d5f010104ae08b812b02da079a095c12b0bea0b941708635171205e4654412b8256079e33786770b3904ae08b8f29230e04ac17480891679049e6ff8f8705c23dca08bc2e117121d1407e867701da079c35482bb00b2002c8808279102637dc12181270402045c29e865108ae31a20f3c0ed2285077633b914681d7236c075895a83af36040968de0838334641ba8d1e836716140d9800717d506ce54288d909121152004c0090a32145c72a416382d23d220a8c181176502fe133905480df2984016c06f208e266c2c282bb036617141328163005a15fc05f864f21de0b0c34b82bf16521b9c1e48151008506ce2e4802d0afe454c2c2855102c6256c4c681b321de000416881d5142a3cac5b141b38b0a0aea05fc24b197a180a016d04702c606cc2e2826504462364327910b0d2e188c1cc903d057202fc0168189216902fe86181630b8a099432790470446188c0d98697073240f415c81c1028a0a348b380bf059907062e282650c9e411c111862302c6430c0d98697073240f415c828d0a02161414082cd170219d432541b38afe411a0b1c22705c2058a0ccc455000d032606483b3033104fe5268b1100be244a075c0d706ea2daa023c64f09be19cc13c864b027e03ac828804707d503ae33980eb12e504fe339803301d6090c32784df04f2192c1eb81810f9e1da455788a3120103ae09f80ea806719cc26f8c9b20a2193c13c804707de090c38e8032808f07040d940338cee114c13c8181047a077401989eb13be272c4ee832708cd00ce25385c503ae011c0198a4f1a59011e25380330cb2193c13c864b07ae06043e68f2708421a7c6b1834305a2172416480f10152011a0eec9b9139234ac4dd418396421a5c0788fd9030621c209fc279027e0b6c0934055a146208c26f864f19320fac02a91c083af193c6ae406980d228a200ac069002906ae0348ed0834f01a41ca41a580d23f1204ac0690129066603486e8831b01a47d6416f87961a940b741858ae611720bec7ff02f9058e0378e5682ab410c50a4153849a090417f414b8d0e1fc209bc687008504c6334918f0bd2160c27440d188a2001a05bc643231a32bc33782e10bfa1ab46f78c9c811305545904023969a403c53f400f8c3609b2002c22910b21d64007830305a20c1c0028007084a45c440890470046022405b88da811345c442c800f060e200c86382190111008e40180010a3207c44b588db0aa6245c0988964801f0014003842510b245c440890470202008c6c6830112d60b4400788db016e15744ad40b794862a5c5388a830226108c24986331a41008e003864d000a008c10c869709920226836892a804745c442c81010d1618fc82390c720062a2c4b5400f800e08dc545400580d2216400391710eb235cc00781010002001406590231d92008c0ac82fb1b1a39dc1168ed11d7d008e002917110b204040078759060241bc10b820d0ded001642c875922e204040078007192e022417d828b000a1144081810b1a050016823917110b20404002892b2076008a044c0b70002363473b822d04b20c5c390400fa2e2216418388031b9e003c12e82630d161d6431f8811208e00145d888db218e075462282191222243c5bf85cf026d008e40880df026e008c47b8088800b001412e826322e22164080868b0c7e190c823875901a22ec417d828b14860a8486340d19022236c4a98951218e311410c8b7f129e173409b4005a2e2216408080011b1a)) (q (ReplayFast.packedGroup 6 0xc0158677021204342bc811b002a04f40ee40158cee00ac00a800302120aec08d85070e3a117489d413d8e3a117208dc109000610d2086c003005619dc38e82bb11b6040c10e8164820b18ac59a40c182360422001c063005619dc24480c100061c7422d40c1867239d42c783391cea0aec0848b730085016e0098696802b00ac0318109002a31cc2708e8902563f0419290a502ce25dc3628978802b00ac00a8bed11f219dc031858e802b04ac01585c318e6018c33b8109021a0c9400a805b088219fc3e787d50ed21b0c060871d1ed6279c4ca89571706267a060c02b0212016c22080630cee170c086832518e604ac33f87cf0ed21c747b583fb13ce04244ef89eb12be0a14082405b821200ac02d871d09b9016e03189d700560424031812b0cee170c0868325002a276c00985c318e6016c1e68f2d139d00564ea8c730256269433d87cd0e621f3c3b484411432266450e896904ee1c744ff84fd1ed60fdc1fd810507be0f7407d81b703da0052040c483004501ee4c4898315462602031c063005601bc0c5872b0212236426e8081068e0c9400d807b0cfd0206015806300de1cac08488d912aa13740c5812b181e19e43ea87a7130626244c08a9312e101ee3e7876909ba0202031c02b00de00ac270872b0256042446c84dd0b7a018c2a8857f03c219e406088d3004625dc4c4807b12f90306084802b11b21cac26e80630afe15440f086790f9e1da4192801b0103008c7f4897680c700ac0a6802b0e56042446c84dd00c617240958c0f1cea0c9446c90c30cfa008c3e787cd0ed23c9c040406389c216f406080630fed02060958fe9139e3f6c564402b94c200ac00c8093141e04240aa8057027a020433b809302d2008c19087050212111c50583cd00b6197c5044169888e3e6c3e68f270126314c7ed85c91336282a0aac057012627ea09ec09313f6137400c8093141e3e6c3eb87910f9a3c9c2e38997026e008c8718e4b18a605cc16890b5141504de0098f8e8253010c0844127866e0cfc6cb411f8ae20422083c55d0211032616a873d0191041632a915f0f9a3c9c24b87d70f221cc43ea86c30f9e1ca41e684470aea02ac3178bdd0e6e13042ea86990926077c0698129034d030e2bb8108814717242e781548133004c0cd40858656042203ec5bd045d01a60d18dd91381015e0098f2e807b01ac3f8402380ae27dc4d388e912f600f40118961000e04244f781bb084a13ec2b989cc8047001c4c981b30b8a27944fa802312c201944f985cd033a037c4f8817d014607542af86871cd101960d989e50b8a026202bc03d134e20ec4bd8019012627bc037805702ce27ca02bc97b007a024c4f7806f13ea269c00c80231326196c2c981c90b9a062c3c38a170cf6056c16987d50d8630640d581090c5e1c744f6403d934e002c33689f313ee015c00c803d0045015e4f789a7003201cc01189f30caa13546938960807b06043e68f270f9e1eb413c8aa3008e27c2017c4ef005e081c13f808521ae04f201dc289018500de47589ce8027049c009810906ce0dcc62c40138026015c3488623237a2ad4084864d0ca21164119401380d2015c327864d023e145409b807d12d6004c61b8c2f20fa35147dd86cb006e1e4c0b4403780ae193c328907300ca307401b803b05260414600401380fa04dc08f851500d2015c3278691007a071c8c8819320fa004c619822d03b61c4c39182588027015c83e86910c9e071c8c88193003a0a4c4b585150d2619443068179032a019401d810517fe0e4c08380130a6230120cac6cb0da63eec39281db04b208ac61641798c9e19342c8891480fb01a40bc864f0c9a01f20bcc0570c9e01a43268c2f03e205a62c88c3e82af0db4084407d83ee07bc03e4137826e3fe40d1908b00a61a443f5413780ae193c326803d211a1c1461f403d8c9a01a409b896b0c9e00f4619860d00fb164461a403d823e1934034813712d605a401e85150c9e06543888fbb0db21b2c653879302ae1644631807d2092414c62b41698a2a01a460d8c25002618343058c23185214c46154137826e07cc0f78c1a826f015c60e81ed185d047e03480570c9e19342c48567187e318c61a81ef12d6182c08f8c6e80d3015c327864d0d22074403485890ace454c61f8c63026e30a411081f3095a28d45198a310c1609f209bc0570c9e1a440d0813682af193c3268591210501a6326864f00d205e42c881b080d306bc0bc85390a86318c637860b12d607cc6258c29122a3ef40b48c4f1822055c03441b1a10604220d7c05702f230fc29c8057187a30ec0d6c365021105e602b8179187a06a61ba810882f305e4304860d18ca150c62c8369021105e60fb896a80fb30a402b8c3f00fa2fea0b4c0570c9e1a440d0829d048e04de8c881c680af015c093cf510d261a440bc8f9880af0424327864d0ca204dc62c837506e6317462d859108a6181402b861b0966071c62f8c23024e0ed401e8cb4826f0424326865106ca04da093c1090d261a440938bf906ca3e645fb41278d261a4409381691ea205e682983a082d30424326865118b204de1b3845918c1049e084864d0ca20d941b68373024e116462d41278c9a194462a411f98c604248418fc906da315a084c109024e04dc08f4109824e26840038dd108a9028e28a81088133028c04c405d84ca) (ReplayFast.packedGroup 6 0x2ada045c0030f15020e00189b280fb000c426407b800625b203cc003140501de0018a1e80d3000c5da406380062f6a023c0031445010600189e8807f000c4ce402b8006299a013c003143500662e18335010500561f380228007006401380150cee000c037858e8007006438e8093021215e40018019042a04ac00a81510f9e1da426e80270b76138473a8bc1064a19dc01f845313a63c0a00cc02b0006006400589aa807f32141fb802307ae0e22013c9730006009c0058062804f261403c89890c0a0054001801912fe1c74270898112fa2cc41938798802b0054013802a8067139c12381e30be63a52013c279004e000c2738673027a0f5c0c087cf0f02005400c812b006617841ae906106f200fc0114027800619cc01384e7027a00540208033090e16e427385e120c2073c06c800b07e209ac5028d1a80831cac019c003004e005433b800b0081009e0018033004d00fe2d98464804f000c00a904b09ce19cc09e83d70302197c00c812b141e008c2d980268077139c03b809d015a07fc17a403389ce19cc798813c802b011c00a4003807600cc02380028067000c0198a61007619dc01f91011642050c034807d019901a641a82b703463fdc01a85c5005a163c708403f800600cc530803f007619dc880905100d208041f581851fe901a6001803314c200ec13c910116420b6c3578c7f0b360ac431f80691d11000e0018033802a298401d812b0316024c00c867703021f3c3ea87cd0d863c9c0458279220207e402380df22a6032408183a514ae33ac03d803303de184203dc7ad00f50326530910104f20b6c590808b0076454c07280c90c7e0ac4861859a81cb19dc0fc83a503021f3c0da82430209032633b80ec812b0f34084408b807604ac530802d03021f34793803f01ca006c14d8023130626244be865d130100fe38e803b807600644bf403b807604ac00c8a0e807700ec00c8a088077006401f8a0b03163f7c3e68f270faa1b0c32a80930cee2b0c0e48c190b9a43d412b82550766056c04a82d50512288401d403f807e121c0b2403f803227ec064808b007e172400c899b1355022e248808a8193062c7ef87cd1e4e1f543618655012603f40158289022a2b0c0e48c1921ea126406440958e02025208ac019141503f600c89fa8193095406440cd8cee1bd2049c0fd022a430c08a89550caa024c011849100de03344b541158032259207ec12b12dd03b62c78dcc812700640498a8100ae28c2049c71d12c502261a2810880e72c842408e3302ba022202ccdb50045006600c80930b8e01640c087cf0f9a1da4793810901da04ac0398099003613740118e6b139e03f4132859f14d2017c49740fda30204fa076c573003101ce00c80570b8e41b4095809300b200642e380ed1872293c44d8a5900e623c2076c09303021f3c02c91130376258c04981810f9e016488981bb12ba024c0c087cf0ed200642e3916f01d9033639b8108803300644c1807312e500664b9809303021f3c3cb8059003213cc8b080bd019a25cc049805903021f3c3cb91610f9a3c9c3d68279154605b43b940cd803625cc04981810f9a3c9c3e787ad0f2e01641448019019a03f426a916110de19542e68d1d225e43d42cb848b02b6067c1bc86bb07ae1184700802281fb260c4b98191012503b609b8022819b25cc04981810f9e1e5c02c8cef22c2064456d40c788ea008a05dc74f004502ce0b088cd110502867a88a011f86184c2d9408d8cd2160c68a81311ee6463c2f4824d052e05cc0d7885d078e066a045c01b0045007e00f8022807f062c3c34033806615cc5c24033807e262c58f898b04f219b45c98181006600643e787cd1716321c5ca403f97c2262c5c740138a5a14dc09e40119d4a3a7c2318d98801f003c07e866905d9003e0d3845111ae003c250849f0166004c01f81a70d0e003c24f810908a2015c0e3808b207e42447a88ab50b060e8c06680108117040c21387f2807f069c2288103001e042402b803f20ee109c08b403f8206109c07640138b86004c01f8811067a069c007907703661144081810900ae03f433480c7036e045c091808b03720712045c7f71bd633c417b826c807f069c007907708a2131c07e86690b02141c27f8115036e00fa009c5c3034e003c08481d9207e02ea007c1a70116184c334810908a2015c0b8800f227a004c6a684270141004e0d38451001e121c26788d70c2619a43558b51011a0be4771400f8cd22b1407e81a708a219a40458135002605c46b286130212015c6a682b5001e141c27f8b7702ce048c3f94135834e11440a4813482e3069c309810902e21a1c55a804282e3022c3348ac51a99059e084817102ce28046c180ba834f015c0038972822b19a46ad8937034d00fe0848687164e00fc86681ed11b503b6687811480231a1c29c8b770021004e00980ec81cf004c07341838026060a090c013024100a60098028818f004c06341b9802617e2097c013025d06de00981e48153004c05441b180263c720d7c0130c4106ae00984e4834f004c60f41a180263d020cdc01306390656009853c8327004c40d417d8026405a0bcc0131b8105ce009901482d3004c8204167802635fa0b2c0130c59055600991a2829b004c7a9413d8026192a08dd18d05ca0822086c81f1581007e00991b8803b007400f84f0802b))) (q (q (ReplayFast.packedGroup 6 0x1cac0d08853038e12bc2ff80410056011c2a48009017a009445240158006001c0688f59015e0fa400a83ff151e01440fd90371316214a028c003006a3d445f2802d0056035c01140499eaa322c2074047800607a40aa86450f71010671080a91c1d00fe016803f00823ba201fc0a9007d00b60d4802c8083031477e403f9af2375c09688db03e207d40fb8e4f1c1e3e947404035806a00fc0d480a91dc2118c6cf403f835202a477340359b42055c084402d82ae06b476f402b8056055c0d68edc80573b9c0628efa8053000c333811304ee001c21280f91e661bf4399813921420a3a013c6310e59009624989e28047008c6c589448047126c2488932803b026424d81d6803308c40c6400d802a01aa001c0bf013a006404180c9000600fc066807900fa008c0068047040616ec051802504c601ec00e86c1220e0b7c04382cb044a04ec03881b50efe1c9c05540258192008c066800d0b76011c10180a30106000c01f8661203e037404381b505a21f92011c08301ca01da00cc0c9010600f400182ba802f3d641244013800e1a1c00981291ea214e455a801701a20e8c03f871f1eb20812009c01700261604003868701a2101420083fd03123d64811815d02be0924011802500320c4c7858066804b15cc0e38bc90172381200dc1c7031e038200bc013000e1a1c2c18573002d004e0038687013e004c2018405049204a2009c0070d0e0344009809b1055004e04f80070d0e034433587f11962004c0948f5103360d4c18d806b05820042009c0070d0e19b43ac80d10cd61fc465880b5013e1604212840107fa42440098001004a006c16082c3027a13ac0538027060e2ddc06580b6804f098c067810e804b3ab40888ebd1ada2f241de8159083a034c46d81a503a62422009c013053e05e200dc09f21220ff42008097003602ec0b7817d0c8e13ac079401b813e424404d86f300320c4c0d88066802300a40ab8010803306b47588d9b08c63aaa005c0f519f1000e3368b2105b6002c01286730082000c01a8ac5213a21f407340038cda009400d801f220200b4005804103f200ac0018d93003201d2001c0ed0006009a016c66d0016010401286730036007c0818b2105b600ac13c80e901e20ac40ca802c8083007c00582db22022c840208bf301fe43ec0248f8d022a01440578067060a083c1d4404180160b6c01286731642225433680410036007c015910100aa2a3c073802d80ae07ec031802d01b101560ae8305041e41b2020c02500aa4404109807300b500b60368d34804b19b401582db220207f4005827b0126037c00f80cd004a00b40fd80630c7e163c22287050a25009604e8103004a115c6984035810644043f782110426080459090510ce6027408180410396137c6c98121030603c401284571a5a00d4031806e8083020c88081b503f200ac0e1802781da009c3828040801b020c015806d001a011a020c06d0f55003603c8041012a0032043c203058e09fc1408381010e024208ac15d1f1904266d18f1108c63c22014c0291d6d038e0718f8c81eb031467d40c7818e015c21340ef9c4206b470d40e580560322070ce03035a3812066c0570191031e06880bf8ae60322014cebd08c63672010c021017e0cdc19f8551011619ac0144021804202fc0938c168053137c010855106a604740588028817f0ff45be408b8cd6137c2a28a27027901ae03580c6801b00341574069817e047c0d98a0680c7022c031848d00d103161b0810880bf017c08440bf8aca0422054c371021102661a48108811b15a4084407588be0fc2011c477004501c60a0802280df0fb4011406b8902008a02ec47f0045014e30b811a809b2cec0ce404b80ba00aa00dc0710035010e88080f4805300a4097402d9026151a00dc01b1679007630280cd009a01d200dc01d12e602645a3801d16560b8400d872b00d6014c562401d803a026482d401d80de007433886690056031200ec11502ca01bc2e0808d0132006c395804b0d521a9c177802d01c2188c02182ef128212a45f280bf059a08341d18a0502d2007405440bf857e039411280871acd012e025811502ca1704046861b0086441405f839d010e0e6407789411acd03961ce9071044902b665b8b6b026607d4621404b822e17040b281150c3e189c2f5900d05de02b424084a5009502b604c8117022a170430f85eb0c4e403411e82ef04ce1724779806f208e0234395806b01de039415a827502c61a2c165802703f202b208bc1170cd2032208bc5bf12e6189c77982e116562b141348b8902c503be0728def1ce1039635386ab05de39c2056c0cd01da03940c380ad18f103860a28b8101de038208ac06f1139043e0e38109227a32ec05c8b26820b07c466440fd8206048c67c40e19efa04f2046c08d005a0234064405383561aa2025c06b0d55010e037889d00360a4c0cb804b01c200d40438053074500b6041802b80ae010c084802d01da170406c845d004a016c04e810300be00ac43c832b036a053c68840438086107c07e404384ca00b42e086230c4e1634298816502120aec2668401008503f60b2802d22022c8416d81fd216a01cc7ac815d0709000e001907a81db000c50640a38006028a072c003021d01b6001806c81b3000c47a40cd80062852064c003130d02b600188ae813b000c49f40938006) (ReplayFast.packedGroup 5 0x33a2005c8dd00be2552000c0030cda002c0028001218a048c063810b002e0182000c00100220014081800b002633ec04c8966802f002c0b5801a8027359467c815719f9004601c80108003000c005805f0cda040453a80008023002c4b3801112d6255400181b3000a040c091887f0b8209948778fb7009605fc7ac80b319fa41c40ab80fc8023001409181030016005c30281071a06162c4aa881d12de05ec2e78d048017000c68a800b002a25aa005c00322e21544002800b00220084009895c8043002c4aa805712c50046001800b1aee2592005c00b000619b40dd8d77000a27444cb89e1005223b2005c00322e2154400384250042008c04a800b22260042011c0230017000c01091711aee005c0028103199a071c838800b0a62017c3608d05129a2522011c003004219b40038425000a008c3ce879f0ede1cbc05582870c660fe2011c003004235dc0038425000a009c4e78103199a015c0e34021800a031c01b8021000600148b885511aee008c01280131395009600291948047000c04a91710aa2001c212849304b6023a010c00322e215446bb8005002e283c00989da8037054c0f44017800a00f200ac05f11e5004e0018095000e109404290df00231e342a7400d83ea0412004c0030186047c61c81b3232900162b98003000a0acc2a08003002a004c0048007000a1a1c34282b308020ff4068800d1eb2219c00b81550a9238ac5f3400d800600540098009000e001434386850566101406880eb000610141fe801b1ea242441889077001a0294058801100462dac08f80210141004600881551449006e001808b038e063c02f8907023e03ba00ac0030026002400380050d0e0acc1fe80150a8a064c02940158006001c00286850012036c84840138ae6000c00a80131c562b8200ac003000e00240028401202603541598045024a35943438685080a0ff4068801308360bdc07580ad002a063c0778069009d005619b833f0fee2afc5a240138006001c00480050802404c06a82b3008a000c00280070d0e2f12008cdd9029a3dc2002c0030022001c004840120260054009914b000900560018007001210040b240138006004c8b840118006001c004801500261004008914b00b50056001800922e2359404440118006002468a8d650366006a004c003002a01640048013000e1a1c068802503f604a47a8835906ae02bc0188f8d00210096001800700121a040a540158006001c004801321f60d5c34381288013000c00380090d0a0302004c489000621640248009007e3d4412483c7001a02bc00a803501c6103a004c00301a2005c01688671eb221648098f0b0b86)) (q (ReplayFast.packedGroup 4 0xc00081c7000a040c0038687001900260018001038e001408180070d0e063c0088b33001200362138cda8013000c00080050206003c1598009001a07dc7f18cca8023000c00080050206003c003868719a20024709400f92aa000c000800b12d6001c34390468017000c00281990e3a015c063800b038e0044061800f000a0432008c00b000a28aa005c00b01f22374001800b000203e446d8005018e03ec30280070d0e0acc34285c721da00dc3fd810b01020f6c00891950ad63624862801311e200bc101846b007600cc814919122161ef40218b1d07822af417e83990922051c7e68dd3037e328a009c00311b606ec0038425010a03da008c00300020acc002810b04ee236c032804d11e229d4477855f0cca1e8a007c003000e000434380050206336a005c00b0022004c02f80030002427c1598017001e0194040804d12d231dc1ed896714aa1d9a007c003000e0004343909f0b8a0acc4b1804d001e017411b84c30a82259c4b7895f0d6e007200bc00300020acc4ab40138022002c0018007084a004c45187690f1a1db43618057034202040018007084a017c4b18965012a023426084bd0c1e18540bb8175091e0062009c3db003d004600580030002236c15980070d0e1094002810311be09dc39688ed009a011453a88ef0abe) (ReplayFast.packedGroup 1 0x1805f00022382001c9590003000c0028001000e1a1c823800f00160052002c003001600140d98984800b003c08c80090152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26509 : (runProg 6 (evenMask 217) (s26509,get4 s26509 0) p26509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h78 h84 h90 h93 h100 h102 h104 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26509 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3990 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1054 93),(R (R Z5039 u14 14) u78 78),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2173,Z6126,Z2173,Z2173⟩,⟨Z2876,Z7520,Z2876,Z2876⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4335 u107 107),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5172 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2380 126),Z6924,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3105,(R Z7707 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4771 u22 22) u32 32) u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5492,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2590,(R Z7134 u28 28),Z2590,Z2590⟩,⟨Z3445,Z7827,Z3445,Z3445⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4932 u14 14) u22 22) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u102 Z1898 102),Z5771,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2694,Z7275,Z2694,Z2694⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4055 u14 14) u22 22) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1124 u94 94),(R (R Z5055 u14 14) u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2210,Z6366,Z2210,Z2210⟩,⟨(R Z2926 u128 128),(R Z7559 u104 104),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4554 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1379,(R (R Z5210 u22 22) u100 100),Z1379,Z1379⟩,⟨Z2437,Z7031,Z2437,Z2437⟩,⟨Z3254,(R (R Z7743 u28 28) u104 104),Z3254,Z3254⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4846 u76 76) u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1704 65),(R (R Z5618 u32 32) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z7157,Z2632,Z2632⟩,Z3546⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4979 u14 14) u32 32) u78 78) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5797 u107 107),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2749,Z7375,Z2749,Z2749⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4098 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1161 71),(R Z5096 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2256,(R Z6534 u28 28),Z2256,Z2256⟩,⟨(R u121 Z2956 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z4643,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u93 Z1485 93),(R Z5271 u22 22),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7078,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3333,(R (R Z7762 u28 28) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u93 Z641 93),(R Z4885 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1762 u100 100),(R Z5671 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2657,Z7198,Z2657,Z2657⟩,Z3613⟩,⟨⟨Z897,(R (R (R Z4997 u14 14) u78 78) u100 100),Z897,Z897⟩,⟨(R u71 Z2016 71),Z5827,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2813 126),Z7419,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3831⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4162 u84 84),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1217,(R Z5150 u84 84),Z1217,Z1217⟩,⟨Z2306,(R Z6674 u104 104),Z2306,Z2306⟩,⟨(R u57 Z3031 57),(R Z7626 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4738 u14 14) u32 32) u76 76) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1583 93),(R Z5453 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2538 121),(R Z7097 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3382,(R Z7803 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u4 Z1822 4),(R Z5700 u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2674,Z7224,Z2674,Z2674⟩,Z3690⟩,⟨⟨Z961,(R (R (R Z5023 u14 14) u78 78) u107 107),Z961,Z961⟩,⟨(R u57 Z2095 57),Z5857,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2852,Z7471,Z2852,Z2852⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4018 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1072,(R (R Z5043 u14 14) u78 78),Z1072,Z1072⟩,⟨Z2183,Z6162,Z2183,Z2183⟩,⟨Z2885,(R Z7528 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z294 u78 78),Z4358,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1341,(R Z5177 u84 84),Z1341,Z1341⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6931,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R Z3118 u128 128),Z7714,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4804 u76 76) u107 107),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1659,Z5503,Z1659,Z1659⟩,⟨Z2605,(R Z7140 u104 104),Z2605,Z2605⟩,⟨Z3472,(R Z7835 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R (R Z4936 u14 14) u22 22) u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u102 Z1903 102),Z5779,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2714 u84 84),(R Z7284 u104 104),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4071 u14 14) u32 32) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R (R (R Z5061 u22 22) u84 84) u100 100),Z1129,Z1129⟩,⟨Z2244,Z6394,Z2244,Z2244⟩,⟨(R u57 Z2939 57),Z7565,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4575,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,(R Z5216 u22 22),Z1389,Z1389⟩,⟨(R Z2449 u107 107),Z7039,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7747 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z547,(R Z4861 u76 76),Z547,Z547⟩,⟨Z1720,(R Z5625 u32 32),Z1720,Z1720⟩,⟨Z2640,(R Z7165 u104 104),Z2640,Z2640⟩,Z3564⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4984 u14 14) u32 32) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1975 102),(R Z5802 u107 107),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2764,Z7400,Z2764,Z2764⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4111 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1169 71),(R Z5101 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2260,(R Z6558 u28 28),Z2260,Z2260⟩,⟨(R u121 Z2963 121),(R Z7596 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4671,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5276 u22 22),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2493,Z7082,Z2493,Z2493⟩,⟨Z3341,(R Z7766 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R Z4890 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R (R Z5679 u100 100) u107 107),Z1773,Z1773⟩,⟨Z2662,Z7206,Z2662,Z2662⟩,Z3635⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5001 u14 14) u78 78) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2022 71),Z5836,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2825,(R Z7446 u28 28),Z2825,Z2825⟩,Z3840⟩⟩,⟨⟨⟨Z194,(R Z4180 u84 84),Z194,Z194⟩,⟨Z1228,(R Z5156 u84 84),Z1228,Z1228⟩,⟨(R (R Z2319 u46 46) u61 61),Z6694,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u121 Z3045 121),Z7632,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4743 u14 14) u76 76) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1591 93),(R Z5474 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2547 121),Z7105,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3388,(R Z7810 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4917 u14 14) u78 78) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u4 Z1828 4),(R Z5705 u100 100),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2678,Z7244,Z2678,Z2678⟩,Z3708⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5027 u14 14) u78 78) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2117 121),Z5864,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2856,Z7486,Z2856,Z2856⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4030 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R (R Z5047 u14 14) u78 78),Z1108,Z1108⟩,⟨Z2188,Z6226,Z2188,Z2188⟩,⟨(R (R Z2900 u54 54) u64 64),Z7543,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4478 u100 100) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1365 u28 28),(R Z5183 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R Z6961 u28 28),Z2404,Z2404⟩,⟨(R u126 Z3204 126),Z7727,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z500,(R Z4812 u76 76),Z500,Z500⟩,⟨(R u65 Z1689 65),(R (R Z5588 u32 32) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z7148,Z2611,Z2611⟩,⟨Z3500,(R Z7846 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R (R Z4957 u14 14) u78 78) u107 107),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1923,Z5785,Z1923,Z1923⟩,⟨(R (R Z2718 u84 84) u100 100),Z7290,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4082 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1139 7),(R (R Z5067 u22 22) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2248,(R Z6410 u28 28),Z2248,Z2248⟩,⟨(R u57 Z2946 57),Z7581,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4594 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,(R (R Z5241 u22 22) u32 32),Z1393,Z1393⟩,⟨(R Z2453 u107 107),(R Z7048 u104 104),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3317,(R Z7751 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4868 u76 76) u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1735 u38 38),(R Z5636 u32 32),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2645,Z7169,Z2645,Z2645⟩,Z3572⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4988 u14 14) u32 32) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),(R Z5810 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2770 u125 125),Z7407,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4123 u22 22) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),(R (R Z5128 u84 84) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2280,Z6602,Z2280,Z2280⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7608,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,Z4698,Z387,Z387⟩,⟨Z1553,(R Z5292 u22 22),Z1553,Z1553⟩,⟨(R (R Z2506 u104 104) u128 128),Z7087,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3355,(R Z7777 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z716 7),(R Z4895 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1791 u3 3),(R Z5691 u100 100),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2666,Z7212,Z2666,Z2666⟩,Z3645⟩,⟨⟨Z917,(R (R Z5015 u14 14) u78 78),Z917,Z917⟩,⟨(R Z2053 u38 38),Z5842,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2832,(R Z7452 u28 28),Z2832,Z2832⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4218 u22 22) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1233 u84 84),(R (R Z5160 u84 84) u107 107),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2334,Z6885,Z2334,Z2334⟩,⟨(R u121 Z3057 121),(R Z7690 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4747 u14 14) u76 76) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1597,(R Z5479 u107 107),Z1597,Z1597⟩,⟨Z2556,(R Z7123 u104 104),Z2556,Z2556⟩,⟨Z3422,Z7814,Z3422,Z3422⟩⟩,⟨⟨Z754,(R (R (R Z4922 u14 14) u22 22) u78 78),Z754,Z754⟩,⟨(R u4 Z1834 4),(R Z5758 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2682,(R Z7254 u28 28),Z2682,Z2682⟩,Z3715⟩,⟨⟨(R u4 Z980 4),(R (R Z5031 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2131 u107 107),Z5871,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2863,(R Z7496 u104 104),Z2863,Z2863⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4043 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1115,(R (R Z5051 u14 14) u78 78),Z1115,Z1115⟩,⟨Z2202,Z6342,Z2202,Z2202⟩,⟨Z2908,Z7549,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z319 71),(R Z4490 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1373,(R Z5187 u84 84),Z1373,Z1373⟩,⟨Z2411,Z7009,Z2411,Z2411⟩,⟨Z3231,(R (R Z7736 u28 28) u104 104),Z3231,Z3231⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z4841 u76 76) u100 100),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u65 Z1698 65),(R (R Z5593 u32 32) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,(R Z7153 u104 104),Z2620,Z2620⟩,⟨Z3521,Z7850,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4962 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1959 102),(R Z5791 u107 107),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7354 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4091 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u7 Z1146 7),(R (R Z5072 u22 22) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2252,(R Z6454 u28 28),Z2252,Z2252⟩,⟨(R u121 Z2951 121),(R Z7588 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4611 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5252 u22 22) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2463,Z7067,Z2463,Z2463⟩,⟨Z3322,(R Z7758 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4874 u76 76) u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u102 Z1755 102),(R (R Z5663 u100 100) u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2649,(R Z7183 u104 104),Z2649,Z2649⟩,Z3609⟩,⟨⟨(R u26 Z873 26),(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u7 Z1992 7),Z5818,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7412,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4138 u32 32) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5135 u84 84) u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6634 u104 104),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R u57 Z3021 57),Z7615,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4727,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1578 u32 32),(R Z5302 u22 22),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u57 Z2521 57),Z7092,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3373,(R Z7798 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4908 u14 14) u32 32) u78 78) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5695 u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2670,(R Z7217 u28 28),Z2670,Z2670⟩,Z3661⟩,⟨⟨(R Z938 u3 3),(R (R Z5019 u14 14) u78 78),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u57 Z2086 57),Z5851,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2848,Z7464,Z2848,Z2848⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4243 u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5165 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2345 u125 125),Z6910,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7696 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1638,Z5486,Z1638,Z1638⟩,⟨(R Z2584 u58 58),(R Z7129 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3428,(R Z7823 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R (R Z4928 u14 14) u22 22) u78 78) u107 107),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1871,Z5765,Z1871,Z1871⟩,⟨Z2686,(R Z7267 u104 104),Z2686,Z2686⟩,Z3725⟩,⟨⟨Z1023,(R (R Z5035 u14 14) u78 78),Z1023,Z1023⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6082 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2872,Z7500,Z2872,Z2872⟩,(R (R (R Z3975 u14 14) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3998 u32 32) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1058 93),(R (R Z5040 u14 14) u78 78),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2175,(R Z6130 u28 28),Z2175,Z2175⟩,⟨Z2877,(R Z7524 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u102 Z286 102),Z4342,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5173 u84 84),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6925,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3106,Z7708,Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z4772 u22 22) u76 76) u100 100),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5498,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2596,(R Z7135 u28 28),Z2596,Z2596⟩,⟨Z3469,Z7828,Z3469,Z3469⟩⟩,⟨⟨Z794,(R (R (R Z4933 u14 14) u22 22) u78 78),Z794,Z794⟩,⟨(R u102 Z1899 102),Z5772,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2697,Z7276,Z2697,Z2697⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4056 u14 14) u22 22) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1126 u94 94),(R (R Z5056 u14 14) u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2212,Z6374,Z2212,Z2212⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7560 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4559,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1384,(R Z5212 u22 22),Z1384,Z1384⟩,⟨Z2441,Z7034,Z2441,Z2441⟩,⟨Z3255,(R Z7744 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4847 u76 76) u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1706,(R (R Z5620 u32 32) u107 107),Z1706,Z1706⟩,⟨Z2633,(R Z7158 u104 104),Z2633,Z2633⟩,Z3547⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4981 u14 14) u32 32) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5799 u107 107),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2755,(R Z7390 u104 104),Z2755,Z2755⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4099 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1163 71),(R Z5097 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2257,(R Z6542 u28 28),Z2257,Z2257⟩,⟨(R u121 Z2957 121),(R Z7593 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z4654,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u93 Z1487 93),(R Z5272 u22 22),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2481,Z7079,Z2481,Z2481⟩,⟨Z3335,(R Z7763 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z644 93),(R Z4887 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1765,(R (R Z5673 u100 100) u107 107),Z1765,Z1765⟩,⟨Z2658,Z7200,Z2658,Z2658⟩,Z3620⟩,⟨⟨Z909,(R (R (R Z4998 u14 14) u78 78) u100 100),Z909,Z909⟩,⟨(R u71 Z2018 71),Z5829,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7420,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4163 u84 84),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1222,(R Z5153 u84 84),Z1222,Z1222⟩,⟨Z2310,(R Z6682 u104 104),Z2310,Z2310⟩,⟨(R u57 Z3032 57),Z7627,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4739 u14 14) u76 76) u78 78) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1586,(R Z5464 u107 107),Z1586,Z1586⟩,⟨(R u121 Z2541 121),Z7100,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3384,Z7806,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1823,(R Z5701 u100 100),Z1823,Z1823⟩,⟨Z2675,Z7225,Z2675,Z2675⟩,Z3691⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5024 u14 14) u78 78) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2097 57),Z5858,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2853,Z7472,Z2853,Z2853⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4022 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,(R (R Z5044 u14 14) u78 78),Z1103,Z1103⟩,⟨Z2185,Z6166,Z2185,Z2185⟩,⟨Z2888,(R Z7529 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z302 7),Z4360,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1358,(R Z5178 u84 84),Z1358,Z1358⟩,⟨Z2401,Z6939,Z2401,Z2401⟩,⟨(R Z3119 u128 128),Z7715,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z493,(R Z4807 u76 76),Z493,Z493⟩,⟨(R u1 Z1663 1),Z5505,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2607,Z7143,Z2607,Z2607⟩,⟨Z3475,(R Z7843 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R (R Z4953 u14 14) u32 32) u78 78),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u102 Z1905 102),Z5780,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7285 u104 104),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4072 u14 14) u32 32) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1132 7),(R (R Z5063 u22 22) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z6398,Z2245,Z2245⟩,⟨(R u57 Z2940 57),Z7566,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4579,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1390,(R Z5219 u22 22),Z1390,Z1390⟩,⟨(R Z2450 u107 107),Z7040,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7748 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4864 u76 76),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1726,(R Z5627 u32 32),Z1726,Z1726⟩,⟨Z2642,(R Z7166 u104 104),Z2642,Z2642⟩,Z3568⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4985 u14 14) u32 32) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5806 u107 107),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2766 u125 125),Z7402,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4115 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2261,(R Z6562 u28 28),Z2261,Z2261⟩,⟨(R (R u121 Z2964 121) u125 125),Z7598,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4679,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5280 u22 22) u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7084,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3351,(R Z7768 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z710 7),(R Z4891 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u3 3),(R Z5684 u100 100),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2663,Z7208,Z2663,Z2663⟩,Z3641⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5012 u14 14) u78 78) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z5837,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2826,(R (R Z7448 u28 28) u104 104),Z2826,Z2826⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1229 u84 84),(R (R Z5157 u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6702,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u121 Z3046 121),(R Z7633 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4744 u14 14) u76 76) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1592 93),(R Z5475 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2548 121),Z7106,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3390,(R Z7811 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4918 u14 14) u78 78) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,(R Z5706 u100 100),Z1829,Z1829⟩,⟨Z2679,(R Z7250 u28 28),Z2679,Z2679⟩,Z3710⟩,⟨⟨Z969,(R (R (R Z5028 u14 14) u78 78) u107 107),Z969,Z969⟩,⟨(R u121 Z2119 121),Z5866,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2859,Z7490,Z2859,Z2859⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4038 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1109,(R (R Z5048 u14 14) u78 78),Z1109,Z1109⟩,⟨Z2194,(R Z6310 u28 28),Z2194,Z2194⟩,⟨(R Z2901 u54 54),Z7544,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4483 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1369,(R Z5184 u84 84),Z1369,Z1369⟩,⟨Z2407,Z6964,Z2407,Z2407⟩,⟨(R u126 Z3205 126),Z7728,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z503,(R (R Z4828 u32 32) u76 76),Z503,Z503⟩,⟨(R u65 Z1692 65),(R (R (R Z5589 u32 32) u100 100) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2612,Z7150,Z2612,Z2612⟩,⟨Z3501,(R Z7847 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z811,(R (R Z4958 u14 14) u78 78),Z811,Z811⟩,⟨(R u102 Z1955 102),Z5786,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2719,Z7291,Z2719,Z2719⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4083 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R (R Z5068 u22 22) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2249,(R Z6430 u104 104),Z2249,Z2249⟩,⟨(R u57 Z2947 57),(R Z7583 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4595 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1427,(R (R Z5245 u22 22) u32 32),Z1427,Z1427⟩,⟨Z2454,Z7049,Z2454,Z2454⟩,⟨Z3318,(R Z7752 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4869 u76 76) u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u102 Z1743 102),(R Z5637 u32 32),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2646,Z7170,Z2646,Z2646⟩,Z3574⟩,⟨⟨Z859,(R (R (R Z4989 u14 14) u32 32) u78 78),Z859,Z859⟩,⟨(R u7 Z1986 7),(R Z5815 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2771 u125 125),Z7408,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4124 u22 22) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R (R Z5132 u84 84) u100 100),Z1182,Z1182⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6610 u104 104),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3018,Z7612,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z389 1),Z4710,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1571,(R Z5293 u22 22),Z1571,Z1571⟩,⟨(R u57 Z2509 57),Z7088,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3357,Z7778,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z4897 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5692 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2667,Z7213,Z2667,Z2667⟩,Z3647⟩,⟨⟨Z922,(R (R Z5016 u14 14) u78 78),Z922,Z922⟩,⟨(R Z2054 u38 38),Z5844,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2833,Z7459,Z2833,Z2833⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4220 u22 22) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1234 u84 84),(R (R Z5161 u84 84) u107 107),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2336,Z6894,Z2336,Z2336⟩,⟨(R u121 Z3059 121),(R Z7691 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z436,(R (R (R Z4748 u14 14) u76 76) u78 78),Z436,Z436⟩,⟨Z1598,(R Z5480 u107 107),Z1598,Z1598⟩,⟨Z2560,Z7124,Z2560,Z2560⟩,⟨Z3424,Z7815,Z3424,Z3424⟩⟩,⟨⟨Z758,(R (R (R (R Z4924 u14 14) u22 22) u32 32) u78 78),Z758,Z758⟩,⟨(R u4 Z1836 4),(R Z5759 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2683,(R Z7255 u28 28),Z2683,Z2683⟩,Z3716⟩,⟨⟨(R u4 Z982 4),(R (R Z5032 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2136,Z5872,Z2136,Z2136⟩,⟨Z2864,Z7497,Z2864,Z2864⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1118,(R (R Z5052 u14 14) u78 78),Z1118,Z1118⟩,⟨Z2204,Z6350,Z2204,Z2204⟩,⟨Z2911,Z7550,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z320 71),(R Z4494 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1374,(R Z5189 u84 84),Z1374,Z1374⟩,⟨Z2413,(R Z7017 u104 104),Z2413,Z2413⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7739 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z519 u3 3),(R (R Z4842 u76 76) u100 100),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u65 Z1700 65),(R (R Z5596 u32 32) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z7154,Z2623,Z2623⟩,⟨Z3522,Z7851,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4963 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1960 102),(R Z5793 u107 107),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7355 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4092 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u7 Z1148 7),(R (R Z5090 u84 84) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2253,Z6506,Z2253,Z2253⟩,⟨(R u121 Z2952 121),(R Z7589 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4623,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5255 u22 22) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2472,(R Z7072 u28 28),Z2472,Z2472⟩,⟨Z3323,(R (R Z7759 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z599,(R (R Z4875 u76 76) u107 107),Z599,Z599⟩,⟨(R u102 Z1756 102),(R Z5665 u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2651,(R Z7192 u28 28),Z2651,Z2651⟩,Z3610⟩,⟨⟨(R u26 Z879 26),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u7 Z1993 7),Z5820,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2807 126),(R Z7413 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4142 u84 84) u100 100),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R Z1205 u22 22),(R (R Z5136 u84 84) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6638,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u57 Z3022 57),Z7616,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1580 93),(R Z5307 u22 22),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u57 Z2522 57),Z7093,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3375,Z7799,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1817 u107 107),(R Z5696 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2671,Z7220,Z2671,Z2671⟩,Z3663⟩,⟨⟨(R Z940 u3 3),(R (R Z5020 u14 14) u78 78),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u57 Z2089 57),Z5852,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2849,Z7465,Z2849,Z2849⟩,Z3866⟩⟩,⟨⟨⟨Z247,(R Z4247 u22 22),Z247,Z247⟩,⟨(R u121 Z1276 121),(R Z5169 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2346 u125 125),(R Z6912 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7698,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1640,Z5488,Z1640,Z1640⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7130 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3430,(R Z7824 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4929 u14 14) u22 22) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1893 u38 38),Z5766,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2689,Z7268,Z2689,Z2689⟩,Z3729⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R (R Z5036 u14 14) u78 78),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6094,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2873,(R Z7512 u28 28),Z2873,Z2873⟩,(R (R (R Z3976 u14 14) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4002 u76 76) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1064 93),(R (R Z5041 u14 14) u78 78),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2177,Z6142,Z2177,Z2177⟩,⟨Z2878,(R (R Z7526 u28 28) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u102 Z289 102),Z4343,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5174 u84 84),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u126 Z2386 126),(R Z6927 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3107,Z7711,Z3107,Z3107⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4775 u22 22) u76 76) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5501,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2598,(R Z7136 u28 28),Z2598,Z2598⟩,⟨Z3470,Z7829,Z3470,Z3470⟩⟩,⟨⟨Z804,(R (R (R Z4934 u14 14) u22 22) u78 78),Z804,Z804⟩,⟨(R u102 Z1900 102),Z5776,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2703,(R Z7278 u104 104),Z2703,Z2703⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4063 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1127 u94 94),(R (R Z5058 u22 22) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2242,(R Z6382 u104 104),Z2242,Z2242⟩,⟨(R (R Z2929 u104 104) u128 128),Z7561,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z4563,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,(R (R Z5213 u22 22) u107 107),Z1386,Z1386⟩,⟨Z2443,Z7035,Z2443,Z2443⟩,⟨Z3257,(R Z7745 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4848 u76 76) u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1712,(R (R Z5623 u32 32) u107 107),Z1712,Z1712⟩,⟨Z2634,(R Z7163 u104 104),Z2634,Z2634⟩,Z3550⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z4982 u14 14) u32 32) u78 78) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5800 u107 107),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2758,Z7394,Z2758,Z2758⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4103 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1165 71),(R Z5098 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2258,(R (R Z6550 u28 28) u104 104),Z2258,Z2258⟩,⟨(R u121 Z2961 121),(R Z7594 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4659,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1490 93),(R Z5273 u22 22),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2484,Z7080,Z2484,Z2484⟩,⟨Z3337,(R Z7764 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z647 u78 78),(R Z4888 u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1770,(R (R Z5676 u100 100) u107 107),Z1770,Z1770⟩,⟨Z2660,Z7202,Z2660,Z2660⟩,Z3632⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4999 u14 14) u78 78) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z5830,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),Z7421,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4167 u84 84),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1223,(R Z5154 u84 84),Z1223,Z1223⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6686 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u57 Z3033 57),Z7628,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4741 u14 14) u76 76) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1588,Z5470,Z1588,Z1588⟩,⟨(R u121 Z2542 121),(R Z7102 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3385,(R Z7808 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u4 Z1825 4),(R Z5702 u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2676,Z7241,Z2676,Z2676⟩,Z3696⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5025 u14 14) u78 78) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2099 57),Z5859,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2854,(R Z7479 u104 104),Z2854,Z2854⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4023 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,(R (R Z5045 u14 14) u78 78),Z1105,Z1105⟩,⟨Z2186,(R Z6194 u28 28),Z2186,Z2186⟩,⟨Z2897,Z7539,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4422 u32 32) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),(R Z5180 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,Z6956,Z2402,Z2402⟩,⟨(R Z3120 u128 128),Z7716,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z496,(R Z4809 u76 76),Z496,Z496⟩,⟨(R u1 Z1666 1),Z5506,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,Z7145,Z2608,Z2608⟩,⟨Z3489,(R Z7844 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4954 u14 14) u78 78) u100 100),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1911,Z5782,Z1911,Z1911⟩,⟨(R (R Z2716 u84 84) u100 100),Z7287,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4074 u14 14) u78 78) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5064 u22 22) u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,Z6402,Z2246,Z2246⟩,⟨(R u57 Z2941 57),(R Z7568 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4583,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,(R Z5220 u22 22),Z1391,Z1391⟩,⟨Z2451,(R Z7043 u28 28),Z2451,Z2451⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7749 u28 28) u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4866 u76 76),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1727,(R Z5631 u32 32),Z1727,Z1727⟩,⟨Z2643,Z7167,Z2643,Z2643⟩,Z3569⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4986 u14 14) u32 32) u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,(R Z5808 u107 107),Z1977,Z1977⟩,⟨(R Z2767 u125 125),Z7403,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4116 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),(R (R Z5117 u32 32) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2262,(R Z6566 u28 28),Z2262,Z2262⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7605,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4682,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5283 u22 22) u107 107),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2503 u128 128),(R Z7085 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3352,Z7769,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z713 7),(R Z4893 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1788 u3 3),(R Z5686 u100 100),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2664,(R Z7210 u104 104),Z2664,Z2664⟩,Z3642⟩,⟨⟨(R Z915 u90 90),(R (R Z5013 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2047,Z5838,Z2047,Z2047⟩,⟨Z2827,(R Z7449 u28 28),Z2827,Z2827⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4187 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1230 u84 84),(R (R Z5158 u84 84) u107 107),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2330,Z6706,Z2330,Z2330⟩,⟨(R u121 Z3048 121),(R Z7650 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4745 u14 14) u76 76) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1594 93),(R Z5476 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2550 121),(R Z7118 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3413,Z7812,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u4 Z1831 4),(R Z5753 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2680,(R (R Z7252 u28 28) u104 104),Z2680,Z2680⟩,Z3712⟩,⟨⟨(R u4 Z973 4),(R (R Z5029 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2126 121),Z5868,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2860,(R Z7491 u28 28),Z2860,Z2860⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4039 u76 76),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1112,(R (R Z5049 u14 14) u78 78),Z1112,Z1112⟩,⟨Z2196,Z6322,Z2196,Z2196⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7547 u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4486 u100 100),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1370,(R Z5185 u84 84),Z1370,Z1370⟩,⟨Z2408,(R (R Z6996 u28 28) u104 104),Z2408,Z2408⟩,⟨(R u126 Z3207 126),Z7729,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4839 u76 76) u100 100),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u65 Z1694 65),(R (R Z5591 u32 32) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7151,Z2613,Z2613⟩,⟨Z3503,(R Z7848 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4959 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1956 102),Z5787,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2735,(R Z7322 u28 28),Z2735,Z2735⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4084 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1143 7),(R (R Z5070 u22 22) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2250,Z6442,Z2250,Z2250⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7584,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,(R Z4599 u107 107),Z334,Z334⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5248 u22 22) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2459,Z7051,Z2459,Z2459⟩,⟨Z3319,(R Z7753 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4870 u76 76) u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u102 Z1744 102),(R Z5645 u32 32),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2647,Z7171,Z2647,Z2647⟩,Z3575⟩,⟨⟨Z864,(R (R (R Z4990 u14 14) u32 32) u78 78),Z864,Z864⟩,⟨(R u7 Z1987 7),(R Z5816 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2800 126),Z7409,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4130 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1189,(R (R Z5133 u84 84) u100 100),Z1189,Z1189⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6614,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u57 Z3019 57),(R Z7613 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4719,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5300 u22 22),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u57 Z2512 57),(R Z7090 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3359,Z7780,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R (R Z4904 u14 14) u22 22) u78 78) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1814 u100 100),(R Z5693 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2668,Z7214,Z2668,Z2668⟩,Z3649⟩,⟨⟨Z926,(R (R Z5017 u14 14) u78 78),Z926,Z926⟩,⟨Z2055,Z5845,Z2055,Z2055⟩,⟨Z2834,Z7461,Z2834,Z2834⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4231 u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R (R Z5162 u84 84) u107 107),Z1235,Z1235⟩,⟨(R Z2342 u125 125),(R Z6896 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3069 u107 107),(R (R Z7692 u28 28) u104 104),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z440,(R (R (R Z4749 u14 14) u76 76) u78 78),Z440,Z440⟩,⟨Z1604,Z5481,Z1604,Z1604⟩,⟨(R (R Z2581 u54 54) u58 58),Z7126,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3425,Z7816,Z3425,Z3425⟩⟩,⟨⟨Z765,(R (R (R (R Z4925 u14 14) u22 22) u78 78) u100 100),Z765,Z765⟩,⟨(R u4 Z1837 4),(R Z5760 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2684,(R Z7256 u28 28),Z2684,Z2684⟩,Z3719⟩,⟨⟨(R u4 Z986 4),(R (R Z5033 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2151,(R Z6062 u28 28),Z2151,Z2151⟩,⟨Z2868,Z7498,Z2868,Z2868⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4052 u14 14) u78 78) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R (R Z5053 u14 14) u78 78),Z1121,Z1121⟩,⟨Z2207,Z6358,Z2207,Z2207⟩,⟨Z2917,(R Z7557 u104 104),Z2917,Z2917⟩⟩,⟨⟨(R u71 Z321 71),(R Z4504 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1375,(R Z5190 u84 84),Z1375,Z1375⟩,⟨Z2430,Z7018,Z2430,Z2430⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7741 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4843 u76 76) u100 100),Z531,Z531⟩,⟨(R u65 Z1701 65),(R (R Z5597 u32 32) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2625,Z7155,Z2625,Z2625⟩,Z3524⟩,⟨⟨(R u1 Z827 1),(R (R Z4964 u14 14) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1968 102),(R Z5794 u107 107),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7357 u28 28) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4094 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u7 Z1149 7),(R (R Z5093 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2254,(R Z6514 u104 104),Z2254,Z2254⟩,⟨(R u121 Z2953 121),(R Z7590 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4635,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5268 u22 22) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7075,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3326,(R (R Z7760 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4876 u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u102 Z1757 102),(R Z5668 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2652,Z7195,Z2652,Z2652⟩,Z3611⟩,⟨⟨(R u26 Z884 26),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u7 Z1995 7),Z5821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2809 126),Z7416,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z4144 u84 84) u100 100),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1210,(R (R Z5137 u84 84) u100 100),Z1210,Z1210⟩,⟨(R (R Z2294 u76 76) u100 100),Z6646,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u57 Z3029 57),(R Z7623 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R (R Z4734 u14 14) u22 22) u76 76) u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u93 Z1581 93),(R Z5450 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2525 57),Z7094,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3378,Z7800,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R Z5698 u100 100),Z1819,Z1819⟩,⟨Z2672,(R Z7222 u104 104),Z2672,Z2672⟩,Z3665⟩,⟨⟨(R Z943 u3 3),(R (R (R Z5021 u14 14) u78 78) u107 107),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u57 Z2091 57),Z5854,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2850,(R Z7469 u104 104),Z2850,Z2850⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z4322 u100 100),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u121 Z1277 121),(R Z5170 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u125 125),Z6917,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7701,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4763 u76 76) u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1649,Z5489,Z1649,Z1649⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7132 u28 28) u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3433,(R Z7825 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z4930 u14 14) u22 22) u78 78),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z1894 u38 38),Z5768,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2691,(R Z7273 u104 104),Z2691,Z2691⟩,Z3732⟩,⟨⟨(R u93 Z1051 93),(R (R Z5037 u14 14) u78 78),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2164,Z6114,Z2164,Z2164⟩,⟨Z2874,Z7515,Z2874,Z2874⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4014 u76 76) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1067 93),(R (R Z5042 u14 14) u78 78),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2180,(R Z6150 u104 104),Z2180,Z2180⟩,⟨Z2884,(R Z7527 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u102 Z292 102),Z4347,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5176 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6929,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3117,(R Z7713 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4778 u22 22) u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5502,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2602,Z7138,Z2602,Z2602⟩,⟨Z3471,Z7831,Z3471,Z3471⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z4935 u14 14) u22 22) u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u102 Z1902 102),Z5777,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2713 u100 100),(R Z7283 u104 104),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4070 u14 14) u32 32) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2243,Z6390,Z2243,Z2243⟩,⟨(R (R Z2930 u104 104) u128 128),Z7564,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4567,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1388,(R Z5215 u22 22),Z1388,Z1388⟩,⟨(R Z2448 u107 107),Z7038,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7746 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4859 u76 76) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1714,(R (R Z5624 u32 32) u107 107),Z1714,Z1714⟩,⟨Z2635,(R Z7164 u104 104),Z2635,Z2635⟩,Z3563⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4983 u14 14) u32 32) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5801 u107 107),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2761,Z7398,Z2761,Z2761⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4107 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),(R Z5099 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,(R Z6554 u28 28),Z2259,Z2259⟩,⟨(R u121 Z2962 121),(R Z7595 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4667,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5275 u22 22),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2487,Z7081,Z2487,Z2487⟩,⟨Z3339,(R Z7765 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z705,(R Z4889 u76 76),Z705,Z705⟩,⟨Z1771,(R (R Z5678 u100 100) u107 107),Z1771,Z1771⟩,⟨Z2661,Z7204,Z2661,Z2661⟩,Z3633⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5000 u14 14) u78 78) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z5831,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7437,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4178 u84 84),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨Z1224,(R Z5155 u84 84),Z1224,Z1224⟩,⟨(R (R Z2318 u46 46) u61 61),Z6690,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u57 Z3034 57),Z7630,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1589,(R Z5473 u107 107),Z1589,Z1589⟩,⟨(R u121 Z2544 121),Z7103,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3386,(R Z7809 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u4 Z1827 4),(R Z5704 u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2677,(R Z7243 u104 104),Z2677,Z2677⟩,Z3707⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5026 u14 14) u78 78) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2115 121),Z5860,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2855,(R Z7481 u104 104),Z2855,Z2855⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4026 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1106,(R (R Z5046 u14 14) u78 78),Z1106,Z1106⟩,⟨Z2187,Z6202,Z2187,Z2187⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7541 u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4423 u32 32) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1364 u28 28),(R Z5181 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2403,Z6958,Z2403,Z2403⟩,⟨(R Z3123 u128 128),(R Z7723 u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z499,(R Z4810 u76 76),Z499,Z499⟩,⟨(R u1 Z1672 1),Z5507,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,(R Z7147 u104 104),Z2610,Z2610⟩,⟨Z3498,(R Z7845 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4956 u14 14) u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1914,Z5783,Z1914,Z1914⟩,⟨(R (R Z2717 u84 84) u100 100),Z7289,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4076 u14 14) u78 78) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1137 7),(R (R Z5066 u22 22) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2247,Z6406,Z2247,Z2247⟩,⟨(R u57 Z2945 57),(R Z7578 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4587,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1392,(R (R Z5237 u22 22) u32 32),Z1392,Z1392⟩,⟨(R Z2452 u107 107),Z7046,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R Z3263 u125 125),(R Z7750 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z553,(R Z4867 u76 76),Z553,Z553⟩,⟨(R Z1734 u38 38),(R Z5633 u32 32),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2644,Z7168,Z2644,Z2644⟩,Z3570⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4987 u14 14) u32 32) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),(R Z5809 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2769 u125 125),Z7404,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4119 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),(R (R Z5121 u32 32) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2264,Z6594,Z2264,Z2264⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7607 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4691,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5287 u22 22),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7086,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3353,Z7772,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z714 7),(R Z4894 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1790 u3 3),(R Z5689 u100 100),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2665,Z7211,Z2665,Z2665⟩,Z3644⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5014 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2052 u38 38),Z5841,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2830,(R Z7451 u28 28),Z2830,Z2830⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4206 u22 22) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1231 u84 84),(R (R Z5159 u84 84) u107 107),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2332,Z6710,Z2332,Z2332⟩,⟨(R u121 Z3055 121),Z7660,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4746 u14 14) u76 76) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1595 93),(R Z5478 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2551 121),Z7121,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3415,Z7813,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u4 Z1833 4),(R Z5754 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2681,(R Z7253 u28 28),Z2681,Z2681⟩,Z3713⟩,⟨⟨(R u4 Z976 4),(R (R Z5030 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2128 121),Z5869,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2862,Z7494,Z2862,Z2862⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4042 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R (R Z5050 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2198,Z6334,Z2198,Z2198⟩,⟨Z2905,Z7548,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z318 71),(R Z4487 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1372,(R Z5186 u84 84),Z1372,Z1372⟩,⟨Z2409,(R Z6999 u28 28),Z2409,Z2409⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7734 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z515 u3 3),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u65 Z1695 65),(R (R Z5592 u32 32) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2619,Z7152,Z2619,Z2619⟩,⟨Z3505,Z7849,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4960 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1957 102),(R Z5790 u107 107),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7349,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3776⟩⟩,⟨⟨⟨Z35,(R (R (R Z4087 u14 14) u78 78) u107 107),Z35,Z35⟩,⟨(R u7 Z1145 7),(R (R Z5071 u22 22) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2251,Z6450,Z2251,Z2251⟩,⟨(R u121 Z2949 121),Z7586,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4602 u107 107),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5249 u22 22) u100 100) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2461,Z7064,Z2461,Z2461⟩,⟨Z3321,(R (R Z7754 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4871 u76 76) u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1746,(R Z5646 u32 32),Z1746,Z1746⟩,⟨Z2648,Z7172,Z2648,Z2648⟩,Z3579⟩,⟨⟨(R u26 Z866 26),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u7 Z1990 7),Z5817,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2803 126),Z7410,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1201,(R (R Z5134 u84 84) u100 100),Z1201,Z1201⟩,⟨(R (R Z2291 u76 76) u107 107),Z6622,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u57 Z3020 57),Z7614,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4722,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1575 u29 29) u32 32),(R Z5301 u22 22),(R (R Z1575 u29 29) u32 32),(R (R Z1575 u29 29) u32 32)⟩,⟨(R u57 Z2518 57),Z7091,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3372,(R Z7787 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5694 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2669,Z7216,Z2669,Z2669⟩,Z3651⟩,⟨⟨Z932,(R (R Z5018 u14 14) u78 78),Z932,Z932⟩,⟨Z2083,Z5846,Z2083,Z2083⟩,⟨Z2836,(R Z7463 u104 104),Z2836,Z2836⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4239 u22 22),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5163 u84 84) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2344 u125 125),Z6897,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3071,(R Z7695 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4750 u14 14) u76 76) u78 78),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1637,Z5482,Z1637,Z1637⟩,⟨(R (R Z2582 u54 54) u58 58),Z7127,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3427,Z7819,Z3427,Z3427⟩⟩,⟨⟨Z776,(R (R (R Z4927 u14 14) u22 22) u78 78),Z776,Z776⟩,⟨(R u4 Z1838 4),Z5764,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2685,Z7265,Z2685,Z2685⟩,Z3722⟩,⟨⟨(R u4 Z989 4),(R (R Z5034 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6074,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2869,Z7499,Z2869,Z2869⟩,(R (R (R Z3974 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4054 u14 14) u22 22) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1123 u94 94),(R (R Z5054 u14 14) u78 78),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2209,(R Z6362 u28 28),Z2209,Z2209⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7558 u104 104),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4511 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1378,(R Z5191 u84 84),Z1378,Z1378⟩,⟨Z2435,(R Z7027 u104 104),Z2435,Z2435⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7742 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4844 u76 76) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1703 65),(R Z5614 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,Z7156,Z2629,Z2629⟩,Z3545⟩,⟨⟨(R u1 Z828 1),(R (R Z4965 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1969 102),(R Z5796 u107 107),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2745 u61 61),(R Z7372 u104 104),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4095 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u71 Z1158 71),(R Z5095 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2255,Z6526,Z2255,Z2255⟩,⟨(R u121 Z2955 121),(R Z7591 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4639,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u93 Z1484 93),(R Z5270 u22 22),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7077 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3328,(R (R Z7761 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z637 93),(R Z4882 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1758,(R Z5669 u100 100),Z1758,Z1758⟩,⟨Z2656,(R Z7197 u104 104),Z2656,Z2656⟩,Z3612⟩,⟨⟨(R Z887 u22 22),(R (R (R Z4996 u14 14) u78 78) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u7 Z1997 7),Z5825,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7418 u104 104),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R Z4154 u84 84) u107 107),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1212,(R (R Z5148 u84 84) u107 107),Z1212,Z1212⟩,⟨Z2295,Z6650,Z2295,Z2295⟩,⟨(R u57 Z3030 57),(R Z7625 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4736 u14 14) u76 76) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1582 93),(R Z5451 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2535 121),Z7096,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3380,Z7801,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,(R Z5699 u100 100),Z1820,Z1820⟩,⟨Z2673,Z7223,Z2673,Z2673⟩,Z3689⟩,⟨⟨Z958,(R (R (R Z5022 u14 14) u78 78) u107 107),Z958,Z958⟩,⟨(R u57 Z2093 57),Z5855,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2851,Z7470,Z2851,Z2851⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4334 u107 107),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5171 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2377 126),Z6919,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7705,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4765 u76 76) u84 84),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1653 u94 94),Z5491,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2589,(R Z7133 u28 28),Z2589,Z2589⟩,⟨Z3441,(R Z7826 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4931 u14 14) u22 22) u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1895 u38 38),Z5770,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2693,Z7274,Z2693,Z2693⟩,Z3733⟩,⟨⟨Z1053,(R (R Z5038 u14 14) u78 78),Z1053,Z1053⟩,⟨Z2166,Z6118,Z2166,Z2166⟩,⟨Z2875,Z7518,Z2875,Z2875⟩,(R (R Z3982 u22 22) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26509 ok26509)
